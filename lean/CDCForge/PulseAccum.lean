/-
  CDCForge.PulseAccum — Zero-Backpressure Back-to-Back Pulse / Credit Accumulator
  (`rtl/cdcforge_pulse_accum.sv` and `contracts/cdcforge_pulse_accum.vfc`).

  Covers ALL counter widths `cw = aw + 1 >= 1` (`2^cw` wrap boundary) and ALL
  synchronizer depths `stages >= 2`. Reuses `CDCForge.AsyncFifo`'s Gray
  resolution (`resolveGrayStage0`) and `CDCForge.Gray` bijectivity (`grayToBin_binToGray`).

  Proves:
  - Inductive invariant preservation under arbitrary dual-clock interleavings
  - Exact pulse/credit conservation (`dstCnt + dstPending + inFlight = srcCnt`)
  - Zero spurious destination pulses when `dst_pending == 0`
  - Drain liveness (strict backlog reduction per `dst_clk` tick when non-zero)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.AsyncFifo

namespace CDCForge

structure PulseAccumState (aw stages : Nat) where
  srcRstN    : Bool
  dstRstN    : Bool
  srcRstBusy : Bool
  dstRstBusy : Bool
  srcCnt     : Nat
  grayWire   : CdcWire (aw + 1)
  syncChain  : Fin stages → BitVec (aw + 1)
  syncCnt    : Fin stages → Nat
  dstCnt     : Nat
  dstPulse   : Bool

def PulseAccumState.srcBin {aw stages : Nat} (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  BitVec.ofNat (aw + 1) s.srcCnt

def PulseAccumState.srcGray {aw stages : Nat} (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  binToGray s.srcBin

def PulseAccumState.dstGray {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  s.syncChain ⟨stages - 1, by omega⟩

def PulseAccumState.dstSrcBin {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  grayToBin (s.dstGray hst)

def PulseAccumState.dstDrained {aw stages : Nat} (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  BitVec.ofNat (aw + 1) s.dstCnt

def PulseAccumState.dstPending {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) : BitVec (aw + 1) :=
  s.dstSrcBin hst - s.dstDrained

def PulseAccumState.init (aw stages : Nat) (srcRst dstRst : Bool := true)
    (srcBusy dstBusy : Bool := false) :
    PulseAccumState aw stages :=
  { srcRstN := srcRst
  , dstRstN := dstRst
  , srcRstBusy := srcBusy
  , dstRstBusy := dstBusy
  , srcCnt := 0
  , grayWire := CdcWire.init (0#(aw + 1))
  , syncChain := fun _ => 0#(aw + 1)
  , syncCnt := fun _ => 0
  , dstCnt := 0
  , dstPulse := false }

def pulseAccumSrcUpdate {aw stages : Nat} (s : PulseAccumState aw stages)
    (srcPulse : Bool) : PulseAccumState aw stages :=
  let inc := srcPulse && s.srcRstN && !s.srcRstBusy
  let nextCnt := if inc then s.srcCnt + 1 else s.srcCnt
  let nextGray := binToGray (BitVec.ofNat (aw + 1) nextCnt)
  { s with
    srcCnt := nextCnt
    grayWire := s.grayWire.launch nextGray }

def pulseAccumDstUpdate {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) (q0 : BitVec (aw + 1)) :
    PulseAccumState aw stages :=
  let hasPend := s.dstRstN && !s.dstRstBusy && (s.dstSrcBin hst != s.dstDrained)
  let nextCnt0 := resolveGrayStage0 aw s.grayWire s.srcCnt q0
  { s with
    grayWire := s.grayWire.settle
    syncChain := shiftStage q0 s.syncChain
    syncCnt := shiftStage nextCnt0 s.syncCnt
    dstCnt := if hasPend then s.dstCnt + 1 else s.dstCnt
    dstPulse := hasPend }

def pulseAccumBothUpdate {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) (srcPulse : Bool) (q0 : BitVec (aw + 1)) :
    PulseAccumState aw stages :=
  let inc := srcPulse && s.srcRstN && !s.srcRstBusy
  let hasPend := s.dstRstN && !s.dstRstBusy && (s.dstSrcBin hst != s.dstDrained)
  let nextSrc := if inc then s.srcCnt + 1 else s.srcCnt
  let nextGray := binToGray (BitVec.ofNat (aw + 1) nextSrc)
  let nextCnt0 := resolveGrayStage0 aw s.grayWire s.srcCnt q0
  { s with
    srcCnt := nextSrc
    grayWire := (s.grayWire.settle).launch nextGray
    syncChain := shiftStage q0 s.syncChain
    syncCnt := shiftStage nextCnt0 s.syncCnt
    dstCnt := if hasPend then s.dstCnt + 1 else s.dstCnt
    dstPulse := hasPend }

inductive PulseAccumEvent where
  | srcTick (srcPulse : Bool)
  | dstTick
  | bothTick (srcPulse : Bool)
  | srcSettle
  | coordReset
  | asyncReleaseSrc
  | asyncReleaseDst
  | clearBusy
  | rstBoth
  deriving DecidableEq, Repr

inductive PulseAccumStep {aw stages : Nat} (hst : stages ≥ 2) :
    PulseAccumState aw stages → PulseAccumEvent → PulseAccumState aw stages → Prop where
  | srcTick (s : PulseAccumState aw stages) (srcPulse : Bool)
      (h_rst : s.srcRstN = true)
      (h_skew : (srcPulse && !s.srcRstBusy) = true → s.grayWire.pendingOld = none)
      (h_room : (srcPulse && !s.srcRstBusy) = true → s.srcCnt + 1 - s.dstCnt < 2 ^ (aw + 1)) :
      PulseAccumStep hst s (.srcTick srcPulse) (pulseAccumSrcUpdate s srcPulse)
  | dstTick (s : PulseAccumState aw stages) (q0 : BitVec (aw + 1))
      (h_rst : s.dstRstN = true)
      (h_meta : s.grayWire.sampleWindow q0) :
      PulseAccumStep hst s .dstTick (pulseAccumDstUpdate hst s q0)
  | bothTick (s : PulseAccumState aw stages) (srcPulse : Bool) (q0 : BitVec (aw + 1))
      (h_srst : s.srcRstN = true)
      (h_drst : s.dstRstN = true)
      (h_skew : (srcPulse && !s.srcRstBusy) = true → s.grayWire.pendingOld = none)
      (h_room : (srcPulse && !s.srcRstBusy) = true → s.srcCnt + 1 - s.dstCnt < 2 ^ (aw + 1))
      (h_meta : s.grayWire.sampleWindow q0) :
      PulseAccumStep hst s (.bothTick srcPulse) (pulseAccumBothUpdate hst s srcPulse q0)
  /-- Dedicated `set_max_delay < T_src_clk` wire-settlement step (avoids overloading `.srcTick`). -/
  | srcSettle (s : PulseAccumState aw stages) :
      PulseAccumStep hst s .srcSettle { s with grayWire := s.grayWire.settle }
  /-- Coordinated unilateral reset assertion (`COORD_RST = 1`): forces both domains into reset
      with `srcRstBusy = true`, `dstRstBusy = true`, and quiet counters. -/
  | coordReset (s : PulseAccumState aw stages) :
      PulseAccumStep hst s .coordReset (PulseAccumState.init aw stages false false true true)
  /-- Asymmetric source-first release (`dstRstN` may still be `false`, `srcRstBusy = true` gates `src_inc`). -/
  | asyncReleaseSrc (s : PulseAccumState aw stages) (h_busy : s.srcRstBusy = true) :
      PulseAccumStep hst s .asyncReleaseSrc { s with srcRstN := true }
  /-- Asymmetric destination release (`dstRstBusy = true` suppresses `dst_pulse` until busy clears). -/
  | asyncReleaseDst (s : PulseAccumState aw stages) (h_busy : s.dstRstBusy = true) :
      PulseAccumStep hst s .asyncReleaseDst { s with dstRstN := true }
  | clearBusy (s : PulseAccumState aw stages) (h_sr : s.srcRstN = true) (h_dr : s.dstRstN = true) :
      PulseAccumStep hst s .clearBusy { s with srcRstBusy := false, dstRstBusy := false }
  | rstBoth (s : PulseAccumState aw stages) :
      PulseAccumStep hst s .rstBoth (PulseAccumState.init aw stages true true false false)

structure PulseAccumInv {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) : Prop where
  val_eq : s.grayWire.val = s.srcGray
  pend_ok : ∀ old, s.grayWire.pendingOld = some old →
    0 < s.srcCnt ∧
    old = binToGray (BitVec.ofNat (aw + 1) (s.srcCnt - 1)) ∧
    s.syncCnt ⟨0, by omega⟩ ≤ s.srcCnt - 1
  chain_enc : ∀ k : Fin stages, s.syncChain k = binToGray (BitVec.ofNat (aw + 1) (s.syncCnt k))
  chain_mono : ∀ i j : Fin stages, i.val ≤ j.val → s.syncCnt j ≤ s.syncCnt i
  head_le_src : s.syncCnt ⟨0, by omega⟩ ≤ s.srcCnt
  dst_le_tail : s.dstCnt ≤ s.syncCnt ⟨stages - 1, by omega⟩
  room_lt : s.srcCnt - s.dstCnt < 2 ^ (aw + 1)

private theorem shift_gray_pa {w stages : Nat} (q0 : BitVec w) (sync : Fin stages → BitVec w)
    (cnt0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = binToGray (BitVec.ofNat w cnt0))
    (hs : ∀ i : Fin stages, sync i = binToGray (BitVec.ofNat w (cnt i))) :
    ∀ i : Fin stages, shiftStage q0 sync i = binToGray (BitVec.ofNat w (shiftStage cnt0 cnt i)) := by
  intro i
  by_cases hi : i.val = 0
  · rw [shiftStage_zero _ _ _ hi, shiftStage_zero _ _ _ hi, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

private theorem shift_mono_nat_pa {stages : Nat} (c0 : Nat) (f : Fin stages → Nat)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → f j ≤ f i)
    (hhead : ∀ j : Fin stages, f j ≤ c0) :
    ∀ i j : Fin stages, i.val ≤ j.val → shiftStage c0 f j ≤ shiftStage c0 f i := by
  intro i j hij
  by_cases hi0 : i.val = 0
  · rw [shiftStage_zero _ _ _ hi0]
    by_cases hj0 : j.val = 0
    · rw [shiftStage_zero _ _ _ hj0]; exact Nat.le_refl _
    · rw [shiftStage_pos _ _ _ (by omega)]
      exact hhead ⟨j.val - 1, by omega⟩
  · have hj0 : j.val ≠ 0 := by omega
    rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)

private theorem chain_mono_trans {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) (hinv : PulseAccumInv hst s) (k : Fin stages) :
    s.syncCnt k ≤ s.srcCnt :=
  Nat.le_trans (hinv.chain_mono ⟨0, by omega⟩ k (by dsimp; omega)) hinv.head_le_src

theorem pulse_accum_inv_init (aw stages : Nat) (hst : stages ≥ 2)
    (srcRst dstRst : Bool := true) (srcBusy dstBusy : Bool := false) :
    PulseAccumInv hst (PulseAccumState.init aw stages srcRst dstRst srcBusy dstBusy) := by
  have hpow : 0 < 2 ^ (aw + 1) := Nat.pow_pos (by omega)
  refine
    { val_eq := by simp [PulseAccumState.init, PulseAccumState.srcGray, PulseAccumState.srcBin, CdcWire.init, binToGray_zero]
    , pend_ok := fun old h => by simp [PulseAccumState.init, CdcWire.init] at h
    , chain_enc := fun k => by simp [PulseAccumState.init, binToGray_zero]
    , chain_mono := fun _ _ _ => Nat.le_refl 0
    , head_le_src := Nat.le_refl 0
    , dst_le_tail := Nat.le_refl 0
    , room_lt := by simp [PulseAccumState.init]; exact hpow }

theorem pulse_accum_inv_preserved {aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseAccumState aw stages) (ev : PulseAccumEvent)
    (hinv : PulseAccumInv hst s₁) (hstep : PulseAccumStep hst s₁ ev s₂) :
    PulseAccumInv hst s₂ := by
  have h_chain_le_src : ∀ j : Fin stages, s₁.syncCnt j ≤ s₁.srcCnt :=
    chain_mono_trans hst s₁ hinv
  have h_dst_le_src : s₁.dstCnt ≤ s₁.srcCnt :=
    Nat.le_trans hinv.dst_le_tail (h_chain_le_src ⟨stages - 1, by omega⟩)
  cases hstep with
  | srcTick srcPulse h_rst h_skew h_room =>
    cases hb : (srcPulse && !s₁.srcRstBusy) with
    | false =>
      have h_val_eq : s₁.grayWire.val = s₁.srcGray := hinv.val_eq
      have hinc_eq : (srcPulse && s₁.srcRstN && !s₁.srcRstBusy) = false := by
        cases hsp : srcPulse <;> cases hsb : s₁.srcRstBusy <;> simp_all
      refine
        { val_eq := by dsimp [pulseAccumSrcUpdate, PulseAccumState.srcGray, PulseAccumState.srcBin]; simp [CdcWire.launch_val]
        , pend_ok := fun old hold => by
            dsimp [pulseAccumSrcUpdate] at hold ⊢
            rw [hinc_eq] at hold ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hold ⊢
            unfold CdcWire.launch at hold
            rw [← PulseAccumState.srcBin, ← PulseAccumState.srcGray, ← h_val_eq] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.pend_ok old hold
        , chain_enc := hinv.chain_enc
        , chain_mono := hinv.chain_mono
        , head_le_src := by dsimp [pulseAccumSrcUpdate]; rw [hinc_eq]; exact hinv.head_le_src
        , dst_le_tail := hinv.dst_le_tail
        , room_lt := by dsimp [pulseAccumSrcUpdate]; rw [hinc_eq]; exact hinv.room_lt }
    | true =>
      have hinc_eq : (srcPulse && s₁.srcRstN && !s₁.srcRstBusy) = true := by
        cases hsp : srcPulse <;> cases hsb : s₁.srcRstBusy <;> simp_all
      have hnone := h_skew hb
      have hroom := h_room hb
      refine
        { val_eq := by dsimp [pulseAccumSrcUpdate, PulseAccumState.srcGray, PulseAccumState.srcBin]; simp [CdcWire.launch_val]
        , pend_ok := fun old hold => by
            dsimp [pulseAccumSrcUpdate] at hold ⊢
            simp only [hinc_eq, ↓reduceIte] at hold ⊢
            have ⟨heq_old, _⟩ := CdcWire.launch_pendingOld_none s₁.grayWire _ hnone old hold
            rw [heq_old, hinv.val_eq]
            refine ⟨by omega, ?_, ?_⟩
            · simp [PulseAccumState.srcGray, PulseAccumState.srcBin]
            · have := hinv.head_le_src; omega
        , chain_enc := hinv.chain_enc
        , chain_mono := hinv.chain_mono
        , head_le_src := by dsimp [pulseAccumSrcUpdate]; simp [hinc_eq]; have := hinv.head_le_src; omega
        , dst_le_tail := hinv.dst_le_tail
        , room_lt := by dsimp [pulseAccumSrcUpdate]; simp [hinc_eq]; omega }
  | dstTick q0 h_rst h_meta =>
    have hq_res := resolveGrayStage0_eq s₁.grayWire s₁.srcCnt (s₁.syncCnt ⟨0, by omega⟩) q0
      hinv.val_eq hinv.pend_ok hinv.head_le_src h_meta
    have h_tail_eq : s₁.dstSrcBin hst = BitVec.ofNat (aw + 1) (s₁.syncCnt ⟨stages - 1, by omega⟩) := by
      unfold PulseAccumState.dstSrcBin PulseAccumState.dstGray
      rw [hinv.chain_enc ⟨stages - 1, by omega⟩, grayToBin_binToGray]
    have h_tail_bound : s₁.syncCnt ⟨stages - 1, by omega⟩ - s₁.dstCnt < 2 ^ (aw + 1) := by
      have := h_chain_le_src ⟨stages - 1, by omega⟩
      have := hinv.room_lt; omega
    have h_dst_eq_iff : s₁.dstSrcBin hst = s₁.dstDrained ↔
        s₁.dstCnt = s₁.syncCnt ⟨stages - 1, by omega⟩ := by
      rw [h_tail_eq]; unfold PulseAccumState.dstDrained
      constructor
      · intro h
        by_cases hlt : s₁.dstCnt < s₁.syncCnt ⟨stages - 1, by omega⟩
        · exact absurd (congrArg BitVec.toNat h) (by
            simp only [BitVec.toNat_ofNat]
            exact (nat_mod_ne_of_lt_add (Nat.pow_pos (by omega)) hlt (by omega)).symm)
        · have := hinv.dst_le_tail; omega
      · intro heq; rw [heq]
    have h_has_pend_step :
        (if (s₁.dstRstN && !s₁.dstRstBusy && (s₁.dstSrcBin hst != s₁.dstDrained)) then s₁.dstCnt + 1 else s₁.dstCnt) ≤
          s₁.syncCnt ⟨stages - 2, by omega⟩ := by
      cases hdb : s₁.dstRstBusy with
      | true =>
        simp only [h_rst, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans hinv.dst_le_tail
          (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
      | false =>
        by_cases hp : s₁.dstSrcBin hst = s₁.dstDrained
        · simp only [h_rst, hp, bne_self_eq_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
          exact Nat.le_trans hinv.dst_le_tail
            (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
        · have hne : (s₁.dstSrcBin hst != s₁.dstDrained) = true := bne_iff_ne.mpr hp
          simp only [h_rst, Bool.not_false, Bool.true_and, hne, ↓reduceIte]
          have hne_nat : s₁.dstCnt ≠ s₁.syncCnt ⟨stages - 1, by omega⟩ := fun h => hp (h_dst_eq_iff.mpr h)
          have hlt_nat : s₁.dstCnt < s₁.syncCnt ⟨stages - 1, by omega⟩ := by
            have := hinv.dst_le_tail; omega
          exact Nat.le_trans hlt_nat
            (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
    have h_last_cnt : shiftStage (resolveGrayStage0 aw s₁.grayWire s₁.srcCnt q0) s₁.syncCnt
        ⟨stages - 1, by omega⟩ = s₁.syncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]
      rfl
    refine
      { val_eq := by simp [pulseAccumDstUpdate, hinv.val_eq, PulseAccumState.srcGray, PulseAccumState.srcBin]
      , pend_ok := fun old hold => by simp [pulseAccumDstUpdate] at hold
      , chain_enc := shift_gray_pa q0 s₁.syncChain _ s₁.syncCnt hq_res.1 hinv.chain_enc
      , chain_mono := shift_mono_nat_pa _ s₁.syncCnt hinv.chain_mono (fun j =>
          Nat.le_trans (hinv.chain_mono ⟨0, by omega⟩ j (by dsimp; omega)) hq_res.2.1)
      , head_le_src := by dsimp [pulseAccumDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hq_res.2.2
      , dst_le_tail := by dsimp [pulseAccumDstUpdate]; rw [h_last_cnt]; exact h_has_pend_step
      , room_lt := by
          dsimp [pulseAccumDstUpdate]
          have := hinv.room_lt
          split <;> omega }
  | bothTick srcPulse q0 h_srst h_drst h_skew h_room h_meta =>
    have hq_res := resolveGrayStage0_eq s₁.grayWire s₁.srcCnt (s₁.syncCnt ⟨0, by omega⟩) q0
      hinv.val_eq hinv.pend_ok hinv.head_le_src h_meta
    have h_tail_eq : s₁.dstSrcBin hst = BitVec.ofNat (aw + 1) (s₁.syncCnt ⟨stages - 1, by omega⟩) := by
      unfold PulseAccumState.dstSrcBin PulseAccumState.dstGray
      rw [hinv.chain_enc ⟨stages - 1, by omega⟩, grayToBin_binToGray]
    have h_tail_bound : s₁.syncCnt ⟨stages - 1, by omega⟩ - s₁.dstCnt < 2 ^ (aw + 1) := by
      have := h_chain_le_src ⟨stages - 1, by omega⟩
      have := hinv.room_lt; omega
    have h_dst_eq_iff : s₁.dstSrcBin hst = s₁.dstDrained ↔
        s₁.dstCnt = s₁.syncCnt ⟨stages - 1, by omega⟩ := by
      rw [h_tail_eq]; unfold PulseAccumState.dstDrained
      constructor
      · intro h
        by_cases hlt : s₁.dstCnt < s₁.syncCnt ⟨stages - 1, by omega⟩
        · exact absurd (congrArg BitVec.toNat h) (by
            simp only [BitVec.toNat_ofNat]
            exact (nat_mod_ne_of_lt_add (Nat.pow_pos (by omega)) hlt (by omega)).symm)
        · have := hinv.dst_le_tail; omega
      · intro heq; rw [heq]
    have h_has_pend_step :
        (if (s₁.dstRstN && !s₁.dstRstBusy && (s₁.dstSrcBin hst != s₁.dstDrained)) then s₁.dstCnt + 1 else s₁.dstCnt) ≤
          s₁.syncCnt ⟨stages - 2, by omega⟩ := by
      cases hdb : s₁.dstRstBusy with
      | true =>
        simp only [h_drst, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans hinv.dst_le_tail
          (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
      | false =>
        by_cases hp : s₁.dstSrcBin hst = s₁.dstDrained
        · simp only [h_drst, hp, bne_self_eq_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
          exact Nat.le_trans hinv.dst_le_tail
            (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
        · have hne : (s₁.dstSrcBin hst != s₁.dstDrained) = true := bne_iff_ne.mpr hp
          simp only [h_drst, Bool.not_false, Bool.true_and, hne, ↓reduceIte]
          have hlt_nat : s₁.dstCnt < s₁.syncCnt ⟨stages - 1, by omega⟩ := by
            have := hinv.dst_le_tail
            have hne_nat : s₁.dstCnt ≠ s₁.syncCnt ⟨stages - 1, by omega⟩ := fun h => hp (h_dst_eq_iff.mpr h)
            omega
          exact Nat.le_trans hlt_nat
            (hinv.chain_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega))
    have h_last_cnt : shiftStage (resolveGrayStage0 aw s₁.grayWire s₁.srcCnt q0) s₁.syncCnt
        ⟨stages - 1, by omega⟩ = s₁.syncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]
      rfl
    have h_mono' := shift_mono_nat_pa (resolveGrayStage0 aw s₁.grayWire s₁.srcCnt q0) s₁.syncCnt
      hinv.chain_mono (fun j => Nat.le_trans (hinv.chain_mono ⟨0, by omega⟩ j (by dsimp; omega)) hq_res.2.1)
    cases hb : (srcPulse && !s₁.srcRstBusy) with
    | false =>
      have h_pend_f : ∀ old,
          ((pulseAccumBothUpdate hst s₁ srcPulse q0).grayWire.pendingOld = some old) →
          0 < (pulseAccumBothUpdate hst s₁ srcPulse q0).srcCnt ∧
          old = binToGray (BitVec.ofNat (aw + 1) ((pulseAccumBothUpdate hst s₁ srcPulse q0).srcCnt - 1)) ∧
          (pulseAccumBothUpdate hst s₁ srcPulse q0).syncCnt ⟨0, by omega⟩ ≤
            (pulseAccumBothUpdate hst s₁ srcPulse q0).srcCnt - 1 := by
        intro old hold
        dsimp [pulseAccumBothUpdate] at hold
        simp only [h_srst, Bool.and_true, hb, Bool.false_eq_true, ↓reduceIte] at hold
        unfold CdcWire.launch at hold
        rw [CdcWire.settle_pendingOld, CdcWire.settle_val, hinv.val_eq] at hold
        simp only [PulseAccumState.srcGray, PulseAccumState.srcBin, beq_self_eq_true, ↓reduceIte] at hold
        cases hold
      have hinc_eq : (srcPulse && s₁.srcRstN && !s₁.srcRstBusy) = false := by
        simp only [h_srst, Bool.and_true]; exact hb
      refine
        { val_eq := by dsimp [pulseAccumBothUpdate, PulseAccumState.srcGray, PulseAccumState.srcBin]; simp [CdcWire.launch_val]
        , pend_ok := h_pend_f
        , chain_enc := shift_gray_pa q0 s₁.syncChain _ s₁.syncCnt hq_res.1 hinv.chain_enc
        , chain_mono := h_mono'
        , head_le_src := by dsimp [pulseAccumBothUpdate]; simp only [hinc_eq, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hq_res.2.2
        , dst_le_tail := by dsimp [pulseAccumBothUpdate]; rw [h_last_cnt]; exact h_has_pend_step
        , room_lt := by
            dsimp [pulseAccumBothUpdate]
            simp only [hinc_eq, Bool.false_eq_true, ↓reduceIte]
            have := hinv.room_lt; split <;> omega }
    | true =>
      have hinc_eq : (srcPulse && s₁.srcRstN && !s₁.srcRstBusy) = true := by
        simp only [h_srst, Bool.and_true]; exact hb
      have hnone := h_skew hb
      have hroom := h_room hb
      refine
        { val_eq := by dsimp [pulseAccumBothUpdate, PulseAccumState.srcGray, PulseAccumState.srcBin]; simp [CdcWire.launch_val]
        , pend_ok := fun old hold => by
            dsimp [pulseAccumBothUpdate] at hold ⊢
            simp only [hinc_eq, ↓reduceIte] at hold ⊢
            have hsettle : s₁.grayWire.settle.pendingOld = none := CdcWire.settle_pendingOld _
            have ⟨heq_old, _⟩ := CdcWire.launch_pendingOld_none s₁.grayWire.settle _ hsettle old hold
            rw [heq_old, CdcWire.settle_val, hinv.val_eq]
            refine ⟨by omega, ?_, ?_⟩
            · simp [PulseAccumState.srcGray, PulseAccumState.srcBin]
            · rw [shiftStage_zero _ _ _ (by dsimp)]; have := hq_res.2.2; omega
        , chain_enc := shift_gray_pa q0 s₁.syncChain _ s₁.syncCnt hq_res.1 hinv.chain_enc
        , chain_mono := h_mono'
        , head_le_src := by
            dsimp [pulseAccumBothUpdate]; simp only [hinc_eq, ↓reduceIte]
            rw [shiftStage_zero _ _ _ (by dsimp)]; have := hq_res.2.2; omega
        , dst_le_tail := by dsimp [pulseAccumBothUpdate]; rw [h_last_cnt]; exact h_has_pend_step
        , room_lt := by
            dsimp [pulseAccumBothUpdate]; simp only [hinc_eq, ↓reduceIte]
            split <;> omega }
  | srcSettle =>
    exact
      { val_eq := hinv.val_eq
      , pend_ok := fun _ h => by simp [CdcWire.settle] at h
      , chain_enc := hinv.chain_enc
      , chain_mono := hinv.chain_mono
      , head_le_src := hinv.head_le_src
      , dst_le_tail := hinv.dst_le_tail
      , room_lt := hinv.room_lt }
  | coordReset =>
    exact pulse_accum_inv_init aw stages hst false false true true
  | asyncReleaseSrc =>
    exact ⟨hinv.val_eq, hinv.pend_ok, hinv.chain_enc, hinv.chain_mono, hinv.head_le_src, hinv.dst_le_tail, hinv.room_lt⟩
  | asyncReleaseDst =>
    exact ⟨hinv.val_eq, hinv.pend_ok, hinv.chain_enc, hinv.chain_mono, hinv.head_le_src, hinv.dst_le_tail, hinv.room_lt⟩
  | clearBusy =>
    exact ⟨hinv.val_eq, hinv.pend_ok, hinv.chain_enc, hinv.chain_mono, hinv.head_le_src, hinv.dst_le_tail, hinv.room_lt⟩
  | rstBoth =>
    exact pulse_accum_inv_init aw stages hst true true false false

private theorem bitvec_sub_toNat_of_le {w a b : Nat} (hle : b ≤ a) (hlt : a - b < 2 ^ w) :
    (BitVec.ofNat w a - BitVec.ofNat w b).toNat = a - b := by
  have hdiff : BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
    apply BitVec.eq_of_toNat_eq
    have ha : a = b + (a - b) := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hpow : 0 < 2 ^ w := Nat.pow_pos (by omega)
    have h1 : (2 ^ w - b % 2 ^ w + a % 2 ^ w) % 2 ^ w = (a - b) % 2 ^ w := by
      have ha_mod : a % 2 ^ w = (b % 2 ^ w + (a - b) % 2 ^ w) % 2 ^ w := by
        conv => lhs; rw [ha, Nat.add_mod]
      rw [ha_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : 2 ^ w - b % 2 ^ w + (b % 2 ^ w + (a - b) % 2 ^ w) =
          1 * 2 ^ w + (a - b) % 2 ^ w := by
        have := Nat.mod_lt b hpow; omega
      rw [this, Nat.add_mod]
      simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hpow)]
    exact h1
  rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Flagship Pulse / Credit Conservation Theorem:
    Total drained pulses never exceed total input pulses (`dstCnt ≤ srcCnt`), and
    every input pulse is accounted for across drained output (`dstCnt`), exposed
    destination backlog (`dstPending.toNat`), and CDC pipeline in-flight events. -/
theorem pulse_accum_conservation {aw stages : Nat} (hst : stages ≥ 2)
    (s : PulseAccumState aw stages) (hinv : PulseAccumInv hst s) :
    s.dstCnt ≤ s.srcCnt ∧
    (s.dstPending hst).toNat = s.syncCnt ⟨stages - 1, by omega⟩ - s.dstCnt ∧
    s.dstCnt + (s.dstPending hst).toNat + (s.srcCnt - s.syncCnt ⟨stages - 1, by omega⟩) =
      s.srcCnt := by
  have h_chain := chain_mono_trans hst s hinv ⟨stages - 1, by omega⟩
  have h_dst := hinv.dst_le_tail
  have h_room := hinv.room_lt
  have h_tail_eq : s.dstSrcBin hst = BitVec.ofNat (aw + 1) (s.syncCnt ⟨stages - 1, by omega⟩) := by
    unfold PulseAccumState.dstSrcBin PulseAccumState.dstGray
    rw [hinv.chain_enc ⟨stages - 1, by omega⟩, grayToBin_binToGray]
  have h_pend : (s.dstPending hst).toNat = s.syncCnt ⟨stages - 1, by omega⟩ - s.dstCnt := by
    unfold PulseAccumState.dstPending PulseAccumState.dstDrained
    rw [h_tail_eq]
    exact bitvec_sub_toNat_of_le h_dst (by omega)
  refine ⟨by omega, h_pend, by omega⟩

/-- Zero Spurious Drain Theorem (both `.dstTick` and `.bothTick`): when
    `dstSrcBin = dstDrained`, a destination or simultaneous clock edge emits
    `dstPulse = false` and leaves `dstCnt` unchanged. -/
theorem pulse_accum_no_spurious_drain {aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseAccumState aw stages)
    (hstep : PulseAccumStep hst s₁ .dstTick s₂)
    (hnone : s₁.dstSrcBin hst = s₁.dstDrained) :
    s₂.dstPulse = false ∧ s₂.dstCnt = s₁.dstCnt := by
  cases hstep
  simp [pulseAccumDstUpdate, hnone]

theorem pulse_accum_no_spurious_drain_both {aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseAccumState aw stages) (srcPulse : Bool)
    (hstep : PulseAccumStep hst s₁ (.bothTick srcPulse) s₂)
    (hnone : s₁.dstSrcBin hst = s₁.dstDrained) :
    s₂.dstPulse = false ∧ s₂.dstCnt = s₁.dstCnt := by
  cases hstep
  simp [pulseAccumBothUpdate, hnone]

/-- Fast-Source Back-to-Back Burst Theorem (`src_clk >> dst_clk`, zero backpressure):
    Given bounded backlog (`srcCnt + 2 - dstCnt < 2^(aw+1)`), `!srcRstBusy`, and `< T_src_clk`
    skew settlement (dedicated `.srcSettle`), two consecutive `.srcTick true` pulses execute
    with ZERO intervening `.dstTick` while strictly preserving `PulseAccumInv`. -/
theorem pulse_accum_consecutive_fast_burst {aw stages : Nat} (hst : stages ≥ 2)
    (s₁ : PulseAccumState aw stages) (hinv : PulseAccumInv hst s₁)
    (hrst : s₁.srcRstN = true) (hnbusy : s₁.srcRstBusy = false)
    (hnone : s₁.grayWire.pendingOld = none)
    (hroom : s₁.srcCnt + 2 - s₁.dstCnt < 2 ^ (aw + 1)) :
    ∃ s₂ s_settle s₃,
      PulseAccumStep hst s₁ (.srcTick true) s₂ ∧
      PulseAccumStep hst s₂ .srcSettle s_settle ∧
      PulseAccumStep hst s_settle (.srcTick true) s₃ ∧
      PulseAccumInv hst s₃ ∧
      s₃.srcCnt = s₁.srcCnt + 2 ∧ s₃.dstCnt = s₁.dstCnt := by
  let s₂ := pulseAccumSrcUpdate s₁ true
  have hs1 : PulseAccumStep hst s₁ (.srcTick true) s₂ :=
    PulseAccumStep.srcTick s₁ true hrst (fun _ => hnone) (fun _ => by omega)
  have hinv2 := pulse_accum_inv_preserved hst s₁ s₂ _ hinv hs1
  let s_settle : PulseAccumState aw stages := { s₂ with grayWire := s₂.grayWire.settle }
  have hs2 : PulseAccumStep hst s₂ .srcSettle s_settle := PulseAccumStep.srcSettle s₂
  have hinv_s := pulse_accum_inv_preserved hst s₂ s_settle _ hinv2 hs2
  let s₃ := pulseAccumSrcUpdate s_settle true
  have hroom3 : s_settle.srcCnt + 1 - s_settle.dstCnt < 2 ^ (aw + 1) := by
    simp [s_settle, s₂, pulseAccumSrcUpdate, hrst, hnbusy]; omega
  have hs3 : PulseAccumStep hst s_settle (.srcTick true) s₃ :=
    PulseAccumStep.srcTick s_settle true (by simp [s_settle, s₂, pulseAccumSrcUpdate, hrst])
      (fun _ => rfl) (fun _ => hroom3)
  have hinv3 := pulse_accum_inv_preserved hst s_settle s₃ _ hinv_s hs3
  exact ⟨s₂, s_settle, s₃, hs1, hs2, hs3, hinv3,
    by simp [s₃, s_settle, s₂, pulseAccumSrcUpdate, hrst, hnbusy],
    by simp [s₃, s_settle, s₂, pulseAccumSrcUpdate]⟩

/-- Coordinated Reset & Busy-Gating Safety Theorem (`COORD_RST = 1`):
    1) `.coordReset` forces both reset lines low and sets `srcRstBusy = true, dstRstBusy = true`.
    2) While `srcRstBusy = true`, `.srcTick true` cannot increment `srcCnt`; while `dstRstBusy = true`,
       `.dstTick` keeps `dstPulse = false` and `dstCnt = 0`. -/
theorem pulse_accum_coord_reset_safe {aw stages : Nat} (hst : stages ≥ 2)
    (s₀ s₁ s₂ : PulseAccumState aw stages) (hinv : PulseAccumInv hst s₀)
    (hrst : PulseAccumStep hst s₀ .coordReset s₁)
    (hrel : PulseAccumStep hst s₁ .asyncReleaseSrc s₂) :
    PulseAccumInv hst s₁ ∧ PulseAccumInv hst s₂ ∧
    s₁.srcRstBusy = true ∧ s₂.srcRstBusy = true ∧ s₂.dstRstN = false ∧
    (pulseAccumSrcUpdate s₂ true).srcCnt = 0 ∧
    (∀ q0, (pulseAccumDstUpdate hst s₂ q0).dstPulse = false) := by
  have hi1 := pulse_accum_inv_preserved hst s₀ s₁ _ hinv hrst
  have hi2 := pulse_accum_inv_preserved hst s₁ s₂ _ hi1 hrel
  cases hrst; cases hrel
  refine ⟨hi1, hi2, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Drain Liveness Theorem: whenever `dstSrcBin ≠ dstDrained` and `!dstRstBusy`, a destination tick
    emits `dstPulse = true`, increments `dstCnt` by 1, and preserves `PulseAccumInv`. -/
theorem pulse_accum_drain_liveness {aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseAccumState aw stages) (hinv : PulseAccumInv hst s₁)
    (hstep : PulseAccumStep hst s₁ .dstTick s₂)
    (hnbusy : s₁.dstRstBusy = false)
    (hne : s₁.dstSrcBin hst ≠ s₁.dstDrained) :
    PulseAccumInv hst s₂ ∧ s₂.dstPulse = true ∧ s₂.dstCnt = s₁.dstCnt + 1 := by
  have hinv2 := pulse_accum_inv_preserved hst s₁ s₂ _ hinv hstep
  cases hstep with
  | dstTick _ hrst _ =>
    have hbne : (s₁.dstSrcBin hst != s₁.dstDrained) = true := bne_iff_ne.mpr hne
    exact ⟨hinv2, by simp [pulseAccumDstUpdate, hrst, hnbusy, hbne], by simp [pulseAccumDstUpdate, hrst, hnbusy, hbne]⟩

end CDCForge
