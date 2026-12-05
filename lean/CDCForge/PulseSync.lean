/-
  CDCForge.PulseSync — Closed-Loop Toggle Pulse Synchronizer (`cdcforge_pulse_sync.sv`)
  Proved for ALL `stages >= 2` under arbitrary asynchronous dual-clock interleavings,
  transition-window metastable sampling (Fix C1), asymmetric reset release (Fix S4),
  exact 1-to-1 pulse conservation (`dstEmitted <= srcCnt <= dstEmitted + 2`,
  `srcCnt - 1 <= dstToggleSyncCnt <= srcCnt`), and bounded-cycle liveness.

  Zero Mathlib, zero `sorry`.
-/
import CDCForge.SyncFF

namespace CDCForge

/-- State of `cdcforge_pulse_sync.sv` plus unwrapped ghost toggle counts. -/
structure PulseSyncState (stages : Nat) where
  srcRstN : Bool
  dstRstN : Bool
  srcToggle : Bool
  fwdWire : BoolWire
  fwdSync : Fin stages → Bool
  dstToggleD : Bool
  dstPulse : Bool
  ackWire : BoolWire
  ackSync : Fin stages → Bool
  -- Unwrapped ghost counters
  srcCnt : Nat
  fwdCnt : Fin stages → Nat
  dstCnt : Nat
  ackCnt : Fin stages → Nat
  dstEmitted : Nat

def PulseSyncState.srcBusy {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages) : Bool :=
  s.srcToggle != s.ackSync ⟨stages - 1, by omega⟩

def PulseSyncState.dstToggleSync {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages) : Bool :=
  s.fwdSync ⟨stages - 1, by omega⟩

def PulseSyncState.init (stages : Nat) (srcRst dstRst : Bool := true) : PulseSyncState stages :=
  { srcRstN := srcRst
  , dstRstN := dstRst
  , srcToggle := false
  , fwdWire := BoolWire.init false
  , fwdSync := fun _ => false
  , dstToggleD := false
  , dstPulse := false
  , ackWire := BoolWire.init false
  , ackSync := fun _ => false
  , srcCnt := 0
  , fwdCnt := fun _ => 0
  , dstCnt := 0
  , ackCnt := fun _ => 0
  , dstEmitted := 0 }

/-- Next-state constructors matching `cdcforge_pulse_sync.sv` lines 33–75. -/
def pulseSrcUpdate {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages)
    (srcPulse qAck0 : Bool) : PulseSyncState stages :=
  let accept := srcPulse && !(s.srcBusy hst)
  let nextSrcTog := if accept then !s.srcToggle else s.srcToggle
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let ackTop := s.fwdCnt ⟨stages - 1, by omega⟩
  let nextAck0 := resolveStage0Cnt s.ackWire ackTop qAck0
  { s with
    srcToggle := nextSrcTog
    fwdWire := s.fwdWire.launch nextSrcTog
    ackWire := s.ackWire.settle
    ackSync := shiftStage qAck0 s.ackSync
    srcCnt := nextSrcCnt
    ackCnt := shiftStage nextAck0 s.ackCnt }

def pulseDstUpdate {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages)
    (qFwd0 : Bool) : PulseSyncState stages :=
  let dstTogSync := s.dstToggleSync hst
  let nextPulse := dstTogSync != s.dstToggleD
  let nextFwd0 := resolveStage0Cnt s.fwdWire s.srcCnt qFwd0
  let nextDstTogSync := s.fwdSync ⟨stages - 2, by omega⟩
  { s with
    fwdWire := s.fwdWire.settle
    fwdSync := shiftStage qFwd0 s.fwdSync
    dstToggleD := dstTogSync
    dstPulse := nextPulse
    ackWire := s.ackWire.launch nextDstTogSync
    fwdCnt := shiftStage nextFwd0 s.fwdCnt
    dstCnt := s.fwdCnt ⟨stages - 1, by omega⟩
    dstEmitted := if nextPulse then s.dstEmitted + 1 else s.dstEmitted }

def pulseBothUpdate {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages)
    (srcPulse qFwd0 qAck0 : Bool) : PulseSyncState stages :=
  let accept := srcPulse && !(s.srcBusy hst)
  let nextSrcTog := if accept then !s.srcToggle else s.srcToggle
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let dstTogSync := s.dstToggleSync hst
  let nextPulse := dstTogSync != s.dstToggleD
  let ackTop := s.fwdCnt ⟨stages - 1, by omega⟩
  let nextAck0 := resolveStage0Cnt s.ackWire ackTop qAck0
  let nextFwd0 := resolveStage0Cnt s.fwdWire s.srcCnt qFwd0
  let nextDstTogSync := s.fwdSync ⟨stages - 2, by omega⟩
  { s with
    srcToggle := nextSrcTog
    fwdWire := (s.fwdWire.settle).launch nextSrcTog
    fwdSync := shiftStage qFwd0 s.fwdSync
    dstToggleD := dstTogSync
    dstPulse := nextPulse
    ackWire := (s.ackWire.settle).launch nextDstTogSync
    ackSync := shiftStage qAck0 s.ackSync
    srcCnt := nextSrcCnt
    fwdCnt := shiftStage nextFwd0 s.fwdCnt
    dstCnt := ackTop
    ackCnt := shiftStage nextAck0 s.ackCnt
    dstEmitted := if nextPulse then s.dstEmitted + 1 else s.dstEmitted }

inductive PulseSyncStep {stages : Nat} (hst : stages ≥ 2) :
    PulseSyncState stages → (ClockEvent × Bool) → PulseSyncState stages → Prop where
  | srcTick (s : PulseSyncState stages) (srcPulse qAck0 : Bool)
      (h_rst : s.srcRstN = true) (h_ack : s.ackWire.sample qAck0) :
      PulseSyncStep hst s (.srcTick, srcPulse) (pulseSrcUpdate hst s srcPulse qAck0)
  | dstTick (s : PulseSyncState stages) (qFwd0 : Bool)
      (h_rst : s.dstRstN = true) (h_fwd : s.fwdWire.sample qFwd0) :
      PulseSyncStep hst s (.dstTick, false) (pulseDstUpdate hst s qFwd0)
  | bothTick (s : PulseSyncState stages) (srcPulse qFwd0 qAck0 : Bool)
      (h_srst : s.srcRstN = true) (h_drst : s.dstRstN = true)
      (h_fwd : s.fwdWire.sample qFwd0) (h_ack : s.ackWire.sample qAck0) :
      PulseSyncStep hst s (.bothTick, srcPulse) (pulseBothUpdate hst s srcPulse qFwd0 qAck0)
  | releaseSrcRst (s : PulseSyncState stages) (h : s.srcRstN = false) :
      PulseSyncStep hst s (.asyncResetSrc, false) { s with srcRstN := true }
  | releaseDstRst (s : PulseSyncState stages) (h : s.dstRstN = false) :
      PulseSyncStep hst s (.asyncResetDst, false) { s with dstRstN := true }

/-- Monotone ring-phase invariant for `cdcforge_pulse_sync.sv` across arbitrary `stages >= 2`. -/
structure PulseSyncInv {stages : Nat} (hst : stages ≥ 2) (s : PulseSyncState stages) : Prop where
  stog : s.srcToggle = parityBit s.srcCnt
  fs : ∀ i : Fin stages, s.fwdSync i = parityBit (s.fwdCnt i)
  dtd : s.dstToggleD = parityBit s.dstCnt
  as_eq : ∀ i : Fin stages, s.ackSync i = parityBit (s.ackCnt i)
  fwv : s.fwdWire.val = s.srcToggle
  fwp : ∀ old, s.fwdWire.pendingOld = some old →
    0 < s.srcCnt ∧ old = parityBit (s.srcCnt - 1) ∧ s.fwdCnt ⟨0, by omega⟩ ≤ s.srcCnt - 1
  awv : s.ackWire.val = s.dstToggleSync hst
  awp : ∀ old, s.ackWire.pendingOld = some old →
    0 < s.fwdCnt ⟨stages - 1, by omega⟩ ∧
    old = parityBit (s.fwdCnt ⟨stages - 1, by omega⟩ - 1) ∧
    s.ackCnt ⟨0, by omega⟩ ≤ s.fwdCnt ⟨stages - 1, by omega⟩ - 1
  amono : ∀ i j : Fin stages, i.val ≤ j.val → s.ackCnt j ≤ s.ackCnt i
  af : s.ackCnt ⟨0, by omega⟩ ≤ s.fwdCnt ⟨stages - 1, by omega⟩
  fmono : ∀ i j : Fin stages, i.val ≤ j.val → s.fwdCnt j ≤ s.fwdCnt i
  fs_le : s.fwdCnt ⟨0, by omega⟩ ≤ s.srcCnt
  sa_le : s.srcCnt ≤ s.ackCnt ⟨stages - 1, by omega⟩ + 1
  de : s.dstEmitted = s.dstCnt
  df : s.dstCnt ≤ s.fwdCnt ⟨stages - 1, by omega⟩
  fd1 : s.fwdCnt ⟨stages - 1, by omega⟩ ≤ s.dstCnt + 1
  dgap : s.dstCnt < s.fwdCnt ⟨stages - 1, by omega⟩ →
    s.fwdCnt ⟨stages - 2, by omega⟩ = s.fwdCnt ⟨stages - 1, by omega⟩
  srst : s.srcRstN = false → s.srcCnt = 0 ∧ s.ackCnt ⟨stages - 1, by omega⟩ = 0
  drst : s.dstRstN = false → s.fwdCnt ⟨stages - 1, by omega⟩ = 0 ∧ s.dstCnt = 0

theorem pulse_sync_inv_init (stages : Nat) (hst : stages ≥ 2) (srcRst dstRst : Bool) :
    PulseSyncInv hst (PulseSyncState.init stages srcRst dstRst) :=
  { stog := rfl
  , fs := fun _ => rfl
  , dtd := rfl
  , as_eq := fun _ => rfl
  , fwv := rfl
  , fwp := fun _ h => by simp [PulseSyncState.init, BoolWire.init] at h
  , awv := rfl
  , awp := fun _ h => by simp [PulseSyncState.init, BoolWire.init] at h
  , amono := fun _ _ _ => Nat.le_refl _
  , af := Nat.le_refl _
  , fmono := fun _ _ _ => Nat.le_refl _
  , fs_le := Nat.le_refl _
  , sa_le := by simp [PulseSyncState.init]
  , de := rfl
  , df := Nat.le_refl _
  , fd1 := by simp [PulseSyncState.init]
  , dgap := fun h => by simp [PulseSyncState.init] at h
  , srst := fun _ => ⟨rfl, rfl⟩
  , drst := fun _ => ⟨rfl, rfl⟩ }

private theorem shift_parity {stages : Nat} (q0 : Bool) (sync : Fin stages → Bool)
    (n0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = parityBit n0) (hs : ∀ i : Fin stages, sync i = parityBit (cnt i)) :
    ∀ i : Fin stages, shiftStage q0 sync i = parityBit (shiftStage n0 cnt i) := by
  intro i
  by_cases hi0 : i.val = 0
  · simp [hi0, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

private theorem pulse_busy_iff {stages : Nat} (hst : stages ≥ 2)
    (s : PulseSyncState stages) (hinv : PulseSyncInv hst s) :
    s.srcBusy hst = true ↔ s.srcCnt = s.ackCnt ⟨stages - 1, by omega⟩ + 1 := by
  unfold PulseSyncState.srcBusy
  rw [hinv.stog, hinv.as_eq ⟨stages - 1, by omega⟩]
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.fmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hle : s.ackCnt ⟨stages - 1, by omega⟩ ≤ s.srcCnt :=
    Nat.le_trans h1 (Nat.le_trans hinv.af (Nat.le_trans h2 hinv.fs_le))
  have hp := parityBit_eq_of_le_succ hle hinv.sa_le
  have hsa := hinv.sa_le
  cases hb1 : parityBit s.srcCnt <;> cases hb2 : parityBit (s.ackCnt ⟨stages - 1, by omega⟩) <;>
    simp_all <;> omega

private theorem pulse_dst_emit_eq {stages : Nat} (hst : stages ≥ 2)
    (s : PulseSyncState stages) (hinv : PulseSyncInv hst s) :
    (if (s.dstToggleSync hst != s.dstToggleD) = true then s.dstEmitted + 1 else s.dstEmitted) =
    s.fwdCnt ⟨stages - 1, by omega⟩ := by
  have h_iff : (s.dstToggleSync hst != s.dstToggleD) = true ↔
      s.fwdCnt ⟨stages - 1, by omega⟩ = s.dstCnt + 1 := by
    unfold PulseSyncState.dstToggleSync
    rw [hinv.fs ⟨stages - 1, by omega⟩, hinv.dtd]
    have hp := parityBit_eq_of_le_succ hinv.df hinv.fd1
    have hdf := hinv.df; have hfd := hinv.fd1
    cases hb1 : parityBit (s.fwdCnt ⟨stages - 1, by omega⟩) <;>
      cases hb2 : parityBit s.dstCnt <;> simp_all <;> omega
  by_cases hp : (s.dstToggleSync hst != s.dstToggleD) = true
  · simp [hp, hinv.de, h_iff.mp hp]
  · have h2 : s.fwdCnt ⟨stages - 1, by omega⟩ ≠ s.dstCnt + 1 := fun e => hp (h_iff.mpr e)
    have hf : (s.dstToggleSync hst != s.dstToggleD) = false := by
      cases bx : (s.dstToggleSync hst != s.dstToggleD) <;> simp_all
    simp [hf, hinv.de]; have := hinv.df; have := hinv.fd1; omega

theorem pulse_sync_inv_preserved {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages) (ev : ClockEvent × Bool)
    (hinv : PulseSyncInv hst s₁) (hstep : PulseSyncStep hst s₁ ev s₂) :
    PulseSyncInv hst s₂ := by
  have h_ack_mono_all : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackCnt ⟨0, by omega⟩ :=
    hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_fwd_mono_all : s₁.fwdCnt ⟨stages - 1, by omega⟩ ≤ s₁.fwdCnt ⟨0, by omega⟩ :=
    hinv.fmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_ack_le_fwd : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 1, by omega⟩ :=
    Nat.le_trans h_ack_mono_all hinv.af
  have h_busy_iff := pulse_busy_iff hst s₁ hinv
  cases hstep with
  | releaseSrcRst h =>
    exact { hinv with srst := fun h0 => by cases h0 }
  | releaseDstRst h =>
    exact { hinv with drst := fun h0 => by cases h0 }
  | srcTick srcPulse qAck0 h_rst h_ack =>
    have hack_res := resolveStage0Cnt_eq s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩)
      (s₁.ackCnt ⟨0, by omega⟩) qAck0 (hinv.awv.trans (hinv.fs ⟨stages - 1, by omega⟩))
      hinv.awp (fun _ => hinv.af) h_ack
    have hack_mono' := shiftStage_mono hst _ s₁.ackCnt hinv.amono hack_res.2.1
    have h_as' := shift_parity qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
    have h_ack_last' : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤
        shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0)
          s₁.ackCnt ⟨stages - 1, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]
      exact hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    by_cases hacc : (srcPulse && !(s₁.srcBusy hst)) = true
    · have hnbusy : s₁.srcBusy hst = false := by cases hb : s₁.srcBusy hst <;> simp [hb] at hacc ⊢
      have hsrc_eq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ := by
        by_cases heq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩
        · exact heq
        · have hle : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans h_ack_le_fwd (Nat.le_trans h_fwd_mono_all hinv.fs_le)
          have hsa := hinv.sa_le
          have h1 : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ + 1 := by omega
          rw [h_busy_iff.mpr h1] at hnbusy; cases hnbusy
      have h_f0_eq : s₁.fwdCnt ⟨0, by omega⟩ = s₁.srcCnt := by
        have := hinv.fs_le; omega
      exact
        { stog := (by dsimp [pulseSrcUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , fs := hinv.fs
        , dtd := hinv.dtd
        , as_eq := h_as'
        , fwv := (by dsimp [pulseSrcUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , fwp := (by
            dsimp [pulseSrcUpdate]
            simp only [hacc, ↓reduceIte]
            intro old hold
            cases hpo : s₁.fwdWire.pendingOld with
            | none =>
              unfold BoolWire.launch at hold
              rw [hpo, hinv.fwv] at hold
              cases hb : s₁.srcToggle <;> simp [hb] at hold <;>
                (rw [hold, ← hb, hinv.stog]; exact ⟨by omega, by simp, by omega⟩)
            | some old0 =>
              have := hinv.fwp old0 hpo; omega)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [pulseSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , af := (by dsimp [pulseSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , fmono := hinv.fmono
        , fs_le := (by dsimp [pulseSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , sa_le := (by dsimp [pulseSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , de := hinv.de
        , df := hinv.df
        , fd1 := hinv.fd1
        , dgap := hinv.dgap
        , srst := (fun h0 => by dsimp [pulseSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
    · have hacc_f : (srcPulse && !(s₁.srcBusy hst)) = false := by
        cases ha : (srcPulse && !(s₁.srcBusy hst))
        · rfl
        · exact absurd ha hacc
      exact
        { stog := (by dsimp [pulseSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
        , fs := hinv.fs
        , dtd := hinv.dtd
        , as_eq := h_as'
        , fwv := (by dsimp [pulseSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , fwp := (by
            dsimp [pulseSrcUpdate]
            simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [hinv.fwv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.fwp old hold)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [pulseSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , af := (by dsimp [pulseSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , fmono := hinv.fmono
        , fs_le := (by dsimp [pulseSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.fs_le)
        , sa_le := (by dsimp [pulseSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; have := hinv.sa_le; omega)
        , de := hinv.de
        , df := hinv.df
        , fd1 := hinv.fd1
        , dgap := hinv.dgap
        , srst := (fun h0 => by dsimp [pulseSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
  | dstTick qFwd0 h_rst h_fwd =>
    have hfwd_res := resolveStage0Cnt_eq s₁.fwdWire s₁.srcCnt (s₁.fwdCnt ⟨0, by omega⟩) qFwd0
      (hinv.fwv.trans hinv.stog) hinv.fwp (fun _ => hinv.fs_le) h_fwd
    have hfwd_mono' := shiftStage_mono hst _ s₁.fwdCnt hinv.fmono hfwd_res.2.1
    have h_fs' := shift_parity qFwd0 s₁.fwdSync _ s₁.fwdCnt hfwd_res.1 hinv.fs
    have h_fwd_last' : shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0)
        s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_fwd_last_le_prev : s₁.fwdCnt ⟨stages - 1, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 2, by omega⟩ :=
      hinv.fmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_prev_le_succ : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 1, by omega⟩ + 1 := by
      have h1 : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
        Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.fs_le
      have := hinv.sa_le; omega
    have h_gap' : s₁.fwdCnt ⟨stages - 1, by omega⟩ < s₁.fwdCnt ⟨stages - 2, by omega⟩ →
        shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt ⟨stages - 2, by omega⟩ =
        s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
      intro hlt
      have heq_dst : s₁.dstCnt = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by
        by_cases hlt_d : s₁.dstCnt < s₁.fwdCnt ⟨stages - 1, by omega⟩
        · have := hinv.dgap hlt_d; omega
        · have := hinv.df; omega
      by_cases hs2 : stages - 2 = 0
      · rw [shiftStage_zero _ _ _ (by dsimp; omega)]
        have h_res_le := hfwd_res.2.2
        have h_res_ge := hfwd_res.2.1
        have h_f0 : s₁.fwdCnt ⟨0, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have := hinv.sa_le; omega
      · rw [shiftStage_pos _ _ _ (by dsimp; omega)]
        have h_m1 : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 3, by omega⟩ :=
          hinv.fmono ⟨stages - 3, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)
        have h_m2 : s₁.fwdCnt ⟨stages - 3, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨stages - 3, by omega⟩ (by dsimp; omega)) hinv.fs_le
        have h_f3 : s₁.fwdCnt ⟨(⟨stages - 2, by omega⟩ : Fin stages).val - 1, by omega⟩ =
            s₁.fwdCnt ⟨stages - 3, by omega⟩ := rfl
        rw [h_f3]
        have := hinv.sa_le; omega
    exact
      { stog := hinv.stog
      , fs := h_fs'
      , dtd := hinv.fs ⟨stages - 1, by omega⟩
      , as_eq := hinv.as_eq
      , fwv := hinv.fwv
      , fwp := fun _ h => by dsimp [pulseDstUpdate] at h; simp at h
      , awv := by
          unfold PulseSyncState.dstToggleSync
          dsimp [pulseDstUpdate]
          rw [shiftStage_pos _ _ _ (by dsimp; omega), BoolWire.launch_val]
          rfl
      , awp := by
          dsimp [pulseDstUpdate]
          rw [h_fwd_last']
          intro old hold
          cases hpo : s₁.ackWire.pendingOld with
          | none =>
            unfold BoolWire.launch at hold
            rw [hpo] at hold
            by_cases hb : (s₁.fwdSync ⟨stages - 2, by omega⟩ == s₁.ackWire.val)
            · simp [hb, hpo] at hold
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hold
              have hne : s₁.fwdSync ⟨stages - 2, by omega⟩ ≠ s₁.ackWire.val :=
                fun e => hb (beq_iff_eq.mpr e)
              rw [hinv.awv, PulseSyncState.dstToggleSync, hinv.fs ⟨stages - 1, by omega⟩,
                hinv.fs ⟨stages - 2, by omega⟩] at hne
              have hlt : s₁.fwdCnt ⟨stages - 1, by omega⟩ < s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
                by_cases he : s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩
                · exact absurd (congrArg parityBit he.symm) hne
                · omega
              refine ⟨by omega, ?_, by have := hinv.af; omega⟩
              rw [← hold, hinv.awv, PulseSyncState.dstToggleSync, hinv.fs ⟨stages - 1, by omega⟩]
              have : s₁.fwdCnt ⟨stages - 2, by omega⟩ - 1 = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by omega
              rw [this]
          | some old0 =>
            rcases hinv.awp old0 hpo with ⟨hpos0, hold0, hack0⟩
            have h_same : s₁.fwdCnt ⟨stages - 2, by omega⟩ = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by
              have h1 : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
                Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.fs_le
              have := hinv.sa_le; omega
            unfold BoolWire.launch at hold
            rw [hinv.awv, PulseSyncState.dstToggleSync, hinv.fs ⟨stages - 1, by omega⟩,
              hinv.fs ⟨stages - 2, by omega⟩, h_same] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            rw [hold] at hpo
            simp only [Option.some.injEq] at hpo
            rw [hpo, h_same]
            exact ⟨hpos0, hold0, hack0⟩
      , amono := hinv.amono
      , af := by dsimp [pulseDstUpdate]; rw [h_fwd_last']; exact Nat.le_trans hinv.af h_fwd_last_le_prev
      , fmono := hfwd_mono'
      , fs_le := (by dsimp [pulseDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hfwd_res.2.2)
      , sa_le := hinv.sa_le
      , de := pulse_dst_emit_eq hst s₁ hinv
      , df := (by dsimp [pulseDstUpdate]; rw [h_fwd_last']; exact h_fwd_last_le_prev)
      , fd1 := (by dsimp [pulseDstUpdate]; rw [h_fwd_last']; omega)
      , dgap := (by dsimp [pulseDstUpdate]; rw [h_fwd_last']; exact h_gap')
      , srst := hinv.srst
      , drst := (fun h0 => by dsimp [pulseDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
  | bothTick srcPulse qFwd0 qAck0 h_srst h_drst h_fwd h_ack =>
    have hfwd_res := resolveStage0Cnt_eq s₁.fwdWire s₁.srcCnt (s₁.fwdCnt ⟨0, by omega⟩) qFwd0
      (hinv.fwv.trans hinv.stog) hinv.fwp (fun _ => hinv.fs_le) h_fwd
    have hack_res := resolveStage0Cnt_eq s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩)
      (s₁.ackCnt ⟨0, by omega⟩) qAck0 (hinv.awv.trans (hinv.fs ⟨stages - 1, by omega⟩))
      hinv.awp (fun _ => hinv.af) h_ack
    have hfwd_mono' := shiftStage_mono hst _ s₁.fwdCnt hinv.fmono hfwd_res.2.1
    have hack_mono' := shiftStage_mono hst _ s₁.ackCnt hinv.amono hack_res.2.1
    have h_fs' := shift_parity qFwd0 s₁.fwdSync _ s₁.fwdCnt hfwd_res.1 hinv.fs
    have h_as' := shift_parity qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
    have h_fwd_last' : shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0)
        s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_ack_last' : shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0)
        s₁.ackCnt ⟨stages - 1, by omega⟩ = s₁.ackCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_fwd_last_le_prev : s₁.fwdCnt ⟨stages - 1, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 2, by omega⟩ :=
      hinv.fmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_ack_last_ge : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackCnt ⟨stages - 2, by omega⟩ :=
      hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_prev_le_succ : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 1, by omega⟩ + 1 := by
      have h1 : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
        Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.fs_le
      have := hinv.sa_le; omega
    have h_gap' : s₁.fwdCnt ⟨stages - 1, by omega⟩ < s₁.fwdCnt ⟨stages - 2, by omega⟩ →
        shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt ⟨stages - 2, by omega⟩ =
        s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
      intro hlt
      have heq_dst : s₁.dstCnt = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by
        by_cases hlt_d : s₁.dstCnt < s₁.fwdCnt ⟨stages - 1, by omega⟩
        · have := hinv.dgap hlt_d; omega
        · have := hinv.df; omega
      by_cases hs2 : stages - 2 = 0
      · rw [shiftStage_zero _ _ _ (by dsimp; omega)]
        have h_res_le := hfwd_res.2.2
        have h_res_ge := hfwd_res.2.1
        have h_f0 : s₁.fwdCnt ⟨0, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
          congr 1; ext; dsimp; omega
        have := hinv.sa_le; omega
      · rw [shiftStage_pos _ _ _ (by dsimp; omega)]
        have h_m1 : s₁.fwdCnt ⟨stages - 2, by omega⟩ ≤ s₁.fwdCnt ⟨stages - 3, by omega⟩ :=
          hinv.fmono ⟨stages - 3, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)
        have h_m2 : s₁.fwdCnt ⟨stages - 3, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨stages - 3, by omega⟩ (by dsimp; omega)) hinv.fs_le
        have h_f3 : s₁.fwdCnt ⟨(⟨stages - 2, by omega⟩ : Fin stages).val - 1, by omega⟩ =
            s₁.fwdCnt ⟨stages - 3, by omega⟩ := rfl
        rw [h_f3]
        have := hinv.sa_le; omega
    have h_ack_pend' : ∀ old,
        ((s₁.ackWire.settle).launch (s₁.fwdSync ⟨stages - 2, by omega⟩)).pendingOld = some old →
        0 < s₁.fwdCnt ⟨stages - 2, by omega⟩ ∧
        old = parityBit (s₁.fwdCnt ⟨stages - 2, by omega⟩ - 1) ∧
        resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0 ≤
          s₁.fwdCnt ⟨stages - 2, by omega⟩ - 1 := by
      intro old hold
      unfold BoolWire.launch at hold
      rw [BoolWire.settle_pendingOld, BoolWire.settle_val] at hold
      by_cases hb : (s₁.fwdSync ⟨stages - 2, by omega⟩ == s₁.ackWire.val)
      · simp [hb] at hold
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hold
        have hne : s₁.fwdSync ⟨stages - 2, by omega⟩ ≠ s₁.ackWire.val := fun e => hb (beq_iff_eq.mpr e)
        rw [hinv.awv, PulseSyncState.dstToggleSync, hinv.fs ⟨stages - 1, by omega⟩,
          hinv.fs ⟨stages - 2, by omega⟩] at hne
        have hlt : s₁.fwdCnt ⟨stages - 1, by omega⟩ < s₁.fwdCnt ⟨stages - 2, by omega⟩ := by
          by_cases he : s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.fwdCnt ⟨stages - 2, by omega⟩
          · exact absurd (congrArg parityBit he.symm) hne
          · omega
        refine ⟨by omega, ?_, by have := hack_res.2.2; omega⟩
        rw [← hold, hinv.awv, PulseSyncState.dstToggleSync, hinv.fs ⟨stages - 1, by omega⟩]
        have : s₁.fwdCnt ⟨stages - 2, by omega⟩ - 1 = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by omega
        rw [this]
    have h_ack_top_le : resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0 ≤
        s₁.fwdCnt ⟨stages - 2, by omega⟩ := Nat.le_trans hack_res.2.2 h_fwd_last_le_prev
    by_cases hacc : (srcPulse && !(s₁.srcBusy hst)) = true
    · have hnbusy : s₁.srcBusy hst = false := by cases hb : s₁.srcBusy hst <;> simp [hb] at hacc ⊢
      have hsrc_eq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ := by
        by_cases heq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩
        · exact heq
        · have hle : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans h_ack_le_fwd (Nat.le_trans h_fwd_mono_all hinv.fs_le)
          have hsa := hinv.sa_le
          have h1 : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ + 1 := by omega
          rw [h_busy_iff.mpr h1] at hnbusy; cases hnbusy
      exact
        { stog := (by dsimp [pulseBothUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , fs := h_fs'
        , dtd := hinv.fs ⟨stages - 1, by omega⟩
        , as_eq := h_as'
        , fwv := (by dsimp [pulseBothUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , fwp := (by
            dsimp [pulseBothUpdate]
            simp only [hacc, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.fwv] at hold
            cases hb : s₁.srcToggle <;> simp [hb] at hold <;>
              (rw [hold, ← hb, hinv.stog]; refine ⟨by omega, by simp, ?_⟩;
               rw [shiftStage_zero _ _ _ (by dsimp)]; have := hfwd_res.2.2; omega))
        , awv := (by
            unfold PulseSyncState.dstToggleSync
            dsimp [pulseBothUpdate]
            rw [shiftStage_pos _ _ _ (by dsimp; omega), BoolWire.launch_val]
            rfl)
        , awp := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_ack_pend')
        , amono := hack_mono'
        , af := (by dsimp [pulseBothUpdate]; rw [shiftStage_zero _ _ _ (by dsimp), h_fwd_last']; exact h_ack_top_le)
        , fmono := hfwd_mono'
        , fs_le := (by dsimp [pulseBothUpdate]; simp only [hacc, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; have := hfwd_res.2.2; omega)
        , sa_le := (by dsimp [pulseBothUpdate]; simp only [hacc, ↓reduceIte]; rw [h_ack_last']; omega)
        , de := pulse_dst_emit_eq hst s₁ hinv
        , df := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_fwd_last_le_prev)
        , fd1 := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; omega)
        , dgap := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_gap')
        , srst := (fun h0 => by dsimp [pulseBothUpdate] at h0; rw [h_srst] at h0; cases h0)
        , drst := (fun h0 => by dsimp [pulseBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
    · have hacc_f : (srcPulse && !(s₁.srcBusy hst)) = false := by
        cases ha : (srcPulse && !(s₁.srcBusy hst))
        · rfl
        · exact absurd ha hacc
      exact
        { stog := (by dsimp [pulseBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
        , fs := h_fs'
        , dtd := hinv.fs ⟨stages - 1, by omega⟩
        , as_eq := h_as'
        , fwv := (by dsimp [pulseBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , fwp := (by
            dsimp [pulseBothUpdate]
            simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.fwv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            cases hold)
        , awv := (by
            unfold PulseSyncState.dstToggleSync
            dsimp [pulseBothUpdate]
            rw [shiftStage_pos _ _ _ (by dsimp; omega), BoolWire.launch_val]
            rfl)
        , awp := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_ack_pend')
        , amono := hack_mono'
        , af := (by dsimp [pulseBothUpdate]; rw [shiftStage_zero _ _ _ (by dsimp), h_fwd_last']; exact h_ack_top_le)
        , fmono := hfwd_mono'
        , fs_le := (by dsimp [pulseBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hfwd_res.2.2)
        , sa_le := (by dsimp [pulseBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
        , de := pulse_dst_emit_eq hst s₁ hinv
        , df := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_fwd_last_le_prev)
        , fd1 := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; omega)
        , dgap := (by dsimp [pulseBothUpdate]; rw [h_fwd_last']; exact h_gap')
        , srst := (fun h0 => by dsimp [pulseBothUpdate] at h0; rw [h_srst] at h0; cases h0)
        , drst := (fun h0 => by dsimp [pulseBothUpdate] at h0; rw [h_drst] at h0; cases h0) }

/-! ### Contract Safety & Conservation Theorems -/

theorem pulse_conservation {stages : Nat} (hst : stages ≥ 2)
    (s : PulseSyncState stages) (hinv : PulseSyncInv hst s) :
    s.dstEmitted ≤ s.srcCnt ∧
    s.srcCnt ≤ s.dstEmitted + 2 ∧
    s.fwdCnt ⟨stages - 1, by omega⟩ ≤ s.srcCnt ∧
    s.srcCnt ≤ s.fwdCnt ⟨stages - 1, by omega⟩ + 1 := by
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.fmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.af; have := hinv.fs_le; have := hinv.sa_le
  have := hinv.de; have := hinv.df; have := hinv.fd1
  omega

theorem no_toggle_when_busy {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages) (srcPulse : Bool)
    (hbusy : s₁.srcBusy hst = true)
    (hstep : PulseSyncStep hst s₁ (.srcTick, srcPulse) s₂) :
    s₂.srcToggle = s₁.srcToggle := by
  cases hstep
  simp [pulseSrcUpdate, hbusy]

theorem no_toggle_when_idle {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages)
    (hstep : PulseSyncStep hst s₁ (.srcTick, false) s₂) :
    s₂.srcToggle = s₁.srcToggle := by
  cases hstep
  simp [pulseSrcUpdate]

theorem no_spurious_dst_pulse {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages)
    (hstep : PulseSyncStep hst s₁ (.dstTick, false) s₂)
    (hpulse : s₂.dstPulse = true) :
    s₁.dstToggleSync hst ≠ s₁.dstToggleD := by
  cases hstep
  simp only [pulseDstUpdate] at hpulse
  cases h1 : s₁.dstToggleSync hst <;> cases h2 : s₁.dstToggleD <;> simp_all

theorem asymmetric_reset_release_safe {stages : Nat} (hst : stages ≥ 2)
    (s₀ s₁ s₂ : PulseSyncState stages)
    (h0 : s₀ = PulseSyncState.init stages false false)
    (hr1 : PulseSyncStep hst s₀ (.asyncResetSrc, false) s₁)
    (hr2 : PulseSyncStep hst s₁ (.asyncResetDst, false) s₂) :
    PulseSyncInv hst s₂ ∧ s₂.srcRstN = true ∧ s₂.dstRstN = true := by
  subst h0
  have hi := pulse_sync_inv_init stages hst false false
  have hi1 := pulse_sync_inv_preserved hst _ _ _ hi hr1
  have hi2 := pulse_sync_inv_preserved hst _ _ _ hi1 hr2
  cases hr1; cases hr2
  exact ⟨hi2, rfl, rfl⟩

/-! ### Bounded Liveness Under Fair Ticks -/

def sumLag (n : Nat) (hi : Nat) (f : Fin n → Nat) : Nat :=
  (List.finRange n).map (fun i => hi - f i) |>.sum

theorem sum_map_le_of_pointwise {α : Type} (xs : List α) (g h : α → Nat)
    (hle : ∀ x ∈ xs, g x ≤ h x) :
    (xs.map g).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : g x ≤ h x := hle x (by simp)
    have h2 : (xs.map g).sum ≤ (xs.map h).sum := ih (fun y hy => hle y (by simp [hy]))
    omega

theorem sum_map_lt_of_pointwise {α : Type} (xs : List α) (g h : α → Nat)
    (hle : ∀ x ∈ xs, g x ≤ h x) (x0 : α) (hx0 : x0 ∈ xs) (hlt : g x0 < h x0) :
    (xs.map g).sum < (xs.map h).sum := by
  induction xs with
  | nil => simp at hx0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at hx0
    rcases hx0 with rfl | hmem
    · have h2 : (xs.map g).sum ≤ (xs.map h).sum :=
        sum_map_le_of_pointwise xs g h (fun y hy => hle y (by simp [hy]))
      omega
    · have h1 : g x ≤ h x := hle x (by simp)
      have h2 := ih (fun y hy => hle y (by simp [hy])) hmem
      omega

theorem shift_increases_from_gap {stages : Nat} (hst : stages ≥ 2)
    (q0 : Nat) (f : Fin stages → Nat)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → f j ≤ f i)
    (hq_ge : f ⟨0, by omega⟩ ≤ q0)
    (hlt : f ⟨stages - 1, by omega⟩ < q0) :
    (∀ i : Fin stages, f i ≤ shiftStage q0 f i) ∧
    ∃ k : Fin stages, f k < shiftStage q0 f k := by
  constructor
  · intro i
    by_cases hi0 : i.val = 0
    · rw [shiftStage_zero _ _ _ hi0]
      have : f i = f ⟨0, by omega⟩ := by congr 1; ext; omega
      omega
    · rw [shiftStage_pos _ _ _ (by omega)]
      exact hmono ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
  · by_cases h0 : f ⟨0, by omega⟩ < q0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [shiftStage_zero _ _ _ (by dsimp)]; exact h0
    · suffices h : ∀ m : Nat, ∀ hm : m < stages, f ⟨m, hm⟩ < q0 →
          ∃ k : Fin stages, f k < shiftStage q0 f k from
        h (stages - 1) (by omega) hlt
      intro m hm hfm
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hprev : f ⟨m', by omega⟩ < q0
        · exact ih (by omega) hprev
        · have heq : f ⟨m', by omega⟩ = q0 := by
            have := hmono ⟨0, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega); omega
          refine ⟨⟨m' + 1, hm⟩, ?_⟩
          rw [shiftStage_pos _ _ _ (by dsimp; omega)]
          change f ⟨m' + 1, hm⟩ < f ⟨m', by omega⟩
          omega

def wirePendBit (w : BoolWire) : Nat :=
  match w.pendingOld with
  | none => 0
  | some _ => 1

def pulseSyncMeasure {stages : Nat} (s : PulseSyncState stages) : Nat :=
  let fwdLag := sumLag stages s.srcCnt s.fwdCnt + wirePendBit s.fwdWire
  let dstLag := s.srcCnt - s.dstCnt
  let ackLag := sumLag stages s.srcCnt s.ackCnt + wirePendBit s.ackWire
  2 * (fwdLag + dstLag) + ackLag

theorem pulse_liveness_dst_decreases {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages)
    (hinv : PulseSyncInv hst s₁)
    (h_pending : s₁.dstCnt < s₁.srcCnt ∨ s₁.fwdWire.pendingOld.isSome = true)
    (hstep : PulseSyncStep hst s₁ (.dstTick, false) s₂) :
    pulseSyncMeasure s₂ < pulseSyncMeasure s₁ ∨ s₁.dstEmitted < s₂.dstEmitted := by
  cases hstep with
  | dstTick qFwd0 h_rst h_fwd =>
    by_cases hlt_d : s₁.dstCnt < s₁.fwdCnt ⟨stages - 1, by omega⟩
    · right
      have h1 : s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.fd1; omega
      have hnp : (s₁.dstToggleSync hst != s₁.dstToggleD) = true := by
        unfold PulseSyncState.dstToggleSync
        rw [hinv.fs ⟨stages - 1, by omega⟩, hinv.dtd, h1, parityBit_succ]
        cases parityBit s₁.dstCnt <;> rfl
      simp [pulseDstUpdate, hnp]
    · left
      have heq_dst : s₁.dstCnt = s₁.fwdCnt ⟨stages - 1, by omega⟩ := by have := hinv.df; omega
      have h_res := resolveStage0Cnt_eq s₁.fwdWire s₁.srcCnt (s₁.fwdCnt ⟨0, by omega⟩) qFwd0
        (hinv.fwv.trans hinv.stog) hinv.fwp (fun _ => hinv.fs_le) h_fwd
      have h_fwd_sum_le : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt) ≤
          sumLag stages s₁.srcCnt s₁.fwdCnt := by
        unfold sumLag
        apply sum_map_le_of_pointwise
        intro i _
        have hle : s₁.fwdCnt i ≤ shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt i := by
          by_cases hi0 : i.val = 0
          · rw [shiftStage_zero _ _ _ hi0]
            have : s₁.fwdCnt i = s₁.fwdCnt ⟨0, by omega⟩ := by congr 1; ext; omega
            omega
          · rw [shiftStage_pos _ _ _ (by omega)]
            exact hinv.fmono ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
        omega
      have h_ack_bound : wirePendBit (s₁.ackWire.launch (s₁.fwdSync ⟨stages - 2, by omega⟩)) ≤
          wirePendBit s₁.ackWire + 1 := by
        unfold wirePendBit
        cases (s₁.ackWire.launch (s₁.fwdSync ⟨stages - 2, by omega⟩)).pendingOld <;>
          cases s₁.ackWire.pendingOld <;> simp
      have h_dst_le : s₁.srcCnt - s₁.fwdCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt - s₁.dstCnt := by omega
      unfold pulseSyncMeasure
      dsimp only [pulseDstUpdate]
      have h_settle_zero : wirePendBit s₁.fwdWire.settle = 0 := by simp [wirePendBit]
      rw [h_settle_zero]
      cases hpo : s₁.fwdWire.pendingOld with
      | some old0 =>
        have h_w1 : wirePendBit s₁.fwdWire = 1 := by simp [wirePendBit, hpo]
        rw [h_w1]; omega
      | none =>
        have h_w0 : wirePendBit s₁.fwdWire = 0 := by simp [wirePendBit, hpo]
        rw [h_w0]
        have h_lt_src : s₁.dstCnt < s₁.srcCnt := by
          rcases h_pending with h | h
          · exact h
          · rw [hpo] at h; cases h
        have h_res_eq : resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0 = s₁.srcCnt := by
          unfold resolveStage0Cnt
          unfold BoolWire.sample BoolSample at h_fwd
          rw [hpo, Option.getD_none] at h_fwd
          have hq := boolSample_settled _ _ h_fwd
          simp [hq]
        have h_sh := shift_increases_from_gap hst s₁.srcCnt s₁.fwdCnt hinv.fmono hinv.fs_le (by omega)
        rcases h_sh with ⟨hle_f, k, hk_lt⟩
        rw [← h_res_eq] at hk_lt hle_f
        have h_fwd_sum_lt : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt) <
            sumLag stages s₁.srcCnt s₁.fwdCnt := by
          unfold sumLag
          refine sum_map_lt_of_pointwise (List.finRange stages) _ _ ?_ k (List.mem_finRange k) ?_
          · intro i _
            have := hle_f i
            have hle_src : shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt i ≤ s₁.srcCnt := by
              by_cases hi0 : i.val = 0
              · rw [shiftStage_zero _ _ _ hi0]; exact h_res.2.2
              · rw [shiftStage_pos _ _ _ (by omega)]
                exact Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp; omega)) hinv.fs_le
            omega
          · have hle_src : shiftStage (resolveStage0Cnt s₁.fwdWire s₁.srcCnt qFwd0) s₁.fwdCnt k ≤ s₁.srcCnt := by
              by_cases hk0 : k.val = 0
              · rw [shiftStage_zero _ _ _ hk0]; exact h_res.2.2
              · rw [shiftStage_pos _ _ _ (by omega)]
                exact Nat.le_trans (hinv.fmono ⟨0, by omega⟩ ⟨k.val - 1, by omega⟩ (by dsimp; omega)) hinv.fs_le
            have := hk_lt
            omega
        omega

theorem pulse_liveness_src_decreases {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : PulseSyncState stages)
    (hinv : PulseSyncInv hst s₁)
    (h_busy : s₁.srcBusy hst = true)
    (h_ack_ready : s₁.fwdCnt ⟨stages - 1, by omega⟩ = s₁.srcCnt)
    (hstep : PulseSyncStep hst s₁ (.srcTick, false) s₂) :
    pulseSyncMeasure s₂ < pulseSyncMeasure s₁ := by
  cases hstep with
  | srcTick _ qAck0 h_rst h_ack =>
    have hack_res := resolveStage0Cnt_eq s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩)
      (s₁.ackCnt ⟨0, by omega⟩) qAck0 (hinv.awv.trans (hinv.fs ⟨stages - 1, by omega⟩))
      hinv.awp (fun _ => hinv.af) h_ack
    have h_src_lt : s₁.ackCnt ⟨stages - 1, by omega⟩ < s₁.srcCnt := by
      have := (pulse_busy_iff hst s₁ hinv).mp h_busy; omega
    have h_fw_unchanged : (s₁.fwdWire.launch s₁.srcToggle).pendingOld = s₁.fwdWire.pendingOld := by
      unfold BoolWire.launch
      rw [hinv.fwv]
      simp
    unfold pulseSyncMeasure
    simp only [pulseSrcUpdate, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h_fwp_eq : wirePendBit (s₁.fwdWire.launch s₁.srcToggle) = wirePendBit s₁.fwdWire := by
      simp [wirePendBit, h_fw_unchanged]
    have h_settle_zero : wirePendBit s₁.ackWire.settle = 0 := by simp [wirePendBit]
    rw [h_fwp_eq, h_settle_zero]
    cases hpo : s₁.ackWire.pendingOld with
    | some old0 =>
      have h_ack_sum_le : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0) s₁.ackCnt) ≤
          sumLag stages s₁.srcCnt s₁.ackCnt := by
        unfold sumLag
        apply sum_map_le_of_pointwise
        intro i _
        have hle : s₁.ackCnt i ≤ shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0) s₁.ackCnt i := by
          by_cases hi0 : i.val = 0
          · rw [shiftStage_zero _ _ _ hi0]
            have : s₁.ackCnt i = s₁.ackCnt ⟨0, by omega⟩ := by congr 1; ext; omega
            omega
          · rw [shiftStage_pos _ _ _ (by omega)]
            exact hinv.amono ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
        omega
      have h_w1 : wirePendBit s₁.ackWire = 1 := by simp [wirePendBit, hpo]
      rw [h_w1]; omega
    | none =>
      have h_w0 : wirePendBit s₁.ackWire = 0 := by simp [wirePendBit, hpo]
      rw [h_w0]
      have h_res_eq : resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0 = s₁.srcCnt := by
        unfold resolveStage0Cnt
        unfold BoolWire.sample BoolSample at h_ack
        rw [hpo, Option.getD_none] at h_ack
        have hq := boolSample_settled _ _ h_ack
        simp [hq, h_ack_ready]
      have h_af_src : s₁.ackCnt ⟨0, by omega⟩ ≤ s₁.srcCnt := h_ack_ready ▸ hinv.af
      have h_sh := shift_increases_from_gap hst s₁.srcCnt s₁.ackCnt hinv.amono h_af_src h_src_lt
      rcases h_sh with ⟨hle_a, k, hk_lt⟩
      rw [← h_res_eq] at hk_lt hle_a
      have h_ack_sum_lt : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0) s₁.ackCnt) <
          sumLag stages s₁.srcCnt s₁.ackCnt := by
        unfold sumLag
        refine sum_map_lt_of_pointwise (List.finRange stages) _ _ ?_ k (List.mem_finRange k) ?_
        · intro i _
          have := hle_a i
          have hle_src : shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0) s₁.ackCnt i ≤ s₁.srcCnt := by
            by_cases hi0 : i.val = 0
            · rw [shiftStage_zero _ _ _ hi0]; have := hack_res.2.2; omega
            · rw [shiftStage_pos _ _ _ (by omega)]
              exact Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp; omega)) h_af_src
          omega
        · have hle_src : shiftStage (resolveStage0Cnt s₁.ackWire (s₁.fwdCnt ⟨stages - 1, by omega⟩) qAck0) s₁.ackCnt k ≤ s₁.srcCnt := by
            by_cases hk0 : k.val = 0
            · rw [shiftStage_zero _ _ _ hk0]; have := hack_res.2.2; omega
            · rw [shiftStage_pos _ _ _ (by omega)]
              exact Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨k.val - 1, by omega⟩ (by dsimp; omega)) h_af_src
          have := hk_lt
          omega
      omega

end CDCForge
