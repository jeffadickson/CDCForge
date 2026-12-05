/-
  CDCForge.AsyncFifo — Dual-Clock Asynchronous FIFO Formal Proofs (Tier 3).

  Covers `rtl/cdcforge_async_fifo.sv` and `contracts/cdcforge_async_fifo.vfc`
  for ALL address widths `aw >= 1` (`depth = 2 ^ aw`), ALL data widths `dw`,
  and ALL synchronizer depths `stages >= 2`.

  Models every detail of the RTL:
  - `(aw + 1)`-bit Gray-coded write/read pointers across `wclk`/`rclk`
  - Cummings MSB-pair full condition (`cummingsFullMask aw`) and empty condition
  - `wfull` resetting to `1` (`true`) on `!wrst_n` (Review Fix S1.1)
  - Combinational FWFT read output `rdata = mem[raddr]` collision-free whenever `!rempty` (S1.3)
  - Transition-window metastable Gray sampling with destination settling (C1)
  - Coordinated asymmetric reset release safety + unilateral reset counterexample (S4)
  - Lossless FIFO queue refinement (`wLog = rLog ++ fifoContents`) and pipeline liveness

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.Gray
import CDCForge.SyncFF
import CDCForge.PulseSync

namespace CDCForge

/-! ### Arithmetic & BitVec Wraparound Helpers -/

private theorem mod_add_ne_of_lt {x d n : Nat} (hd : 0 < d) (hlt : d < n) :
    (x + d) % n ≠ x % n := by
  intro heq
  have hn : 0 < n := by omega
  have hx : x % n < n := Nat.mod_lt x hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at heq
  by_cases hc : x % n + d < n
  · rw [Nat.mod_eq_of_lt hc] at heq; omega
  · have hsub : x % n + d - n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at heq
    omega

theorem nat_mod_ne_of_lt_add {a b depth : Nat} (_hpos : 0 < depth)
    (hlt : a < b) (hdiff : b < a + depth) : a % depth ≠ b % depth := by
  have hb : b = a + (b - a) := by omega
  rw [hb]
  exact (mod_add_ne_of_lt (by omega) (by omega)).symm

private theorem bitvec_ofNat_eq_iff_lt {w a b : Nat} (h1 : a ≤ b) (h2 : b < a + 2 ^ w) :
    BitVec.ofNat w a = BitVec.ofNat w b ↔ a = b := by
  constructor
  · intro heq
    by_cases hlt : a < b
    · have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hto
      have hb : b = a + (b - a) := by omega
      rw [hb] at hto
      exact absurd hto.symm (mod_add_ne_of_lt (by omega) (by omega))
    · omega
  · intro heq; rw [heq]

private theorem bitvec_ofNat_add_pow2 {aw a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a + 2 ^ aw) :
    BitVec.ofNat (aw + 1) b = BitVec.ofNat (aw + 1) a + BitVec.ofNat (aw + 1) (2 ^ aw) ↔
      b = a + 2 ^ aw := by
  have hpow_pos : 0 < 2 ^ aw := Nat.pow_pos (by omega)
  have hpow2 : 2 ^ (aw + 1) = 2 * 2 ^ aw := by rw [Nat.pow_succ]; omega
  constructor
  · intro heq
    by_cases hlt : b < a + 2 ^ aw
    · have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
      have hmod_r : (a % 2 ^ (aw + 1) + (2 ^ aw) % 2 ^ (aw + 1)) % 2 ^ (aw + 1) =
          (a + 2 ^ aw) % 2 ^ (aw + 1) := by
        rw [← Nat.add_mod]
      rw [hmod_r] at hto
      have ha_eq : a + 2 ^ aw = b + (a + 2 ^ aw - b) := by omega
      rw [ha_eq] at hto
      have hpos_d : 0 < a + 2 ^ aw - b := by omega
      have hlt_d : a + 2 ^ aw - b < 2 ^ (aw + 1) := by omega
      exact absurd hto.symm (mod_add_ne_of_lt hpos_d hlt_d)
    · omega
  · intro heq
    rw [heq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]

private theorem shift_gray {w stages : Nat} (q0 : BitVec w) (sync : Fin stages → BitVec w)
    (cnt0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = binToGray (BitVec.ofNat w cnt0))
    (hs : ∀ i : Fin stages, sync i = binToGray (BitVec.ofNat w (cnt i))) :
    ∀ i : Fin stages, shiftStage q0 sync i = binToGray (BitVec.ofNat w (shiftStage cnt0 cnt i)) := by
  intro i
  by_cases hi : i.val = 0
  · rw [shiftStage_zero _ _ _ hi, shiftStage_zero _ _ _ hi, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

/-! ### Gray Stage-0 Resolution under Transition-Window Metastability -/

def resolveGrayStage0 (aw : Nat) (wire : CdcWire (aw + 1)) (srcCnt : Nat)
    (q0 : BitVec (aw + 1)) : Nat :=
  if wire.pendingOld.isSome && decide (q0 ≠ binToGray (BitVec.ofNat (aw + 1) srcCnt)) then
    srcCnt - 1
  else
    srcCnt

theorem resolveGrayStage0_eq {aw : Nat} (wire : CdcWire (aw + 1)) (srcCnt cnt0 : Nat)
    (q0 : BitVec (aw + 1))
    (hval : wire.val = binToGray (BitVec.ofNat (aw + 1) srcCnt))
    (hpend : ∀ old, wire.pendingOld = some old →
      0 < srcCnt ∧ old = binToGray (BitVec.ofNat (aw + 1) (srcCnt - 1)) ∧ cnt0 ≤ srcCnt - 1)
    (hle : cnt0 ≤ srcCnt)
    (hsamp : wire.sampleWindow q0) :
    q0 = binToGray (BitVec.ofNat (aw + 1) (resolveGrayStage0 aw wire srcCnt q0)) ∧
    cnt0 ≤ resolveGrayStage0 aw wire srcCnt q0 ∧
    resolveGrayStage0 aw wire srcCnt q0 ≤ srcCnt := by
  unfold resolveGrayStage0 CdcWire.sampleWindow at *
  cases hpo : wire.pendingOld with
  | none =>
    rw [hpo, Option.getD_none] at hsamp
    have hq := metastable_settled _ _ hsamp
    rw [hval] at hq
    simp [hq, hle]
  | some old =>
    rw [hpo, Option.getD_some] at hsamp
    rcases hpend old hpo with ⟨hpos, hold_eq, hle_prev⟩
    have hsucc : BitVec.ofNat (aw + 1) (srcCnt - 1) + 1#(aw + 1) = BitVec.ofNat (aw + 1) srcCnt := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1lt : 1 < 2 ^ (aw + 1) := Nat.one_lt_two_pow (by omega)
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_add_mod]
      have : srcCnt - 1 + 1 = srcCnt := by omega
      rw [this]
    have hham : HammingLe1 old wire.val := by
      rw [hold_eq, hval, ← hsucc]
      exact binToGray_succ_hamming_le1 _
    rcases metastable_hamming_le1 old wire.val q0 hham hsamp with hq_old | hq_val
    · rw [hq_old, hold_eq]
      by_cases heq : binToGray (BitVec.ofNat (aw + 1) (srcCnt - 1)) =
          binToGray (BitVec.ofNat (aw + 1) srcCnt)
      · simp [heq, hle]
      · simp [heq, hle_prev, Nat.sub_le]
    · rw [hq_val, hval]
      simp [hle]

/-! ### Async FIFO Transition System -/

structure AsyncFifoState (dw aw stages : Nat) where
  wRstN : Bool
  rRstN : Bool
  wBin : Nat
  rBin : Nat
  wFull : Bool
  rEmpty : Bool
  mem : Nat → BitVec dw
  w2rWire : CdcWire (aw + 1)
  r2wWire : CdcWire (aw + 1)
  w2rSync : Fin stages → BitVec (aw + 1)
  r2wSync : Fin stages → BitVec (aw + 1)
  -- Ghost verification counters & stream histories
  w2rCnt : Fin stages → Nat
  r2wCnt : Fin stages → Nat
  wLog : List (BitVec dw)
  rLog : List (BitVec dw)

def AsyncFifoState.depth {dw aw stages : Nat} (_s : AsyncFifoState dw aw stages) : Nat :=
  2 ^ aw

def AsyncFifoState.wAddr {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : Nat :=
  s.wBin % 2 ^ aw

def AsyncFifoState.rAddr {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : Nat :=
  s.rBin % 2 ^ aw

/-- Combinational FWFT read output (`assign rdata = mem[raddr];`). -/
def AsyncFifoState.rdata {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : BitVec dw :=
  s.mem s.rAddr

def AsyncFifoState.wGray {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : BitVec (aw + 1) :=
  binToGray (BitVec.ofNat (aw + 1) s.wBin)

def AsyncFifoState.rGray {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : BitVec (aw + 1) :=
  binToGray (BitVec.ofNat (aw + 1) s.rBin)

def AsyncFifoState.fifoContents {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) :
    List (BitVec dw) :=
  (List.range (s.wBin - s.rBin)).map (fun i => s.mem ((s.rBin + i) % 2 ^ aw))

def AsyncFifoState.init (dw aw stages : Nat) (initMem : Nat → BitVec dw)
    (wRst rRst : Bool) : AsyncFifoState dw aw stages :=
  { wRstN := wRst
  , rRstN := rRst
  , wBin := 0
  , rBin := 0
  , wFull := true
  , rEmpty := true
  , mem := initMem
  , w2rWire := CdcWire.init (binToGray (0#(aw + 1)))
  , r2wWire := CdcWire.init (binToGray (0#(aw + 1)))
  , w2rSync := fun _ => binToGray (0#(aw + 1))
  , r2wSync := fun _ => binToGray (0#(aw + 1))
  , w2rCnt := fun _ => 0
  , r2wCnt := fun _ => 0
  , wLog := []
  , rLog := [] }

def fifoWriteUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : AsyncFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
    (qr0 : BitVec (aw + 1)) : AsyncFifoState dw aw stages :=
  let doWrite := winc && !s.wFull
  let nextWBin := if doWrite then s.wBin + 1 else s.wBin
  let nextWAddr := s.wBin % 2 ^ aw
  let nextMem := if doWrite then (fun idx => if idx = nextWAddr then wdata else s.mem idx) else s.mem
  let nextWGray := binToGray (BitVec.ofNat (aw + 1) nextWBin)
  let nextWFull := decide (nextWGray = cummingsFullMask (s.r2wSync ⟨stages - 1, by omega⟩))
  let nextR2w0 := resolveGrayStage0 aw s.r2wWire s.rBin qr0
  let nextWLog := if doWrite then s.wLog ++ [wdata] else s.wLog
  { s with
    wBin := nextWBin
    wFull := nextWFull
    mem := nextMem
    w2rWire := s.w2rWire.launch nextWGray
    r2wWire := s.r2wWire.settle
    r2wSync := shiftStage qr0 s.r2wSync
    r2wCnt := shiftStage nextR2w0 s.r2wCnt
    wLog := nextWLog }

def fifoReadUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : AsyncFifoState dw aw stages) (rinc : Bool)
    (qw0 : BitVec (aw + 1)) : AsyncFifoState dw aw stages :=
  let doRead := rinc && !s.rEmpty
  let nextRBin := if doRead then s.rBin + 1 else s.rBin
  let nextRGray := binToGray (BitVec.ofNat (aw + 1) nextRBin)
  let nextREmpty := decide (nextRGray = s.w2rSync ⟨stages - 1, by omega⟩)
  let nextW2r0 := resolveGrayStage0 aw s.w2rWire s.wBin qw0
  let nextRLog := if doRead then s.rLog ++ [s.rdata] else s.rLog
  { s with
    rBin := nextRBin
    rEmpty := nextREmpty
    r2wWire := s.r2wWire.launch nextRGray
    w2rWire := s.w2rWire.settle
    w2rSync := shiftStage qw0 s.w2rSync
    w2rCnt := shiftStage nextW2r0 s.w2rCnt
    rLog := nextRLog }

def fifoBothUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : AsyncFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw) (rinc : Bool)
    (qw0 qr0 : BitVec (aw + 1)) : AsyncFifoState dw aw stages :=
  let doWrite := winc && !s.wFull
  let doRead := rinc && !s.rEmpty
  let nextWBin := if doWrite then s.wBin + 1 else s.wBin
  let nextRBin := if doRead then s.rBin + 1 else s.rBin
  let nextWAddr := s.wBin % 2 ^ aw
  let nextMem := if doWrite then (fun idx => if idx = nextWAddr then wdata else s.mem idx) else s.mem
  let nextWGray := binToGray (BitVec.ofNat (aw + 1) nextWBin)
  let nextRGray := binToGray (BitVec.ofNat (aw + 1) nextRBin)
  let nextWFull := decide (nextWGray = cummingsFullMask (s.r2wSync ⟨stages - 1, by omega⟩))
  let nextREmpty := decide (nextRGray = s.w2rSync ⟨stages - 1, by omega⟩)
  let nextW2r0 := resolveGrayStage0 aw s.w2rWire s.wBin qw0
  let nextR2w0 := resolveGrayStage0 aw s.r2wWire s.rBin qr0
  let nextWLog := if doWrite then s.wLog ++ [wdata] else s.wLog
  let nextRLog := if doRead then s.rLog ++ [s.rdata] else s.rLog
  { s with
    wBin := nextWBin
    rBin := nextRBin
    wFull := nextWFull
    rEmpty := nextREmpty
    mem := nextMem
    w2rWire := (s.w2rWire.settle).launch nextWGray
    r2wWire := (s.r2wWire.settle).launch nextRGray
    w2rSync := shiftStage qw0 s.w2rSync
    r2wSync := shiftStage qr0 s.r2wSync
    w2rCnt := shiftStage nextW2r0 s.w2rCnt
    r2wCnt := shiftStage nextR2w0 s.r2wCnt
    wLog := nextWLog
    rLog := nextRLog }

/-- Asynchronous FIFO transition relation under coordinated reset (`asyncResetSrc`/`asyncResetDst`
    with clean reset assertion or release, and registered Gray skew constraint). -/
inductive AsyncFifoStep {dw aw stages : Nat} (hst : stages ≥ 2) :
    AsyncFifoState dw aw stages → (ClockEvent × Bool × BitVec dw × Bool) →
    AsyncFifoState dw aw stages → Prop where
  | srcTick (s : AsyncFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
      (qr0 : BitVec (aw + 1))
      (h_rst : s.wRstN = true)
      (h_meta : s.r2wWire.sampleWindow qr0)
      (h_skew : (winc && !s.wFull) = true → s.w2rWire.pendingOld = none) :
      AsyncFifoStep hst s (.srcTick, winc, wdata, false) (fifoWriteUpdate hst s winc wdata qr0)
  | dstTick (s : AsyncFifoState dw aw stages) (rinc : Bool) (qw0 : BitVec (aw + 1))
      (h_rst : s.rRstN = true)
      (h_meta : s.w2rWire.sampleWindow qw0)
      (h_skew : (rinc && !s.rEmpty) = true → s.r2wWire.pendingOld = none) :
      AsyncFifoStep hst s (.dstTick, false, 0#dw, rinc) (fifoReadUpdate hst s rinc qw0)
  | bothTick (s : AsyncFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw) (rinc : Bool)
      (qw0 qr0 : BitVec (aw + 1))
      (h_wrst : s.wRstN = true) (h_rrst : s.rRstN = true)
      (h_wmeta : s.w2rWire.sampleWindow qw0)
      (h_rmeta : s.r2wWire.sampleWindow qr0) :
      AsyncFifoStep hst s (.bothTick, winc, wdata, rinc)
        (fifoBothUpdate hst s winc wdata rinc qw0 qr0)
  | coordinatedReset (s : AsyncFifoState dw aw stages) (wRst' rRst' : Bool)
      (h_coord : wRst' = false ∨ rRst' = false →
        wRst' = false ∧ rRst' = false) :
      AsyncFifoStep hst s (.asyncResetSrc, false, 0#dw, false)
        { s with
          wRstN := wRst'
          rRstN := rRst'
          wBin := if wRst' then s.wBin else 0
          rBin := if rRst' then s.rBin else 0
          wFull := if wRst' then s.wFull else true
          rEmpty := if rRst' then s.rEmpty else true
          w2rWire := if wRst' then s.w2rWire else CdcWire.init (binToGray (0#(aw + 1)))
          r2wWire := if rRst' then s.r2wWire else CdcWire.init (binToGray (0#(aw + 1)))
          w2rSync := if rRst' then s.w2rSync else (fun _ => binToGray (0#(aw + 1)))
          r2wSync := if wRst' then s.r2wSync else (fun _ => binToGray (0#(aw + 1)))
          w2rCnt := if rRst' then s.w2rCnt else (fun _ => 0)
          r2wCnt := if wRst' then s.r2wCnt else (fun _ => 0)
          wLog := if wRst' then s.wLog else []
          rLog := if rRst' then s.rLog else [] }
  | asyncReleaseSrc (s : AsyncFifoState dw aw stages)
      (h_quiet : s.wBin = 0 ∧ s.rBin = 0) :
      AsyncFifoStep hst s (.asyncResetSrc, true, 0#dw, false) { s with wRstN := true }
  | asyncReleaseDst (s : AsyncFifoState dw aw stages)
      (h_quiet : s.wBin = 0 ∧ s.rBin = 0) :
      AsyncFifoStep hst s (.asyncResetDst, false, 0#dw, true) { s with rRstN := true }

/-! ### Inductive Invariant & Core FIFO Theorems -/

structure AsyncFifoInv {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s : AsyncFifoState dw aw stages) : Prop where
  w2r_enc : ∀ i : Fin stages, s.w2rSync i = binToGray (BitVec.ofNat (aw + 1) (s.w2rCnt i))
  r2w_enc : ∀ i : Fin stages, s.r2wSync i = binToGray (BitVec.ofNat (aw + 1) (s.r2wCnt i))
  wv : s.w2rWire.val = binToGray (BitVec.ofNat (aw + 1) s.wBin)
  wp : ∀ old, s.w2rWire.pendingOld = some old →
    0 < s.wBin ∧ old = binToGray (BitVec.ofNat (aw + 1) (s.wBin - 1)) ∧
    s.w2rCnt ⟨0, by omega⟩ ≤ s.wBin - 1
  rv : s.r2wWire.val = binToGray (BitVec.ofNat (aw + 1) s.rBin)
  rp : ∀ old, s.r2wWire.pendingOld = some old →
    0 < s.rBin ∧ old = binToGray (BitVec.ofNat (aw + 1) (s.rBin - 1)) ∧
    s.r2wCnt ⟨0, by omega⟩ ≤ s.rBin - 1
  w2r_mono : ∀ i j : Fin stages, i.val ≤ j.val → s.w2rCnt j ≤ s.w2rCnt i
  r2w_mono : ∀ i j : Fin stages, i.val ≤ j.val → s.r2wCnt j ≤ s.r2wCnt i
  w2r_le_w : s.w2rCnt ⟨0, by omega⟩ ≤ s.wBin
  r2w_le_r : s.r2wCnt ⟨0, by omega⟩ ≤ s.rBin
  r_le_w2r : s.rBin ≤ s.w2rCnt ⟨stages - 1, by omega⟩
  w_le_r2w_depth : s.wBin ≤ s.r2wCnt ⟨stages - 1, by omega⟩ + 2 ^ aw
  wfull_safe : s.wFull = false → s.wBin < s.r2wCnt ⟨stages - 1, by omega⟩ + 2 ^ aw
  rempty_safe : s.rEmpty = false → s.rBin < s.w2rCnt ⟨stages - 1, by omega⟩
  stream_eq : s.wLog = s.rLog ++ s.fifoContents
  rlog_len : s.rLog.length = s.rBin
  wrst : s.wRstN = false → s.wBin = 0 ∧ s.r2wCnt ⟨stages - 1, by omega⟩ = 0 ∧ s.wFull = true
  rrst : s.rRstN = false → s.w2rCnt ⟨stages - 1, by omega⟩ = 0 ∧ s.rBin = 0 ∧ s.rEmpty = true

theorem async_fifo_inv_init (dw aw stages : Nat) (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (initMem : Nat → BitVec dw) (wRst rRst : Bool) :
    AsyncFifoInv haw hst (AsyncFifoState.init dw aw stages initMem wRst rRst) :=
  { w2r_enc := fun _ => rfl
  , r2w_enc := fun _ => rfl
  , wv := rfl
  , wp := fun _ h => by simp [AsyncFifoState.init, CdcWire.init] at h
  , rv := rfl
  , rp := fun _ h => by simp [AsyncFifoState.init, CdcWire.init] at h
  , w2r_mono := fun _ _ _ => Nat.le_refl _
  , r2w_mono := fun _ _ _ => Nat.le_refl _
  , w2r_le_w := Nat.le_refl _
  , r2w_le_r := Nat.le_refl _
  , r_le_w2r := Nat.le_refl _
  , w_le_r2w_depth := Nat.zero_le _
  , wfull_safe := fun h => by simp [AsyncFifoState.init] at h
  , rempty_safe := fun h => by simp [AsyncFifoState.init] at h
  , stream_eq := by simp [AsyncFifoState.init, AsyncFifoState.fifoContents]
  , rlog_len := rfl
  , wrst := fun _ => ⟨rfl, rfl, rfl⟩
  , rrst := fun _ => ⟨rfl, rfl, rfl⟩ }

private theorem fifoContents_append_write {dw aw stages : Nat}
    (s : AsyncFifoState dw aw stages) (wdata : BitVec dw)
    (hle : s.rBin ≤ s.wBin) (hlt_depth : s.wBin < s.rBin + 2 ^ aw) :
    (List.range (s.wBin + 1 - s.rBin)).map
        (fun i => (fun idx => if idx = s.wBin % 2 ^ aw then wdata else s.mem idx)
          ((s.rBin + i) % 2 ^ aw)) =
      s.fifoContents ++ [wdata] := by
  have hdepth_pos : 0 < 2 ^ aw := Nat.pow_pos (by omega)
  have hsub : s.wBin + 1 - s.rBin = (s.wBin - s.rBin) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hne : (s.rBin + i) % 2 ^ aw ≠ s.wBin % 2 ^ aw :=
      nat_mod_ne_of_lt_add hdepth_pos (by omega) (by omega)
    simp [hne]
  · have hidx : s.rBin + (s.wBin - s.rBin) = s.wBin := by omega
    simp [hidx]

private theorem fifoContents_pop_read {dw aw stages : Nat}
    (s : AsyncFifoState dw aw stages) (hlt : s.rBin < s.wBin) :
    s.fifoContents = s.rdata ::
      (List.range (s.wBin - (s.rBin + 1))).map (fun i => s.mem ((s.rBin + 1 + i) % 2 ^ aw)) := by
  unfold AsyncFifoState.fifoContents AsyncFifoState.rdata AsyncFifoState.rAddr
  have hsub : s.wBin - s.rBin = (s.wBin - (s.rBin + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  have h1 : s.rBin + (i + 1) = s.rBin + 1 + i := by omega
  simp [Function.comp, h1]

theorem async_fifo_inv_preserved {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : AsyncFifoState dw aw stages) (ev : ClockEvent × Bool × BitVec dw × Bool)
    (hinv : AsyncFifoInv haw hst s₁) (hstep : AsyncFifoStep hst s₁ ev s₂) :
    AsyncFifoInv haw hst s₂ := by
  have hdepth_pos : 0 < 2 ^ aw := Nat.pow_pos (by omega)
  have hw2r_mono_all : s₁.w2rCnt ⟨stages - 1, by omega⟩ ≤ s₁.w2rCnt ⟨0, by omega⟩ :=
    hinv.w2r_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hr2w_mono_all : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.r2wCnt ⟨0, by omega⟩ :=
    hinv.r2w_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hr_le_w : s₁.rBin ≤ s₁.wBin :=
    Nat.le_trans hinv.r_le_w2r (Nat.le_trans hw2r_mono_all hinv.w2r_le_w)
  cases hstep with
  | srcTick winc wdata qr0 h_rst h_meta h_skew =>
    have hr_res := resolveGrayStage0_eq s₁.r2wWire s₁.rBin (s₁.r2wCnt ⟨0, by omega⟩) qr0
      hinv.rv hinv.rp hinv.r2w_le_r h_meta
    have hr2w_mono' := shiftStage_mono hst _ s₁.r2wCnt hinv.r2w_mono hr_res.2.1
    have hr2w_enc' := shift_gray qr0 s₁.r2wSync _ s₁.r2wCnt hr_res.1 hinv.r2w_enc
    have hr2w_last' : shiftStage (resolveGrayStage0 aw s₁.r2wWire s₁.rBin qr0)
        s₁.r2wCnt ⟨stages - 1, by omega⟩ = s₁.r2wCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have hr2w_last_ge : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.r2wCnt ⟨stages - 2, by omega⟩ :=
      hinv.r2w_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    by_cases hdw : (winc && !s₁.wFull) = true
    · have hnf : s₁.wFull = false := by cases hf : s₁.wFull <;> simp [hf] at hdw ⊢
      have hw_lt : s₁.wBin < s₁.r2wCnt ⟨stages - 1, by omega⟩ + 2 ^ aw := hinv.wfull_safe hnf
      have hw_lt_r : s₁.wBin < s₁.rBin + 2 ^ aw := by
        have := hinv.r2w_le_r; omega
      have hnone := h_skew hdw
      have hr2w_le_next : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.wBin + 1 := by
        have := hinv.r2w_le_r; omega
      have hwfull_imp : decide (binToGray (BitVec.ofNat (aw + 1) (s₁.wBin + 1)) =
          cummingsFullMask (s₁.r2wSync ⟨stages - 1, by omega⟩)) = false →
          s₁.wBin + 1 < s₁.r2wCnt ⟨stages - 2, by omega⟩ + 2 ^ aw := by
        intro hff
        rw [decide_eq_false_iff_not, hinv.r2w_enc ⟨stages - 1, by omega⟩,
          cummings_full_iff haw, bitvec_ofNat_add_pow2 (by have := hinv.r2w_le_r; omega) (by omega)] at hff
        omega
      exact
        { w2r_enc := hinv.w2r_enc
        , r2w_enc := hr2w_enc'
        , wv := (by dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte, CdcWire.launch_val])
        , wp := (by
            dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte]
            intro old hold
            rcases CdcWire.launch_pendingOld_none s₁.w2rWire _ hnone old hold with ⟨heq, _⟩
            rw [heq, hinv.wv]
            exact ⟨by omega, by simp, hinv.w2r_le_w⟩)
        , rv := hinv.rv
        , rp := (fun _ h => by dsimp [fifoWriteUpdate] at h; simp at h)
        , w2r_mono := hinv.w2r_mono
        , r2w_mono := hr2w_mono'
        , w2r_le_w := (by dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte]; exact Nat.le_trans hinv.w2r_le_w (Nat.le_succ _))
        , r2w_le_r := (by dsimp [fifoWriteUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hr_res.2.2)
        , r_le_w2r := hinv.r_le_w2r
        , w_le_r2w_depth := (by dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte, hr2w_last']; omega)
        , wfull_safe := (by dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte, hr2w_last']; exact hwfull_imp)
        , rempty_safe := hinv.rempty_safe
        , stream_eq := (by
            dsimp [fifoWriteUpdate]; simp only [hdw, ↓reduceIte]
            unfold AsyncFifoState.fifoContents
            rw [fifoContents_append_write s₁ wdata hr_le_w hw_lt_r, ← List.append_assoc, ← hinv.stream_eq])
        , rlog_len := hinv.rlog_len
        , wrst := (fun h0 => by dsimp [fifoWriteUpdate] at h0; rw [h_rst] at h0; cases h0)
        , rrst := (by
            dsimp [fifoWriteUpdate]
            intro hr0
            rcases hinv.rrst hr0 with ⟨hw, hr, he⟩
            exact ⟨hw, hr, he⟩) }
    · have hdw_f : (winc && !s₁.wFull) = false := by
        cases hc : (winc && !s₁.wFull)
        · rfl
        · exact absurd hc hdw
      have hwfull_imp : decide (binToGray (BitVec.ofNat (aw + 1) s₁.wBin) =
          cummingsFullMask (s₁.r2wSync ⟨stages - 1, by omega⟩)) = false →
          s₁.wBin < s₁.r2wCnt ⟨stages - 2, by omega⟩ + 2 ^ aw := by
        intro hff
        rw [decide_eq_false_iff_not, hinv.r2w_enc ⟨stages - 1, by omega⟩,
          cummings_full_iff haw,
          bitvec_ofNat_add_pow2 (Nat.le_trans hr2w_mono_all (Nat.le_trans hinv.r2w_le_r hr_le_w)) hinv.w_le_r2w_depth] at hff
        have := hinv.w_le_r2w_depth; omega
      exact
        { w2r_enc := hinv.w2r_enc
        , r2w_enc := hr2w_enc'
        , wv := (by dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte, CdcWire.launch_val])
        , wp := (by
            dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold CdcWire.launch at hold
            rw [hinv.wv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.wp old hold)
        , rv := hinv.rv
        , rp := (fun _ h => by dsimp [fifoWriteUpdate] at h; simp at h)
        , w2r_mono := hinv.w2r_mono
        , r2w_mono := hr2w_mono'
        , w2r_le_w := (by dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.w2r_le_w)
        , r2w_le_r := (by dsimp [fifoWriteUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hr_res.2.2)
        , r_le_w2r := hinv.r_le_w2r
        , w_le_r2w_depth := (by dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte, hr2w_last']; have := hinv.w_le_r2w_depth; omega)
        , wfull_safe := (by dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte, hr2w_last']; exact hwfull_imp)
        , rempty_safe := hinv.rempty_safe
        , stream_eq := (by dsimp [fifoWriteUpdate]; simp only [hdw_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
        , rlog_len := hinv.rlog_len
        , wrst := (fun h0 => by dsimp [fifoWriteUpdate] at h0; rw [h_rst] at h0; cases h0)
        , rrst := hinv.rrst }
  | dstTick rinc qw0 h_rst h_meta h_skew =>
    have hw_res := resolveGrayStage0_eq s₁.w2rWire s₁.wBin (s₁.w2rCnt ⟨0, by omega⟩) qw0
      hinv.wv hinv.wp hinv.w2r_le_w h_meta
    have hw2r_mono' := shiftStage_mono hst _ s₁.w2rCnt hinv.w2r_mono hw_res.2.1
    have hw2r_enc' := shift_gray qw0 s₁.w2rSync _ s₁.w2rCnt hw_res.1 hinv.w2r_enc
    have hw2r_last' : shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0)
        s₁.w2rCnt ⟨stages - 1, by omega⟩ = s₁.w2rCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have hw2r_last_ge : s₁.w2rCnt ⟨stages - 1, by omega⟩ ≤ s₁.w2rCnt ⟨stages - 2, by omega⟩ :=
      hinv.w2r_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have hpow2 : 2 ^ aw < 2 ^ (aw + 1) := by rw [Nat.pow_succ]; omega
    have hw2r_last_bound : s₁.w2rCnt ⟨stages - 1, by omega⟩ ≤ s₁.rBin + 2 ^ aw := by
      have := Nat.le_trans hw2r_mono_all hinv.w2r_le_w
      have := Nat.le_trans hr2w_mono_all hinv.r2w_le_r
      have := hinv.w_le_r2w_depth
      omega
    by_cases hdr : (rinc && !s₁.rEmpty) = true
    · have hne : s₁.rEmpty = false := by cases he : s₁.rEmpty <;> simp [he] at hdr ⊢
      have hr_lt : s₁.rBin < s₁.w2rCnt ⟨stages - 1, by omega⟩ := hinv.rempty_safe hne
      have hr_lt_w : s₁.rBin < s₁.wBin := Nat.lt_of_lt_of_le hr_lt (Nat.le_trans hw2r_mono_all hinv.w2r_le_w)
      have hnone := h_skew hdr
      have hrempty_imp : decide (binToGray (BitVec.ofNat (aw + 1) (s₁.rBin + 1)) =
          s₁.w2rSync ⟨stages - 1, by omega⟩) = false →
          s₁.rBin + 1 < s₁.w2rCnt ⟨stages - 2, by omega⟩ := by
        intro hff
        rw [decide_eq_false_iff_not, hinv.w2r_enc ⟨stages - 1, by omega⟩] at hff
        have hneq : s₁.rBin + 1 ≠ s₁.w2rCnt ⟨stages - 1, by omega⟩ :=
          fun h => hff (by rw [h])
        omega
      exact
        { w2r_enc := hw2r_enc'
        , r2w_enc := hinv.r2w_enc
        , wv := hinv.wv
        , wp := (fun _ h => by dsimp [fifoReadUpdate] at h; simp at h)
        , rv := (by dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte, CdcWire.launch_val])
        , rp := (by
            dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte]
            intro old hold
            rcases CdcWire.launch_pendingOld_none s₁.r2wWire _ hnone old hold with ⟨heq, _⟩
            rw [heq, hinv.rv]
            exact ⟨by omega, by simp, hinv.r2w_le_r⟩)
        , w2r_mono := hw2r_mono'
        , r2w_mono := hinv.r2w_mono
        , w2r_le_w := (by dsimp [fifoReadUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hw_res.2.2)
        , r2w_le_r := (by dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte]; exact Nat.le_trans hinv.r2w_le_r (Nat.le_succ _))
        , r_le_w2r := (by dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte, hw2r_last']; omega)
        , w_le_r2w_depth := hinv.w_le_r2w_depth
        , wfull_safe := hinv.wfull_safe
        , rempty_safe := (by dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte, hw2r_last']; exact hrempty_imp)
        , stream_eq := (by
            dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte]
            have hfc := fifoContents_pop_read s₁ hr_lt_w
            unfold AsyncFifoState.fifoContents
            rw [hinv.stream_eq, hfc, List.append_cons])
        , rlog_len := (by dsimp [fifoReadUpdate]; simp only [hdr, ↓reduceIte, List.length_append, List.length_singleton, hinv.rlog_len])
        , wrst := hinv.wrst
        , rrst := (fun h0 => by dsimp [fifoReadUpdate] at h0; rw [h_rst] at h0; cases h0) }
    · have hdr_f : (rinc && !s₁.rEmpty) = false := by
        cases hc : (rinc && !s₁.rEmpty)
        · rfl
        · exact absurd hc hdr
      have hrempty_imp : decide (binToGray (BitVec.ofNat (aw + 1) s₁.rBin) =
          s₁.w2rSync ⟨stages - 1, by omega⟩) = false →
          s₁.rBin < s₁.w2rCnt ⟨stages - 2, by omega⟩ := by
        intro hff
        rw [decide_eq_false_iff_not, hinv.w2r_enc ⟨stages - 1, by omega⟩] at hff
        have hneq : s₁.rBin ≠ s₁.w2rCnt ⟨stages - 1, by omega⟩ :=
          fun h => hff (by rw [h])
        have := hinv.r_le_w2r; omega
      exact
        { w2r_enc := hw2r_enc'
        , r2w_enc := hinv.r2w_enc
        , wv := hinv.wv
        , wp := (fun _ h => by dsimp [fifoReadUpdate] at h; simp at h)
        , rv := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte, CdcWire.launch_val])
        , rp := (by
            dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold CdcWire.launch at hold
            rw [hinv.rv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.rp old hold)
        , w2r_mono := hw2r_mono'
        , r2w_mono := hinv.r2w_mono
        , w2r_le_w := (by dsimp [fifoReadUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hw_res.2.2)
        , r2w_le_r := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.r2w_le_r)
        , r_le_w2r := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte, hw2r_last']; have := hinv.r_le_w2r; omega)
        , w_le_r2w_depth := hinv.w_le_r2w_depth
        , wfull_safe := hinv.wfull_safe
        , rempty_safe := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte, hw2r_last']; exact hrempty_imp)
        , stream_eq := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
        , rlog_len := (by dsimp [fifoReadUpdate]; simp only [hdr_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.rlog_len)
        , wrst := hinv.wrst
        , rrst := (fun h0 => by dsimp [fifoReadUpdate] at h0; rw [h_rst] at h0; cases h0) }
  | bothTick winc wdata rinc qw0 qr0 h_wrst h_rrst h_wmeta h_rmeta =>
    have hw_res := resolveGrayStage0_eq s₁.w2rWire s₁.wBin (s₁.w2rCnt ⟨0, by omega⟩) qw0
      hinv.wv hinv.wp hinv.w2r_le_w h_wmeta
    have hr_res := resolveGrayStage0_eq s₁.r2wWire s₁.rBin (s₁.r2wCnt ⟨0, by omega⟩) qr0
      hinv.rv hinv.rp hinv.r2w_le_r h_rmeta
    have hw2r_mono' := shiftStage_mono hst _ s₁.w2rCnt hinv.w2r_mono hw_res.2.1
    have hr2w_mono' := shiftStage_mono hst _ s₁.r2wCnt hinv.r2w_mono hr_res.2.1
    have hw2r_enc' := shift_gray qw0 s₁.w2rSync _ s₁.w2rCnt hw_res.1 hinv.w2r_enc
    have hr2w_enc' := shift_gray qr0 s₁.r2wSync _ s₁.r2wCnt hr_res.1 hinv.r2w_enc
    have hw2r_last' : shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0)
        s₁.w2rCnt ⟨stages - 1, by omega⟩ = s₁.w2rCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have hr2w_last' : shiftStage (resolveGrayStage0 aw s₁.r2wWire s₁.rBin qr0)
        s₁.r2wCnt ⟨stages - 1, by omega⟩ = s₁.r2wCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have hw2r_last_ge : s₁.w2rCnt ⟨stages - 1, by omega⟩ ≤ s₁.w2rCnt ⟨stages - 2, by omega⟩ :=
      hinv.w2r_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have hr2w_last_ge : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.r2wCnt ⟨stages - 2, by omega⟩ :=
      hinv.r2w_mono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have hpow2 : 2 ^ aw < 2 ^ (aw + 1) := by rw [Nat.pow_succ]; omega
    have hw2r_last_bound : s₁.w2rCnt ⟨stages - 1, by omega⟩ ≤ s₁.rBin + 2 ^ aw := by
      have := Nat.le_trans hw2r_mono_all hinv.w2r_le_w
      have := Nat.le_trans hr2w_mono_all hinv.r2w_le_r
      have := hinv.w_le_r2w_depth
      omega
    -- Precompute write & read branches uniformly
    have hwrite_bounds :
        let nextWBin := if winc && !s₁.wFull then s₁.wBin + 1 else s₁.wBin
        s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ nextWBin ∧
        nextWBin ≤ s₁.r2wCnt ⟨stages - 2, by omega⟩ + 2 ^ aw ∧
        (decide (binToGray (BitVec.ofNat (aw + 1) nextWBin) =
            cummingsFullMask (s₁.r2wSync ⟨stages - 1, by omega⟩)) = false →
          nextWBin < s₁.r2wCnt ⟨stages - 2, by omega⟩ + 2 ^ aw) := by
      by_cases hdw : (winc && !s₁.wFull) = true
      · have hnf : s₁.wFull = false := by cases hf : s₁.wFull <;> simp [hf] at hdw ⊢
        have hw_lt := hinv.wfull_safe hnf
        simp only [hdw, ↓reduceIte]
        have hlo : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.wBin + 1 := by
          have := hinv.r2w_le_r; omega
        refine ⟨hlo, by omega, ?_⟩
        intro hff
        rw [decide_eq_false_iff_not, hinv.r2w_enc ⟨stages - 1, by omega⟩,
          cummings_full_iff haw, bitvec_ofNat_add_pow2 hlo (by omega)] at hff
        omega
      · have hdw_f : (winc && !s₁.wFull) = false := by
          cases hc : (winc && !s₁.wFull)
          · rfl
          · exact absurd hc hdw
        simp only [hdw_f, Bool.false_eq_true, ↓reduceIte]
        have hlo : s₁.r2wCnt ⟨stages - 1, by omega⟩ ≤ s₁.wBin :=
          Nat.le_trans hr2w_mono_all (Nat.le_trans hinv.r2w_le_r hr_le_w)
        refine ⟨hlo, by have := hinv.w_le_r2w_depth; omega, ?_⟩
        intro hff
        rw [decide_eq_false_iff_not, hinv.r2w_enc ⟨stages - 1, by omega⟩,
          cummings_full_iff haw, bitvec_ofNat_add_pow2 hlo hinv.w_le_r2w_depth] at hff
        have := hinv.w_le_r2w_depth; omega
    have hread_bounds :
        let nextRBin := if rinc && !s₁.rEmpty then s₁.rBin + 1 else s₁.rBin
        nextRBin ≤ s₁.w2rCnt ⟨stages - 2, by omega⟩ ∧
        (decide (binToGray (BitVec.ofNat (aw + 1) nextRBin) =
            s₁.w2rSync ⟨stages - 1, by omega⟩) = false →
          nextRBin < s₁.w2rCnt ⟨stages - 2, by omega⟩) := by
      by_cases hdr : (rinc && !s₁.rEmpty) = true
      · have hne : s₁.rEmpty = false := by cases he : s₁.rEmpty <;> simp [he] at hdr ⊢
        have hr_lt := hinv.rempty_safe hne
        simp only [hdr, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        intro hff
        rw [decide_eq_false_iff_not, hinv.w2r_enc ⟨stages - 1, by omega⟩] at hff
        have hneq : s₁.rBin + 1 ≠ s₁.w2rCnt ⟨stages - 1, by omega⟩ := fun h => hff (by rw [h])
        omega
      · have hdr_f : (rinc && !s₁.rEmpty) = false := by
          cases hc : (rinc && !s₁.rEmpty)
          · rfl
          · exact absurd hc hdr
        simp only [hdr_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by have := hinv.r_le_w2r; omega, ?_⟩
        intro hff
        rw [decide_eq_false_iff_not, hinv.w2r_enc ⟨stages - 1, by omega⟩] at hff
        have hneq : s₁.rBin ≠ s₁.w2rCnt ⟨stages - 1, by omega⟩ := fun h => hff (by rw [h])
        have := hinv.r_le_w2r; omega
    have hstream_both :
        let s2 := fifoBothUpdate hst s₁ winc wdata rinc qw0 qr0
        s2.wLog = s2.rLog ++ s2.fifoContents := by
      dsimp [fifoBothUpdate, AsyncFifoState.fifoContents, AsyncFifoState.rdata, AsyncFifoState.rAddr]
      by_cases hdw : (winc && !s₁.wFull) = true <;> by_cases hdr : (rinc && !s₁.rEmpty) = true
      · have hnf : s₁.wFull = false := by cases hf : s₁.wFull <;> simp [hf] at hdw ⊢
        have hne : s₁.rEmpty = false := by cases he : s₁.rEmpty <;> simp [he] at hdr ⊢
        have hw_lt_r : s₁.wBin < s₁.rBin + 2 ^ aw := by
          have := hinv.wfull_safe hnf; have := hinv.r2w_le_r; omega
        have hr_lt_w : s₁.rBin < s₁.wBin :=
          Nat.lt_of_lt_of_le (hinv.rempty_safe hne) (Nat.le_trans hw2r_mono_all hinv.w2r_le_w)
        simp only [hdw, hdr, ↓reduceIte]
        have hfc := fifoContents_pop_read s₁ hr_lt_w
        have hne_rw : s₁.rBin % 2 ^ aw ≠ s₁.wBin % 2 ^ aw :=
          nat_mod_ne_of_lt_add hdepth_pos hr_lt_w hw_lt_r
        have h_append_w : (List.range (s₁.wBin + 1 - (s₁.rBin + 1))).map
            (fun i => (fun idx => if idx = s₁.wBin % 2 ^ aw then wdata else s₁.mem idx)
              ((s₁.rBin + 1 + i) % 2 ^ aw)) =
            ((List.range (s₁.wBin - (s₁.rBin + 1))).map
              (fun i => s₁.mem ((s₁.rBin + 1 + i) % 2 ^ aw))) ++ [wdata] := by
          have hsub : s₁.wBin + 1 - (s₁.rBin + 1) = (s₁.wBin - (s₁.rBin + 1)) + 1 := by omega
          rw [hsub, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          · apply List.map_congr_left
            intro i hi; rw [List.mem_range] at hi
            have hne_i : (s₁.rBin + 1 + i) % 2 ^ aw ≠ s₁.wBin % 2 ^ aw :=
              nat_mod_ne_of_lt_add hdepth_pos (by omega) (by omega)
            simp [hne_i]
          · have : s₁.rBin + 1 + (s₁.wBin - (s₁.rBin + 1)) = s₁.wBin := by omega
            simp [this]
        rw [h_append_w, ← List.append_assoc, hinv.stream_eq, hfc]
        simp [AsyncFifoState.rdata, AsyncFifoState.rAddr]
      · have hnf : s₁.wFull = false := by cases hf : s₁.wFull <;> simp [hf] at hdw ⊢
        have hdr_f : (rinc && !s₁.rEmpty) = false := by
          cases hc : (rinc && !s₁.rEmpty)
          · rfl
          · exact absurd hc hdr
        have hw_lt_r : s₁.wBin < s₁.rBin + 2 ^ aw := by
          have := hinv.wfull_safe hnf; have := hinv.r2w_le_r; omega
        simp only [hdw, hdr_f, Bool.false_eq_true, ↓reduceIte]
        rw [fifoContents_append_write s₁ wdata hr_le_w hw_lt_r, ← List.append_assoc, ← hinv.stream_eq]
      · have hdw_f : (winc && !s₁.wFull) = false := by
          cases hc : (winc && !s₁.wFull)
          · rfl
          · exact absurd hc hdw
        have hne : s₁.rEmpty = false := by cases he : s₁.rEmpty <;> simp [he] at hdr ⊢
        have hr_lt_w : s₁.rBin < s₁.wBin :=
          Nat.lt_of_lt_of_le (hinv.rempty_safe hne) (Nat.le_trans hw2r_mono_all hinv.w2r_le_w)
        simp only [hdw_f, hdr, Bool.false_eq_true, ↓reduceIte]
        have hfc := fifoContents_pop_read s₁ hr_lt_w
        rw [hinv.stream_eq, hfc]; simp [AsyncFifoState.rdata, AsyncFifoState.rAddr]
      · have hdw_f : (winc && !s₁.wFull) = false := by
          cases hc : (winc && !s₁.wFull)
          · rfl
          · exact absurd hc hdw
        have hdr_f : (rinc && !s₁.rEmpty) = false := by
          cases hc : (rinc && !s₁.rEmpty)
          · rfl
          · exact absurd hc hdr
        simp only [hdw_f, hdr_f, Bool.false_eq_true, ↓reduceIte]
        exact hinv.stream_eq
    exact
      { w2r_enc := hw2r_enc'
      , r2w_enc := hr2w_enc'
      , wv := (by dsimp [fifoBothUpdate]; simp [CdcWire.launch_val])
      , wp := (by
          dsimp [fifoBothUpdate]
          intro old hold
          unfold CdcWire.launch at hold
          rw [CdcWire.settle_pendingOld, CdcWire.settle_val, hinv.wv] at hold
          by_cases hdw : (winc && !s₁.wFull) = true
          · simp only [hdw, ↓reduceIte] at hold
            have hne_val : (binToGray (BitVec.ofNat (aw + 1) (s₁.wBin + 1)) ==
                binToGray (BitVec.ofNat (aw + 1) s₁.wBin)) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              have hbv := binToGray_injective heq
              have h1lt : 1 < 2 ^ (aw + 1) := Nat.one_lt_two_pow (by omega)
              have heq_w : s₁.wBin = s₁.wBin + 1 :=
                (bitvec_ofNat_eq_iff_lt (w := aw + 1) (by omega) (by omega)).mp hbv.symm
              omega
            simp only [hne_val, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hold
            subst hold
            simp only [hdw, ↓reduceIte]
            exact ⟨by omega, by simp, by rw [shiftStage_zero _ _ _ (by dsimp)]; have := hw_res.2.2; omega⟩
          · have hdw_f : (winc && !s₁.wFull) = false := by
              cases hc : (winc && !s₁.wFull)
              · rfl
              · exact absurd hc hdw
            simp only [hdw_f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hold
            cases hold)
      , rv := (by dsimp [fifoBothUpdate]; simp [CdcWire.launch_val])
      , rp := (by
          dsimp [fifoBothUpdate]
          intro old hold
          unfold CdcWire.launch at hold
          rw [CdcWire.settle_pendingOld, CdcWire.settle_val, hinv.rv] at hold
          by_cases hdr : (rinc && !s₁.rEmpty) = true
          · simp only [hdr, ↓reduceIte] at hold
            have hne_val : (binToGray (BitVec.ofNat (aw + 1) (s₁.rBin + 1)) ==
                binToGray (BitVec.ofNat (aw + 1) s₁.rBin)) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              have hbv := binToGray_injective heq
              have h1lt : 1 < 2 ^ (aw + 1) := Nat.one_lt_two_pow (by omega)
              have heq_r : s₁.rBin = s₁.rBin + 1 :=
                (bitvec_ofNat_eq_iff_lt (w := aw + 1) (by omega) (by omega)).mp hbv.symm
              omega
            simp only [hne_val, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hold
            subst hold
            simp only [hdr, ↓reduceIte]
            exact ⟨by omega, by simp, by rw [shiftStage_zero _ _ _ (by dsimp)]; have := hr_res.2.2; omega⟩
          · have hdr_f : (rinc && !s₁.rEmpty) = false := by
              cases hc : (rinc && !s₁.rEmpty)
              · rfl
              · exact absurd hc hdr
            simp only [hdr_f, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hold
            cases hold)
      , w2r_mono := hw2r_mono'
      , r2w_mono := hr2w_mono'
      , w2r_le_w := (by
          dsimp [fifoBothUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]
          by_cases hdw : (winc && !s₁.wFull) = true <;> simp [hdw] <;> have := hw_res.2.2 <;> omega)
      , r2w_le_r := (by
          dsimp [fifoBothUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]
          by_cases hdr : (rinc && !s₁.rEmpty) = true <;> simp [hdr] <;> have := hr_res.2.2 <;> omega)
      , r_le_w2r := (by dsimp [fifoBothUpdate]; rw [hw2r_last']; exact hread_bounds.1)
      , w_le_r2w_depth := (by dsimp [fifoBothUpdate]; rw [hr2w_last']; exact hwrite_bounds.2.1)
      , wfull_safe := (by dsimp [fifoBothUpdate]; rw [hr2w_last']; exact hwrite_bounds.2.2)
      , rempty_safe := (by dsimp [fifoBothUpdate]; rw [hw2r_last']; exact hread_bounds.2)
      , stream_eq := hstream_both
      , rlog_len := (by
          dsimp [fifoBothUpdate]
          by_cases hdr : (rinc && !s₁.rEmpty) = true <;>
            simp [hdr, List.length_append, hinv.rlog_len])
      , wrst := (fun h0 => by dsimp [fifoBothUpdate] at h0; rw [h_wrst] at h0; cases h0)
      , rrst := (fun h0 => by dsimp [fifoBothUpdate] at h0; rw [h_rrst] at h0; cases h0) }
  | coordinatedReset wRst' rRst' h_coord =>
    by_cases hneg : wRst' = false ∨ rRst' = false
    · rcases h_coord hneg with ⟨hw0, hr0⟩
      subst hw0; subst hr0
      refine
        { w2r_enc := fun _ => rfl
        , r2w_enc := fun _ => rfl
        , wv := rfl
        , wp := fun _ h => by simp [CdcWire.init] at h
        , rv := rfl
        , rp := fun _ h => by simp [CdcWire.init] at h
        , w2r_mono := fun _ _ _ => Nat.le_refl _
        , r2w_mono := fun _ _ _ => Nat.le_refl _
        , w2r_le_w := Nat.le_refl _
        , r2w_le_r := Nat.le_refl _
        , r_le_w2r := Nat.le_refl _
        , w_le_r2w_depth := Nat.zero_le _
        , wfull_safe := fun h => by simp at h
        , rempty_safe := fun h => by simp at h
        , stream_eq := by simp [AsyncFifoState.fifoContents]
        , rlog_len := rfl
        , wrst := fun _ => ⟨rfl, rfl, rfl⟩
        , rrst := fun _ => ⟨rfl, rfl, rfl⟩ }
    · have hw1 : wRst' = true := by cases wRst' <;> simp_all
      have hr1 : rRst' = true := by cases rRst' <;> simp_all
      subst hw1; subst hr1
      exact
        { w2r_enc := hinv.w2r_enc
        , r2w_enc := hinv.r2w_enc
        , wv := hinv.wv
        , wp := hinv.wp
        , rv := hinv.rv
        , rp := hinv.rp
        , w2r_mono := hinv.w2r_mono
        , r2w_mono := hinv.r2w_mono
        , w2r_le_w := hinv.w2r_le_w
        , r2w_le_r := hinv.r2w_le_r
        , r_le_w2r := hinv.r_le_w2r
        , w_le_r2w_depth := hinv.w_le_r2w_depth
        , wfull_safe := hinv.wfull_safe
        , rempty_safe := hinv.rempty_safe
        , stream_eq := hinv.stream_eq
        , rlog_len := hinv.rlog_len
        , wrst := (fun h0 => by cases h0)
        , rrst := (fun h0 => by cases h0) }
  | asyncReleaseSrc _ =>
    exact
      { w2r_enc := hinv.w2r_enc
      , r2w_enc := hinv.r2w_enc
      , wv := hinv.wv
      , wp := hinv.wp
      , rv := hinv.rv
      , rp := hinv.rp
      , w2r_mono := hinv.w2r_mono
      , r2w_mono := hinv.r2w_mono
      , w2r_le_w := hinv.w2r_le_w
      , r2w_le_r := hinv.r2w_le_r
      , r_le_w2r := hinv.r_le_w2r
      , w_le_r2w_depth := hinv.w_le_r2w_depth
      , wfull_safe := hinv.wfull_safe
      , rempty_safe := hinv.rempty_safe
      , stream_eq := hinv.stream_eq
      , rlog_len := hinv.rlog_len
      , wrst := (fun h0 => by cases h0)
      , rrst := hinv.rrst }
  | asyncReleaseDst _ =>
    exact
      { w2r_enc := hinv.w2r_enc
      , r2w_enc := hinv.r2w_enc
      , wv := hinv.wv
      , wp := hinv.wp
      , rv := hinv.rv
      , rp := hinv.rp
      , w2r_mono := hinv.w2r_mono
      , r2w_mono := hinv.r2w_mono
      , w2r_le_w := hinv.w2r_le_w
      , r2w_le_r := hinv.r2w_le_r
      , r_le_w2r := hinv.r_le_w2r
      , w_le_r2w_depth := hinv.w_le_r2w_depth
      , wfull_safe := hinv.wfull_safe
      , rempty_safe := hinv.rempty_safe
      , stream_eq := hinv.stream_eq
      , rlog_len := hinv.rlog_len
      , wrst := hinv.wrst
      , rrst := (fun h0 => by cases h0) }

/-! ### Flagship FIFO Safety, Slot-Collision Freedom, Refinement, Reset Hazard & Liveness -/

theorem wfull_safety {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s)
    (hnf : s.wFull = false) :
    s.wBin < s.r2wCnt ⟨stages - 1, by omega⟩ + 2 ^ aw :=
  hinv.wfull_safe hnf

theorem rempty_safety {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s)
    (hne : s.rEmpty = false) :
    s.rBin < s.w2rCnt ⟨stages - 1, by omega⟩ :=
  hinv.rempty_safe hne

theorem occupancy_bounded {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s) :
    s.rBin ≤ s.wBin ∧ s.wBin ≤ s.rBin + 2 ^ aw := by
  have hw := Nat.le_trans (hinv.w2r_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.w2r_le_w
  have hr := Nat.le_trans (hinv.r2w_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.r2w_le_r
  exact ⟨Nat.le_trans hinv.r_le_w2r hw, Nat.le_trans hinv.w_le_r2w_depth (Nat.add_le_add_right hr _)⟩

theorem no_overflow {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s)
    (hnf : s.wFull = false) :
    s.wBin + 1 ≤ s.rBin + 2 ^ aw := by
  have hr := Nat.le_trans (hinv.r2w_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.r2w_le_r
  have hwf := hinv.wfull_safe hnf
  omega

theorem no_underflow {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s)
    (hne : s.rEmpty = false) :
    s.rBin + 1 ≤ s.wBin := by
  have hw := Nat.le_trans (hinv.w2r_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.w2r_le_w
  have hre := hinv.rempty_safe hne
  omega

/-- No read/write RAM-slot collision (Review Fix S1.3):
    whenever `!wFull && !rEmpty` (concurrent write and valid FWFT read), `waddr ≠ raddr`. -/
theorem no_rw_slot_collision {dw aw stages : Nat} {haw : 1 ≤ aw} {hst : stages ≥ 2}
    (s : AsyncFifoState dw aw stages) (hinv : AsyncFifoInv haw hst s)
    (hnf : s.wFull = false) (hne : s.rEmpty = false) :
    s.wAddr ≠ s.rAddr := by
  have hpos : 0 < 2 ^ aw := Nat.pow_pos (by omega)
  have ho : s.wBin < s.rBin + 2 ^ aw := by
    have := no_overflow s hinv hnf; omega
  have hu : s.rBin < s.wBin := by
    have := no_underflow s hinv hne; omega
  exact (nat_mod_ne_of_lt_add hpos hu ho).symm

/-- End-to-end FIFO stream refinement: across arbitrary asynchronous clocks and coordinated
    reset release, `wLog = rLog ++ fifoContents` and `rLog.length = rBin`. -/
theorem async_fifo_queue_refinement {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (initMem : Nat → BitVec dw) (wRst rRst : Bool)
    (s : AsyncFifoState dw aw stages)
    (hreach : Reachable (AsyncFifoStep hst) (AsyncFifoState.init dw aw stages initMem wRst rRst) s) :
    s.wLog = s.rLog ++ s.fifoContents ∧ s.rLog.length = s.rBin := by
  have hinv := reachable_ind (async_fifo_inv_init dw aw stages haw hst initMem wRst rRst)
    (fun _ _ _ h1 hs => async_fifo_inv_preserved haw hst _ _ _ h1 hs) hreach
  exact ⟨hinv.stream_eq, hinv.rlog_len⟩

theorem async_fifo_asymmetric_reset_release_safe {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : AsyncFifoState dw aw stages)
    (hinv : AsyncFifoInv haw hst s₁)
    (hquiet : s₁.wBin = 0 ∧ s₁.rBin = 0)
    (hrel : s₂ = { s₁ with rRstN := true } ∨ s₂ = { s₁ with wRstN := true }) :
    AsyncFifoInv haw hst s₂ := by
  rcases hrel with rfl | rfl
  · exact async_fifo_inv_preserved haw hst s₁ _ (.asyncResetDst, false, 0#dw, true) hinv
      (.asyncReleaseDst s₁ hquiet)
  · exact async_fifo_inv_preserved haw hst s₁ _ (.asyncResetSrc, true, 0#dw, false) hinv
      (.asyncReleaseSrc s₁ hquiet)

/-- Unilateral reset hazard theorem (Review Fix S4):
    if only `wrst_n` asserts while `rBin = 1`, resetting write pointers (`wBin := 0`)
    without resetting `rclk` breaks `rBin ≤ wBin` (and hence breaks `AsyncFifoInv`). -/
theorem unilateral_reset_breaks_invariant (dw aw stages : Nat) (haw : 1 ≤ aw) (hst : stages ≥ 2) :
    ∃ s s_bad : AsyncFifoState dw aw stages,
      AsyncFifoInv haw hst s ∧
      s_bad = { s with wRstN := false, wBin := 0, wFull := true, wLog := [] } ∧
      ¬ AsyncFifoInv haw hst s_bad := by
  let s : AsyncFifoState dw aw stages :=
    { wRstN := true
    , rRstN := true
    , wBin := 1
    , rBin := 1
    , wFull := false
    , rEmpty := true
    , mem := fun _ => 0#dw
    , w2rWire := CdcWire.init (binToGray (BitVec.ofNat (aw + 1) 1))
    , r2wWire := CdcWire.init (binToGray (BitVec.ofNat (aw + 1) 1))
    , w2rSync := fun _ => binToGray (BitVec.ofNat (aw + 1) 1)
    , r2wSync := fun _ => binToGray (BitVec.ofNat (aw + 1) 1)
    , w2rCnt := fun _ => 1
    , r2wCnt := fun _ => 1
    , wLog := [0#dw]
    , rLog := [0#dw] }
  have hdepth2 : 2 ≤ 2 ^ aw := by
    have : 2 ^ 1 ≤ 2 ^ aw := Nat.pow_le_pow_right (by omega) haw
    simpa using this
  have hinv_s : AsyncFifoInv haw hst s :=
    { w2r_enc := fun _ => rfl
    , r2w_enc := fun _ => rfl
    , wv := rfl
    , wp := fun _ h => by simp [s, CdcWire.init] at h
    , rv := rfl
    , rp := fun _ h => by simp [s, CdcWire.init] at h
    , w2r_mono := fun _ _ _ => Nat.le_refl _
    , r2w_mono := fun _ _ _ => Nat.le_refl _
    , w2r_le_w := Nat.le_refl _
    , r2w_le_r := Nat.le_refl _
    , r_le_w2r := Nat.le_refl _
    , w_le_r2w_depth := by simp [s]
    , wfull_safe := fun _ => by simp [s]; omega
    , rempty_safe := fun h => by simp [s] at h
    , stream_eq := by simp [s, AsyncFifoState.fifoContents]
    , rlog_len := rfl
    , wrst := fun h => by simp [s] at h
    , rrst := fun h => by simp [s] at h }
  let s_bad := { s with wRstN := false, wBin := 0, wFull := true, wLog := [] }
  refine ⟨s, s_bad, hinv_s, rfl, fun hbad => ?_⟩
  have ⟨hr, _⟩ := occupancy_bounded s_bad hbad
  simp [s_bad, s] at hr

/-- Pipeline propagation measure for liveness (strictly decreases whenever write updates
    have not yet propagated across `w2r` when read is not empty). -/
def fifoW2rMeasure {dw aw stages : Nat} (s : AsyncFifoState dw aw stages) : Nat :=
  sumLag stages s.wBin s.w2rCnt + (if s.w2rWire.pendingOld.isSome then 1 else 0)

theorem fifo_w2r_liveness_step {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : AsyncFifoState dw aw stages) (qw0 : BitVec (aw + 1))
    (hinv : AsyncFifoInv haw hst s₁)
    (h_gap : (∃ k : Fin stages, s₁.w2rCnt k < s₁.wBin) ∨ s₁.w2rWire.pendingOld.isSome = true)
    (_h_rst : s₁.rRstN = true)
    (h_meta : s₁.w2rWire.sampleWindow qw0)
    (_h_idle_r : s₁.rEmpty = true)
    (hstep : s₂ = fifoReadUpdate hst s₁ false qw0) :
    fifoW2rMeasure s₂ < fifoW2rMeasure s₁ := by
  subst hstep
  have hne : (false && !s₁.rEmpty) = false := rfl
  have hw_res := resolveGrayStage0_eq s₁.w2rWire s₁.wBin (s₁.w2rCnt ⟨0, by omega⟩) qw0
    hinv.wv hinv.wp hinv.w2r_le_w h_meta
  have hw2r_le : ∀ i : Fin stages,
      s₁.w2rCnt i ≤ shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0) s₁.w2rCnt i := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [shiftStage_zero _ _ _ hi0]
      have : s₁.w2rCnt i = s₁.w2rCnt ⟨0, by omega⟩ := by congr 1; ext; omega
      omega
    · rw [shiftStage_pos _ _ _ (by omega)]
      exact hinv.w2r_mono ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
  have hw2r_bound : ∀ i : Fin stages,
      shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0) s₁.w2rCnt i ≤ s₁.wBin := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [shiftStage_zero _ _ _ hi0]; exact hw_res.2.2
    · rw [shiftStage_pos _ _ _ (by omega)]
      exact Nat.le_trans (hinv.w2r_mono ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp; omega)) hinv.w2r_le_w
  unfold fifoW2rMeasure fifoReadUpdate
  simp only [Bool.false_eq_true, ↓reduceIte, CdcWire.settle_pendingOld, Option.isSome_none]
  cases hpo : s₁.w2rWire.pendingOld with
  | some old =>
    have h_sum_le : sumLag stages s₁.wBin (shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0) s₁.w2rCnt) ≤
        sumLag stages s₁.wBin s₁.w2rCnt := by
      unfold sumLag
      refine sum_map_le_of_pointwise (List.finRange stages) _ _ ?_
      intro i _; have := hw2r_le i; have := hw2r_bound i; omega
    simp only [hpo, Option.isSome_some, ↓reduceIte] at *
    omega
  | none =>
    simp only [hpo, Option.isSome_none, Bool.false_eq_true] at h_gap
    have ⟨k, hk⟩ := h_gap.resolve_right (by decide)
    have h_lt_0 : s₁.w2rCnt ⟨stages - 1, by omega⟩ < s₁.wBin :=
      Nat.lt_of_le_of_lt (hinv.w2r_mono k ⟨stages - 1, by omega⟩ (by dsimp; omega)) hk
    have h_res_eq : resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0 = s₁.wBin := by
      unfold resolveGrayStage0; rw [hpo]; rfl
    have h_sh := shift_increases_from_gap hst s₁.wBin s₁.w2rCnt hinv.w2r_mono hinv.w2r_le_w h_lt_0
    rcases h_sh with ⟨hle_w, j, hj_lt⟩
    rw [← h_res_eq] at hle_w hj_lt
    have h_sum_lt : sumLag stages s₁.wBin (shiftStage (resolveGrayStage0 aw s₁.w2rWire s₁.wBin qw0) s₁.w2rCnt) <
        sumLag stages s₁.wBin s₁.w2rCnt := by
      unfold sumLag
      refine sum_map_lt_of_pointwise (List.finRange stages) _ _ ?_ j (List.mem_finRange j) ?_
      · intro i _; have := hle_w i; have := hw2r_bound i; omega
      · have := hw2r_bound j; omega
    simp only [Option.isSome_none]
    omega

end CDCForge
