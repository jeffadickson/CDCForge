/-
  CDCForge.SyncFF — Parameterized N-Stage Synchronizer (`cdcforge_sync_ff.sv`)
  with Metastable Stage-0 Sampling, Pipeline Latency Bounds, and `Bool` Chain Helper.

  Covers `rtl/cdcforge_sync_ff.sv` and `contracts/cdcforge_sync_ff.vfc`.
  Zero Mathlib, zero `sorry`.
-/
import CDCForge.Transition

namespace CDCForge

/-- Physical RTL stage support in `rtl/cdcforge_sync_ff.sv` (Review Fix C2):
    `cdcforge_sync_ff.sv` instantiates explicit named registers `sync_s0`, `sync_s1`,
    and `sync_s2` (for `EFF_STAGES >= 3`), matching `STAGES ∈ {2, 3}` in `CDC-SYNC-001`. -/
def RtlSupportedStages (stages : Nat) : Prop :=
  stages = 2 ∨ stages = 3

/-- Parameterized state of an N-stage (`stages >= 2`) bit/vector synchronizer. -/
structure SyncFFState (w stages : Nat) where
  regs : Fin stages → BitVec w
  wire : CdcWire w

def SyncFFState.init (w stages : Nat) (initVal : BitVec w) : SyncFFState w stages :=
  { regs := fun _ => initVal
  , wire := CdcWire.init initVal }

def SyncFFState.qSync {w stages : Nat} (hst : stages ≥ 2) (s : SyncFFState w stages) : BitVec w :=
  s.regs ⟨stages - 1, by omega⟩

inductive SyncEvent (w : Nat) where
  | srcUpdate (next : BitVec w)
  | dstTick
  | asyncReset

/-- Transition relation for `cdcforge_sync_ff` (`stages >= 2`). -/
inductive SyncFFStep {w stages : Nat} (hst : stages ≥ 2) (initVal : BitVec w) :
    SyncFFState w stages → SyncEvent w → SyncFFState w stages → Prop where
  | srcUpdate (s : SyncFFState w stages) (next : BitVec w) :
      SyncFFStep hst initVal s (.srcUpdate next)
        { s with wire := s.wire.launch next }
  | dstTick (s : SyncFFState w stages) (q0 : BitVec w)
      (h_meta : s.wire.sampleWindow q0) :
      SyncFFStep hst initVal s .dstTick
        { regs := fun idx =>
            if _ : idx.val = 0 then q0
            else s.regs ⟨idx.val - 1, by omega⟩
        , wire := s.wire.settle }
  | asyncReset (s : SyncFFState w stages) :
      SyncFFStep hst initVal s .asyncReset
        { s with regs := fun _ => initVal }

/-- Async reset immediately forces all synchronizer stages and `qSync` to `initVal`. -/
theorem sync_async_reset_immediate {w stages : Nat} (hst : stages ≥ 2) (initVal : BitVec w)
    (s₁ s₂ : SyncFFState w stages)
    (hstep : SyncFFStep hst initVal s₁ .asyncReset s₂) :
    s₂.qSync hst = initVal ∧ ∀ k : Fin stages, s₂.regs k = initVal := by
  cases hstep
  exact ⟨rfl, fun _ => rfl⟩

/-- If the crossing wire has Hamming distance <= 1 across its transition window,
    stage 0 captures cleanly (either the pre-transition or post-transition value). -/
theorem sync_metastable_single_bit_safe {w stages : Nat} (_hst : stages ≥ 2) (_initVal : BitVec w)
    (s₁ _s₂ : SyncFFState w stages) (q0 : BitVec w)
    (h_ham : HammingLe1 (s₁.wire.pendingOld.getD s₁.wire.val) s₁.wire.val)
    (h_meta : s₁.wire.sampleWindow q0) :
    q0 = s₁.wire.pendingOld.getD s₁.wire.val ∨ q0 = s₁.wire.val :=
  metastable_hamming_le1 _ _ q0 h_ham h_meta

/-- Multi-cycle settled propagation predicate: `k` consecutive destination clock edges
    with settled input `v` (`wire.val = v`, `wire.pendingOld = none`). -/
inductive SettledTicks {w stages : Nat} (hst : stages ≥ 2) (initVal v : BitVec w) :
    Nat → SyncFFState w stages → SyncFFState w stages → Prop where
  | zero (s : SyncFFState w stages) : SettledTicks hst initVal v 0 s s
  | succ {n : Nat} {s₀ s₁ s₂ : SyncFFState w stages}
      (hprev : SettledTicks hst initVal v n s₀ s₁)
      (hval : s₁.wire.val = v)
      (hnone : s₁.wire.pendingOld = none)
      (hstep : SyncFFStep hst initVal s₁ .dstTick s₂) :
      SettledTicks hst initVal v (n + 1) s₀ s₂

/-- After `k` destination ticks with settled input `v`, the first `min k stages`
    synchronizer stages equal `v` (and `wire` remains settled at `v`). -/
theorem sync_settled_prefix {w stages : Nat} (hst : stages ≥ 2) (initVal v : BitVec w)
    (k : Nat) (s₀ s₁ : SyncFFState w stages)
    (hticks : SettledTicks hst initVal v k s₀ s₁) :
    (k = 0 ∨ (s₁.wire.val = v ∧ s₁.wire.pendingOld = none)) ∧
    ∀ idx : Fin stages, idx.val < k → s₁.regs idx = v := by
  induction hticks with
  | zero s =>
    refine ⟨Or.inl rfl, ?_⟩
    intro idx hlt; omega
  | @succ n s₀ s₁ s₂ _ hval hnone hstep ih =>
    cases hstep with
    | dstTick q0 h_meta =>
      have hsettled : MetastableSample v v q0 := by
        simpa [CdcWire.sampleWindow, hnone, hval] using h_meta
      have hq0 : q0 = v := metastable_settled v q0 hsettled
      refine ⟨Or.inr ⟨by simpa using hval, CdcWire.settle_pendingOld _⟩, ?_⟩
      intro idx hlt
      by_cases h0 : idx.val = 0
      · simp [h0, hq0]
      · simp only [h0, ↓reduceDIte]
        exact ih.2 ⟨idx.val - 1, by omega⟩ (by dsimp; omega)

/-- Exact pipeline latency theorem (generalizing `cdcforge_sync_ff.vfc` `after 2 cycles`
    to ALL `stages >= 2`): after `stages` settled destination ticks holding `v`,
    `qSync = v`. -/
theorem sync_settled_capture_latency {w stages : Nat} (hst : stages ≥ 2) (initVal v : BitVec w)
    (s₀ s₁ : SyncFFState w stages)
    (hticks : SettledTicks hst initVal v stages s₀ s₁) :
    s₁.qSync hst = v := by
  have h := (sync_settled_prefix hst initVal v stages s₀ s₁ hticks).2 ⟨stages - 1, by omega⟩ (by omega)
  exact h

/-- If the input just transitioned to `v` (`pendingOld = some _`), it settles on the
    first `dstTick` and reaches `qSync = v` in at most `stages + 1` ticks. -/
theorem sync_transition_capture_latency {w stages : Nat} (hst : stages ≥ 2) (initVal v : BitVec w)
    (s₀ s₁ s₂ : SyncFFState w stages)
    (_hval : s₀.wire.val = v)
    (_hstep1 : SyncFFStep hst initVal s₀ .dstTick s₁)
    (hticks : SettledTicks hst initVal v stages s₁ s₂) :
    s₂.qSync hst = v :=
  sync_settled_capture_latency hst initVal v s₁ s₂ hticks

/-! ### 1-Bit (`Bool`) Crossing Wire & Synchronizer Helpers for Handshakes -/

structure BoolWire where
  val : Bool
  pendingOld : Option Bool := none
  deriving DecidableEq, Repr

namespace BoolWire

def init (b : Bool) : BoolWire := { val := b, pendingOld := none }

def launch (w : BoolWire) (next : Bool) : BoolWire :=
  if next == w.val then w
  else match w.pendingOld with
    | none => { val := next, pendingOld := some w.val }
    | some old => { val := next, pendingOld := some old }

def sample (w : BoolWire) (q : Bool) : Prop :=
  BoolSample (w.pendingOld.getD w.val) w.val q

def settle (w : BoolWire) : BoolWire :=
  { w with pendingOld := none }

@[simp] theorem launch_val (w : BoolWire) (next : Bool) : (w.launch next).val = next := by
  unfold launch
  by_cases h : next == w.val
  · simp [beq_iff_eq.mp h]
  · cases w.pendingOld <;> simp [h]

@[simp] theorem settle_val (w : BoolWire) : w.settle.val = w.val := rfl
@[simp] theorem settle_pendingOld (w : BoolWire) : w.settle.pendingOld = none := rfl

end BoolWire

/-- Shift a `stages`-deep synchronizer pipeline (`stages >= 2`), capturing `q0` at stage 0. -/
def shiftStage {α : Type} {stages : Nat} (q0 : α) (f : Fin stages → α) (idx : Fin stages) : α :=
  if _ : idx.val = 0 then q0 else f ⟨idx.val - 1, by omega⟩

@[simp] theorem shiftStage_zero {α : Type} {stages : Nat} (q0 : α) (f : Fin stages → α)
    (idx : Fin stages) (h0 : idx.val = 0) :
    shiftStage q0 f idx = q0 := by
  simp [shiftStage, h0]

@[simp] theorem shiftStage_pos {α : Type} {stages : Nat} (q0 : α) (f : Fin stages → α)
    (idx : Fin stages) (hpos : 0 < idx.val) :
    shiftStage q0 f idx = f ⟨idx.val - 1, by omega⟩ := by
  have hne : idx.val ≠ 0 := by omega
  simp [shiftStage, hne]

theorem shiftStage_mono {stages : Nat} (hst : stages ≥ 2) (q0 : Nat) (f : Fin stages → Nat)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → f j ≤ f i)
    (hq_ge : f ⟨0, by omega⟩ ≤ q0) :
    ∀ i j : Fin stages, i.val ≤ j.val → shiftStage q0 f j ≤ shiftStage q0 f i := by
  intro i j hij
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · simp [hi0, hj0]
    · rw [shiftStage_zero _ _ _ hi0, shiftStage_pos _ _ _ (by omega)]
      exact Nat.le_trans (hmono ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)) hq_ge
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)

def parityBit (n : Nat) : Bool := n % 2 == 1

theorem parityBit_succ (n : Nat) : parityBit (n + 1) = !(parityBit n) := by
  unfold parityBit
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem parityBit_ne_succ (n : Nat) : parityBit (n + 1) ≠ parityBit n := by
  rw [parityBit_succ]; cases parityBit n <;> simp

theorem parityBit_eq_of_le_succ {a b : Nat} (hle : a ≤ b) (hup : b ≤ a + 1) :
    parityBit a = parityBit b ↔ a = b := by
  constructor
  · intro hp
    have hdiff : b = a ∨ b = a + 1 := by omega
    rcases hdiff with rfl | rfl
    · rfl
    · exact absurd hp (Ne.symm (parityBit_ne_succ a))
  · intro heq; rw [heq]

/-- Ghost counter resolution for stage 0 of a 1-bit `BoolWire` synchronizer. -/
def resolveStage0Cnt (wire : BoolWire) (hi : Nat) (q0 : Bool) : Nat :=
  if q0 == wire.val then hi else hi - 1

theorem resolveStage0Cnt_eq (wire : BoolWire) (hi lo : Nat) (q0 : Bool)
    (h_val : wire.val = parityBit hi)
    (h_pend : ∀ old, wire.pendingOld = some old → 0 < hi ∧ old = parityBit (hi - 1) ∧ lo ≤ hi - 1)
    (h_none : wire.pendingOld = none → lo ≤ hi)
    (h_meta : wire.sample q0) :
    q0 = parityBit (resolveStage0Cnt wire hi q0) ∧
    lo ≤ resolveStage0Cnt wire hi q0 ∧
    resolveStage0Cnt wire hi q0 ≤ hi := by
  unfold resolveStage0Cnt
  unfold BoolWire.sample BoolSample at h_meta
  cases hpo : wire.pendingOld with
  | none =>
    rw [hpo, Option.getD_none] at h_meta
    have hq : q0 = wire.val := boolSample_settled _ _ h_meta
    have hbeq : (q0 == wire.val) = true := beq_iff_eq.mpr hq
    simp only [hbeq, ↓reduceIte]
    exact ⟨hq.trans h_val, h_none hpo, Nat.le_refl hi⟩
  | some old =>
    rw [hpo, Option.getD_some] at h_meta
    rcases h_pend old hpo with ⟨hpos, hold, hlo⟩
    by_cases hq : q0 = wire.val
    · have hbeq : (q0 == wire.val) = true := beq_iff_eq.mpr hq
      simp only [hbeq, ↓reduceIte]
      exact ⟨hq.trans h_val, Nat.le_trans hlo (by omega), Nat.le_refl hi⟩
    · have hbeq : (q0 == wire.val) = false := by
        cases hc : (q0 == wire.val)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) hq
      have hqe : q0 = old := by
        rcases h_meta with h1 | h2
        · exact h1
        · exact absurd h2 hq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hqe.trans hold, hlo, by omega⟩

end CDCForge
