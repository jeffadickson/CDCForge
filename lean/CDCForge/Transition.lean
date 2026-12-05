/-
  CDCForge.Transition — Labeled Transition Systems, Multi-Clock Interleaving,
  Transition-Window Metastable Sampling, and Single-Bit / Gray Immunity.

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/

namespace CDCForge

/-- Multi-step reachability relation for any labeled transition system. -/
inductive Reachable {S E : Type} (step : S → E → S → Prop) : S → S → Prop where
  | refl (s : S) : Reachable step s s
  | tail {s₀ s₁ s₂ : S} {e : E} :
      Reachable step s₀ s₁ → step s₁ e s₂ → Reachable step s₀ s₂

/-- Standard invariant induction principle over reachable states. -/
theorem reachable_ind {S E : Type} {step : S → E → S → Prop}
    {Inv : S → Prop} {s₀ s : S}
    (h_init : Inv s₀)
    (h_step : ∀ s₁ s₂ e, Inv s₁ → step s₁ e s₂ → Inv s₂)
    (h_reach : Reachable step s₀ s) : Inv s := by
  induction h_reach with
  | refl => exact h_init
  | tail _ h_tr ih => exact h_step _ _ _ ih h_tr

/-- Forward simulation / refinement between concrete and abstract systems. -/
structure Refines {Sc Sa Ec Ea : Type}
    (cStep : Sc → Ec → Sc → Prop)
    (aStep : Sa → Ea → Sa → Prop)
    (abs : Sc → Sa)
    (Inv : Sc → Prop) : Prop where
  step_sim : ∀ c₁ c₂ ec, Inv c₁ → cStep c₁ ec c₂ →
    abs c₁ = abs c₂ ∨ ∃ ea, aStep (abs c₁) ea (abs c₂)

/-- Dual-domain asynchronous clock & reset interleaving events.
    Note: `bothTick` evaluates both domains from the pre-edge state simultaneously. -/
inductive ClockEvent where
  | srcTick
  | dstTick
  | bothTick
  | asyncResetSrc
  | asyncResetDst
  deriving DecidableEq, Repr

/-- Nondeterministic bitwise metastable resolution:
    every bit `i < w` of sampled `q` resolves to either `d_old[i]` or `d_new[i]`. -/
def MetastableSample {w : Nat} (d_old d_new q : BitVec w) : Prop :=
  ∀ i : Nat, i < w → q.getLsbD i = d_old.getLsbD i ∨ q.getLsbD i = d_new.getLsbD i

/-- Bit-vector formulation of `MetastableSample`:
    no bit of `q` can differ from BOTH `d_old` and `d_new`. -/
theorem metastableSample_iff_bitvec {w : Nat} (d_old d_new q : BitVec w) :
    MetastableSample d_old d_new q ↔ ((q ^^^ d_old) &&& (q ^^^ d_new)) = 0#w := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    rcases h i hi with h1 | h2
    · simp [h1]
    · simp [h2]
  · intro h i hi
    have hbit := congrArg (fun x : BitVec w => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hbit
    cases hq : q.getLsbD i <;> cases ho : d_old.getLsbD i <;> cases hn : d_new.getLsbD i <;>
      simp_all

/-- Transition-window model for a registered CDC crossing wire (Review Fix C1):
    - `val`: current settled value driven by the source register.
    - `pendingOld`: `some old` while an edge transition is actively settling within
      the SDC `set_max_delay` aperture window; cleared (`none`) on destination capture
      so subsequent destination clocks cannot oscillate on stale transitions. -/
structure CdcWire (w : Nat) where
  val : BitVec w
  pendingOld : Option (BitVec w) := none
  deriving DecidableEq, Repr

namespace CdcWire

def init {w : Nat} (v : BitVec w) : CdcWire w :=
  { val := v, pendingOld := none }

/-- Launch a new registered value from the source domain.
    Under bounded bus skew (`set_max_delay <= T_fast_clk`), `pendingOld` records the
    pre-transition value; if a previous transition has not yet settled (`pendingOld = some _`),
    `pendingOld` retains the earlier un-settled value so skew violations are visible. -/
def launch {w : Nat} (wire : CdcWire w) (next : BitVec w) : CdcWire w :=
  if next == wire.val then wire
  else match wire.pendingOld with
    | none => { val := next, pendingOld := some wire.val }
    | some old => { val := next, pendingOld := some old }

/-- Sampling relation at destination stage 0 (`sync_s0`). -/
def sampleWindow {w : Nat} (wire : CdcWire w) (q : BitVec w) : Prop :=
  MetastableSample (wire.pendingOld.getD wire.val) wire.val q

/-- Destination clock settles the active aperture window (`set_max_delay < T_dst_clk`). -/
def settle {w : Nat} (wire : CdcWire w) : CdcWire w :=
  { wire with pendingOld := none }

/-- True when at most one transition is currently crossing the CDC window. -/
def singleTransition {w : Nat} (wire : CdcWire w) : Prop :=
  match wire.pendingOld with
  | none => True
  | some old => old ≠ wire.val

@[simp] theorem launch_val {w : Nat} (wire : CdcWire w) (next : BitVec w) :
    (wire.launch next).val = next := by
  unfold launch
  by_cases h : next == wire.val
  · have heq : next = wire.val := beq_iff_eq.mp h
    simp [heq]
  · cases wire.pendingOld <;> simp [h]

@[simp] theorem settle_val {w : Nat} (wire : CdcWire w) :
    wire.settle.val = wire.val := rfl

@[simp] theorem settle_pendingOld {w : Nat} (wire : CdcWire w) :
    wire.settle.pendingOld = none := rfl

theorem launch_pendingOld_none {w : Nat} (wire : CdcWire w) (next : BitVec w)
    (hnone : wire.pendingOld = none) (old : BitVec w)
    (hold : (wire.launch next).pendingOld = some old) :
    old = wire.val ∧ next ≠ wire.val := by
  unfold launch at hold
  by_cases h : next == wire.val
  · simp [h, hnone] at hold
  · simp [h, hnone] at hold
    exact ⟨hold.symm, fun heq => h (beq_iff_eq.mpr heq)⟩

end CdcWire

/-- Hamming distance at most 1: `a` and `b` agree on all bit positions except at most one `k`. -/
def HammingLe1 {w : Nat} (a b : BitVec w) : Prop :=
  ∃ k : Nat, ∀ i : Nat, i < w → i ≠ k → a.getLsbD i = b.getLsbD i

/-- Settled input cannot produce metastability. -/
theorem metastable_settled {w : Nat} (v q : BitVec w) :
    MetastableSample v v q → q = v := by
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases h i hi with h1 | h2
  · exact h1
  · exact h2

/-- Core CDC Immunity Theorem (universal for all widths `w`):
    If `d_old` and `d_new` differ in at most 1 bit, then ANY metastable resolution `q`
    MUST equal either `d_old` or `d_new` — it can never fabricate a corrupt third value. -/
theorem metastable_hamming_le1 {w : Nat} (d_old d_new q : BitVec w)
    (h_ham : HammingLe1 d_old d_new)
    (h_meta : MetastableSample d_old d_new q) :
    q = d_old ∨ q = d_new := by
  rcases h_ham with ⟨k, hk⟩
  by_cases h_kw : k < w
  · by_cases h_qk : q.getLsbD k = d_old.getLsbD k
    · left
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hik : i = k
      · subst hik; exact h_qk
      · have heq := hk i hi hik
        rcases h_meta i hi with h1 | h2
        · exact h1
        · rw [h2, ← heq]
    · right
      have h_qk_new : q.getLsbD k = d_new.getLsbD k := by
        rcases h_meta k h_kw with h1 | h2
        · exact absurd h1 h_qk
        · exact h2
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hik : i = k
      · subst hik; exact h_qk_new
      · have heq := hk i hi hik
        rcases h_meta i hi with h1 | h2
        · rw [h1, heq]
        · exact h2
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hik : i ≠ k := fun h => h_kw (h ▸ hi)
    have heq := hk i hi hik
    rcases h_meta i hi with h1 | h2
    · exact h1
    · rw [h2, ← heq]

/-- Helper for 1-bit (`Bool`) metastable sampling: `q` resolves to either `b_old` or `b_new`. -/
def BoolSample (b_old b_new q : Bool) : Prop :=
  q = b_old ∨ q = b_new

theorem boolSample_settled (b q : Bool) : BoolSample b b q → q = b := by
  rintro (h | h) <;> exact h

/-- Binary counter transition `3 -> 4` (`011 -> 100`) can corrupt to `7` (`111`) under CDC metastability. -/
theorem binary_metastable_counterexample :
    MetastableSample (3#3) (4#3) (7#3) ∧ (7#3 ≠ 3#3) ∧ (7#3 ≠ 4#3) := by
  refine ⟨?_, by decide, by decide⟩
  rw [metastableSample_iff_bitvec]
  decide

/-- Unskewed 2-step Gray transition (`0000 -> 0001 -> 0011` without `set_max_delay <= T_fast_clk`)
    allows metastable capture of `0010`, which is neither `0000`, `0001`, nor `0011`.
    Formally motivates CDCForge requirement `CDC-SYNC-004` (`set_max_delay` without `set_clock_groups`). -/
theorem bus_skew_two_step_gray_counterexample :
    MetastableSample (0#4) (3#4) (2#4) ∧ (2#4 ≠ 0#4) ∧ (2#4 ≠ 1#4) ∧ (2#4 ≠ 3#4) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [metastableSample_iff_bitvec]
  decide

end CDCForge
