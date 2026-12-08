/-
  CDCForge.EdgeSync — Synchronized Edge Detector (`rtl/cdcforge_edge_sync.sv`
  and `contracts/cdcforge_edge_sync.vfc`) for ALL `w : Nat` and `stages >= 2`.

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.SyncFF

namespace CDCForge

structure EdgeSyncState (w stages : Nat) where
  sync    : SyncFFState w stages
  dstRstN : Bool
  qPrev   : BitVec w

def EdgeSyncState.init (w stages : Nat) (initVal : BitVec w) (rstN : Bool) :
    EdgeSyncState w stages :=
  { sync    := SyncFFState.init w stages initVal
  , dstRstN := rstN
  , qPrev   := initVal }

def EdgeSyncState.qSync {w stages : Nat} (hst : stages ≥ 2) (s : EdgeSyncState w stages) :
    BitVec w :=
  s.sync.qSync hst

def EdgeSyncState.risePulse {w stages : Nat} (hst : stages ≥ 2) (s : EdgeSyncState w stages) :
    BitVec w :=
  if s.dstRstN then (s.qSync hst &&& ~~~s.qPrev) else 0#w

def EdgeSyncState.fallPulse {w stages : Nat} (hst : stages ≥ 2) (s : EdgeSyncState w stages) :
    BitVec w :=
  if s.dstRstN then (~~~(s.qSync hst) &&& s.qPrev) else 0#w

def EdgeSyncState.anyEdge {w stages : Nat} (hst : stages ≥ 2) (s : EdgeSyncState w stages) :
    BitVec w :=
  if s.dstRstN then (s.qSync hst ^^^ s.qPrev) else 0#w

inductive EdgeSyncEvent (w : Nat) where
  | srcUpdate (next : BitVec w)
  | dstTick
  | asyncReset
  | asyncRelease

inductive EdgeSyncStep {w stages : Nat} (hst : stages ≥ 2) (initVal : BitVec w) :
    EdgeSyncState w stages → EdgeSyncEvent w → EdgeSyncState w stages → Prop where
  | srcUpdate (s : EdgeSyncState w stages) (next : BitVec w) :
      EdgeSyncStep hst initVal s (.srcUpdate next)
        { s with sync := { s.sync with wire := s.sync.wire.launch next } }
  | dstTick (s : EdgeSyncState w stages) (sync' : SyncFFState w stages)
      (hrst : s.dstRstN = true)
      (h_sync : SyncFFStep hst initVal s.sync .dstTick sync') :
      EdgeSyncStep hst initVal s .dstTick
        { sync := sync', dstRstN := true, qPrev := s.qSync hst }
  | asyncReset (s : EdgeSyncState w stages) :
      EdgeSyncStep hst initVal s .asyncReset
        { sync := { s.sync with regs := fun _ => initVal }, dstRstN := false, qPrev := initVal }
  | asyncRelease (s : EdgeSyncState w stages) (hrst : s.dstRstN = false) :
      EdgeSyncStep hst initVal s .asyncRelease { s with dstRstN := true }

theorem edge_sync_reset_quiet {w stages : Nat} (hst : stages ≥ 2)
    (s : EdgeSyncState w stages) (hrst : s.dstRstN = false) :
    s.risePulse hst = 0#w ∧ s.fallPulse hst = 0#w ∧ s.anyEdge hst = 0#w := by
  simp [EdgeSyncState.risePulse, EdgeSyncState.fallPulse, EdgeSyncState.anyEdge, hrst]

theorem edge_sync_rise_fall_disjoint {w stages : Nat} (hst : stages ≥ 2)
    (s : EdgeSyncState w stages) :
    (s.risePulse hst &&& s.fallPulse hst) = 0#w := by
  unfold EdgeSyncState.risePulse EdgeSyncState.fallPulse
  cases hr : s.dstRstN with
  | false => simp
  | true =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, ↓reduceIte]
    cases (s.qSync hst).getLsbD i <;> cases s.qPrev.getLsbD i <;> simp

theorem edge_sync_any_iff_or {w stages : Nat} (hst : stages ≥ 2)
    (s : EdgeSyncState w stages) :
    s.anyEdge hst = (s.risePulse hst ||| s.fallPulse hst) := by
  unfold EdgeSyncState.anyEdge EdgeSyncState.risePulse EdgeSyncState.fallPulse
  cases hr : s.dstRstN with
  | false => simp
  | true =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, ↓reduceIte]
    cases (s.qSync hst).getLsbD i <;> cases s.qPrev.getLsbD i <;> simp [hi]

theorem edge_sync_rise_implies_transition {w stages : Nat} (hst : stages ≥ 2)
    (s : EdgeSyncState w stages) (i : Nat) (hi : i < w)
    (hrise : (s.risePulse hst).getLsbD i = true) :
    s.dstRstN = true ∧ (s.qSync hst).getLsbD i = true ∧ s.qPrev.getLsbD i = false := by
  unfold EdgeSyncState.risePulse at hrise
  cases hr : s.dstRstN with
  | false => simp [hr] at hrise
  | true =>
    simp only [hr, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hrise
    exact ⟨rfl, hrise.1, hrise.2⟩

/-- Step Reset Safety Theorem: after an `.asyncReset` transition in `EdgeSyncStep`,
    all edge outputs (`risePulse`, `fallPulse`, `anyEdge`) are immediately `0#w`. -/
theorem edge_sync_step_reset_quiet {w stages : Nat} (hst : stages ≥ 2)
    (initVal : BitVec w) (s₁ s₂ : EdgeSyncState w stages)
    (hstep : EdgeSyncStep hst initVal s₁ .asyncReset s₂) :
    s₂.dstRstN = false ∧
    s₂.risePulse hst = 0#w ∧ s₂.fallPulse hst = 0#w ∧ s₂.anyEdge hst = 0#w := by
  cases hstep
  exact ⟨rfl, edge_sync_reset_quiet hst _ rfl⟩

/-- Single-Cycle Pulse Theorem: across two consecutive `.dstTick` steps of `EdgeSyncStep`
    where `qSync` settles/remains constant (`s₂.qSync hst = s₁.qSync hst`), both
    `risePulse` and `fallPulse` are `0#w` on the resulting state `s₂` (pulses never persist > 1 cycle). -/
theorem edge_sync_single_cycle_rise {w stages : Nat} (hst : stages ≥ 2)
    (initVal : BitVec w) (s₁ s₂ : EdgeSyncState w stages)
    (hstep : EdgeSyncStep hst initVal s₁ .dstTick s₂)
    (hq : s₂.qSync hst = s₁.qSync hst) :
    s₂.risePulse hst = 0#w ∧ s₂.fallPulse hst = 0#w ∧ s₂.anyEdge hst = 0#w := by
  cases hstep with
  | dstTick _ _ _ =>
    simp [EdgeSyncState.risePulse, EdgeSyncState.fallPulse, EdgeSyncState.anyEdge, hq]

end CDCForge
