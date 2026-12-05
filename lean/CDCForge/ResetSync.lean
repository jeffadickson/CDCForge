/-
  CDCForge.ResetSync — Async-Assert, Sync-Deassert Reset Bridge (`cdcforge_reset_sync.sv`)
  with Async Deassertion Recovery/Removal Metastability (Review Fix C3).

  Covers `rtl/cdcforge_reset_sync.sv` and `contracts/cdcforge_reset_sync.vfc`
  for ALL `stages >= 2`. Zero Mathlib, zero `sorry`.
-/
import CDCForge.SyncFF

namespace CDCForge

/-- State of `cdcforge_reset_sync`:
    - `arstN`: external asynchronous active-low reset input
    - `regs`: `stages`-deep synchronizer chain (`sync_s0 .. sync_s(stages-1)`)
    - `recoveryPending`: true immediately after `arstN` rises `0 -> 1` until the
      first `dst_clk` edge resolves potential recovery/removal metastability on `sync_s0`. -/
structure ResetSyncState (stages : Nat) where
  arstN : Bool
  regs : Fin stages → Bool
  recoveryPending : Bool

def ResetSyncState.initAsserted (stages : Nat) : ResetSyncState stages :=
  { arstN := false
  , regs := fun _ => false
  , recoveryPending := false }

def ResetSyncState.srstN {stages : Nat} (hst : stages ≥ 2) (s : ResetSyncState stages) : Bool :=
  s.regs ⟨stages - 1, by omega⟩

inductive ResetEvent where
  | assertReset
  | deassertReset
  | dstTick
  deriving DecidableEq, Repr

/-- Transition relation for `cdcforge_reset_sync.sv` modeling BOTH immediate async assert
    and async deassert recovery/removal metastability at `sync_s0` (Fix C3). -/
inductive ResetSyncStep {stages : Nat} (hst : stages ≥ 2) :
    ResetSyncState stages → ResetEvent → ResetSyncState stages → Prop where
  | assertReset (s : ResetSyncState stages) :
      ResetSyncStep hst s .assertReset
        { arstN := false, regs := fun _ => false, recoveryPending := false }
  | deassertReset (s : ResetSyncState stages) :
      ResetSyncStep hst s .deassertReset
        { s with
          arstN := true
          recoveryPending := if s.arstN then s.recoveryPending else true }
  | dstTickAsserted (s : ResetSyncState stages) (h : s.arstN = false) :
      ResetSyncStep hst s .dstTick
        { arstN := false, regs := fun _ => false, recoveryPending := false }
  | dstTickReleased (s : ResetSyncState stages) (h : s.arstN = true) (q0 : Bool)
      (hq0 : s.recoveryPending = false → q0 = true) :
      ResetSyncStep hst s .dstTick
        { arstN := true
        , regs := fun idx =>
            if _ : idx.val = 0 then q0
            else s.regs ⟨idx.val - 1, by omega⟩
        , recoveryPending := false }

/-- Prefix-of-`true`s invariant: `regs` is ALWAYS a monotone prefix of `true`s of length
    `m <= stages` followed by `false`s, and `m = 0` while `!arstN` or `recoveryPending`. -/
def ResetSyncInv {stages : Nat} (s : ResetSyncState stages) : Prop :=
  (s.arstN = false → s.recoveryPending = false ∧ ∀ k : Fin stages, s.regs k = false) ∧
  (s.arstN = true → ∃ m : Nat, m ≤ stages ∧
    (s.recoveryPending = true → m = 0) ∧
    (∀ k : Fin stages, (k.val < m → s.regs k = true) ∧ (m ≤ k.val → s.regs k = false)))

theorem reset_sync_inv_init (stages : Nat) :
    ResetSyncInv (ResetSyncState.initAsserted stages) := by
  refine ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun h => ?_⟩
  simp [ResetSyncState.initAsserted] at h

theorem reset_sync_inv_preserved {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ResetSyncState stages) (ev : ResetEvent)
    (hinv : ResetSyncInv s₁) (hstep : ResetSyncStep hst s₁ ev s₂) :
    ResetSyncInv s₂ := by
  cases hstep with
  | assertReset =>
    exact reset_sync_inv_init stages
  | deassertReset =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    cases har : s₁.arstN with
    | false =>
      have h0 := hinv.1 har
      refine ⟨0, Nat.zero_le _, fun _ => rfl, ?_⟩
      intro k; refine ⟨fun hlt => by omega, fun _ => h0.2 k⟩
    | true =>
      rcases hinv.2 har with ⟨m, hm_le, hrec, hregs⟩
      refine ⟨m, hm_le, ?_, hregs⟩
      intro hr; simp at hr; exact hrec hr
  | dstTickAsserted _ =>
    exact reset_sync_inv_init stages
  | dstTickReleased h q0 hq0 =>
    refine ⟨fun h1 => by simp at h1, fun _ => ?_⟩
    rcases hinv.2 h with ⟨m, hm_le, _, hregs⟩
    cases hq : q0 with
    | false =>
      have hm0 : m = 0 := by
        cases hr : s₁.recoveryPending with
        | false => have := hq0 hr; rw [hq] at this; cases this
        | true => exact ‹s₁.recoveryPending = true → m = 0› hr
      refine ⟨0, Nat.zero_le _, fun hrec => by simp at hrec, ?_⟩
      intro k
      refine ⟨fun hlt => by omega, fun _ => ?_⟩
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte]
        exact (hregs ⟨k.val - 1, by omega⟩).2 (by dsimp; omega)
    | true =>
      refine ⟨min (m + 1) stages, Nat.min_le_right _ _, fun hrec => by simp at hrec, ?_⟩
      intro k
      by_cases hk0 : k.val = 0
      · constructor
        · intro _; simp [hk0]
        · intro hge; omega
      · constructor
        · intro hlt
          simp only [hk0, ↓reduceDIte]
          exact (hregs ⟨k.val - 1, by omega⟩).1 (by dsimp; omega)
        · intro hge
          simp only [hk0, ↓reduceDIte]
          exact (hregs ⟨k.val - 1, by omega⟩).2 (by dsimp; omega)

/-- Immediate async assertion: whenever `!arst_n`, `srst_n = false`. -/
theorem async_assert_immediate {stages : Nat} (hst : stages ≥ 2)
    (s : ResetSyncState stages) (hinv : ResetSyncInv s) (har : s.arstN = false) :
    s.srstN hst = false :=
  (hinv.1 har).2 ⟨stages - 1, by omega⟩

/-- Monotonic glitch-free release (Fix C3): once `srst_n = true` with `arst_n = true`,
    ALL stages are `true` and `srst_n` NEVER glitches low on any `dstTick` while `arst_n = true`. -/
theorem monotonic_glitch_free_release {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ResetSyncState stages)
    (hinv : ResetSyncInv s₁)
    (hs1 : s₁.srstN hst = true)
    (har : s₁.arstN = true)
    (hstep : ResetSyncStep hst s₁ .dstTick s₂) :
    s₂.arstN = true ∧ s₂.srstN hst = true := by
  cases hstep with
  | dstTickAsserted h => rw [har] at h; cases h
  | dstTickReleased _ q0 hq0 =>
    rcases hinv.2 har with ⟨m, hm_le, hrec, hregs⟩
    have hms : m = stages := by
      by_cases hlt : m ≤ stages - 1
      · have hf := (hregs ⟨stages - 1, by omega⟩).2 hlt
        change s₁.srstN hst = false at hf
        rw [hs1] at hf; cases hf
      · omega
    have hrec_f : s₁.recoveryPending = false := by
      cases hr : s₁.recoveryPending with
      | false => rfl
      | true => have := hrec hr; omega
    have hq_t : q0 = true := hq0 hrec_f
    refine ⟨rfl, ?_⟩
    simp only [ResetSyncState.srstN]
    have hne0 : (⟨stages - 1, by omega⟩ : Fin stages).val ≠ 0 := by dsimp; omega
    simp only [hne0, ↓reduceDIte]
    exact (hregs ⟨stages - 2, by omega⟩).1 (by omega)

/-- Exact no-premature-release & bounded release theorem (Fix C3):
    Starting right after `deassertReset` (when all stages are `false`),
    1. For `k < stages` `dstTick`s with `arstN = true`, `srstN` stays `false` (`stages - 1` ticks
       guarantees zero premature release even without recovery metastability);
    2. Even WITH worst-case async-deassert recovery metastability on the 1st tick,
       `srstN` is GUARANTEED to release to `true` within `stages + 1` `dstTick`s! -/
inductive ResetDstTicks {stages : Nat} (hst : stages ≥ 2) :
    Nat → ResetSyncState stages → ResetSyncState stages → Prop where
  | zero (s : ResetSyncState stages) : ResetDstTicks hst 0 s s
  | succ {n : Nat} {s₀ s₁ s₂ : ResetSyncState stages}
      (hprev : ResetDstTicks hst n s₀ s₁)
      (hstep : ResetSyncStep hst s₁ .dstTick s₂) :
      ResetDstTicks hst (n + 1) s₀ s₂

private def releaseProgress {stages : Nat} (s : ResetSyncState stages) : Nat :=
  (if s.recoveryPending then 1 else 0) +
    (List.finRange stages |>.countP (fun k => !s.regs k))

theorem no_premature_release {stages : Nat} (hst : stages ≥ 2)
    (k : Nat) (hk : k < stages) (s₀ s₁ : ResetSyncState stages)
    (hinit : s₀.arstN = true ∧ ∀ idx : Fin stages, s₀.regs idx = false)
    (hticks : ResetDstTicks hst k s₀ s₁) :
    s₁.srstN hst = false := by
  suffices h : ∀ idx : Fin stages, k ≤ idx.val → s₁.regs idx = false from
    h ⟨stages - 1, by omega⟩ (by dsimp; omega)
  clear hk
  induction hticks with
  | zero s =>
    intro idx _
    exact hinit.2 idx
  | @succ n s₀ s₁ s₂ hprev hstep ih =>
    cases hstep with
    | dstTickAsserted _ =>
      intro idx _; rfl
    | dstTickReleased _ q0 _ =>
      intro idx hle
      have hne0 : idx.val ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      exact (ih hinit) ⟨idx.val - 1, by omega⟩ (by dsimp; omega)

private theorem reset_dst_ticks_progress {stages : Nat} (hst : stages ≥ 2)
    {n : Nat} {s₀ sn : ResetSyncState stages} (htr : ResetDstTicks hst n s₀ sn)
    (hinv₀ : ResetSyncInv s₀) (har₀ : s₀.arstN = true) :
    ResetSyncInv sn ∧ sn.arstN = true ∧
      (n ≥ 1 → sn.recoveryPending = false ∧
        ∃ m, m ≤ stages ∧ min stages (n - 1) ≤ m ∧
          (∀ k : Fin stages, (k.val < m → sn.regs k = true) ∧ (m ≤ k.val → sn.regs k = false))) := by
  induction htr with
  | zero _ =>
    exact ⟨hinv₀, har₀, fun h => by omega⟩
  | @succ k s₀ sk sk1 _ hstep ih =>
    have ih' := ih hinv₀ har₀
    have hinv_k1 := reset_sync_inv_preserved hst sk sk1 .dstTick ih'.1 hstep
    cases hstep with
    | dstTickAsserted h => rw [ih'.2.1] at h; cases h
    | dstTickReleased _ q0 hq0 =>
      refine ⟨hinv_k1, rfl, fun _ => ?_⟩
      refine ⟨rfl, ?_⟩
      cases k with
      | zero =>
        rcases hinv_k1.2 rfl with ⟨m, hm_le, _, hregs⟩
        exact ⟨m, hm_le, by omega, hregs⟩
      | succ k' =>
        rcases (ih'.2.2 (by omega)) with ⟨hrec_f, m, hm_le, hm_ge, hregs⟩
        have hqt : q0 = true := hq0 hrec_f
        refine ⟨min (m + 1) stages, Nat.min_le_right _ _, by omega, ?_⟩
        intro idx
        by_cases h0 : idx.val = 0
        · constructor
          · intro _; simp [h0, hqt]
          · intro hge; omega
        · constructor
          · intro hlt
            simp only [h0, ↓reduceDIte]
            exact (hregs ⟨idx.val - 1, by omega⟩).1 (by dsimp; omega)
          · intro hge
            simp only [h0, ↓reduceDIte]
            exact (hregs ⟨idx.val - 1, by omega⟩).2 (by dsimp; omega)

theorem clean_release_bounded {stages : Nat} (hst : stages ≥ 2)
    (s₀ s₁ : ResetSyncState stages)
    (hinv₀ : ResetSyncInv s₀) (har₀ : s₀.arstN = true)
    (hticks : ResetDstTicks hst (stages + 1) s₀ s₁) :
    s₁.srstN hst = true := by
  have ⟨_, _, hge⟩ := reset_dst_ticks_progress hst hticks hinv₀ har₀
  rcases (hge (by omega)).2 with ⟨m, hm_le, hm_ge, hregs⟩
  have hms : m = stages := by omega
  rw [hms] at hregs
  exact (hregs ⟨stages - 1, by omega⟩).1 (by dsimp; omega)

end CDCForge
