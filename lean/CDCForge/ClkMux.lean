/-
  CDCForge.ClkMux — Glitch-Free Dual-Clock Multiplexer (`rtl/cdcforge_clk_mux.sv`
  and `contracts/cdcforge_clk_mux.vfc`) for ALL `stages >= 2`.

  Proves break-before-make mutual exclusion `!(enA && enB)`, async reset disabling,
  and safe clock switching under `sel_stable_while_switching` (`switchBusy`).
  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.SyncFF

namespace CDCForge

structure ClkMuxState (stages : Nat) where
  sel   : Bool
  rstAN : Bool
  rstBN : Bool
  aSync : Fin stages → Bool
  bSync : Fin stages → Bool
  aWire : BoolWire
  bWire : BoolWire
  enA   : Bool
  enB   : Bool

def ClkMuxState.init (stages : Nat) (selInit : Bool := false) : ClkMuxState stages :=
  { sel   := selInit
  , rstAN := false
  , rstBN := false
  , aSync := fun _ => false
  , bSync := fun _ => false
  , aWire := BoolWire.init (!selInit)
  , bWire := BoolWire.init selInit
  , enA   := false
  , enB   := false }

def ClkMuxState.selAIn {stages : Nat} (s : ClkMuxState stages) : Bool :=
  !s.sel && !s.enB

def ClkMuxState.selBIn {stages : Nat} (s : ClkMuxState stages) : Bool :=
  s.sel && !s.enA

def ClkMuxState.enAPos {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.aSync ⟨stages - 1, by omega⟩

def ClkMuxState.enBPos {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.bSync ⟨stages - 1, by omega⟩

def ClkMuxState.switchBusy {stages : Nat} (s : ClkMuxState stages) : Bool :=
  if s.sel then !s.enB else !s.enA

def chIdle {stages : Nat} (en : Bool) (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  en = false ∧ (∀ k : Fin stages, sync k = false) ∧ w.val = false ∧ w.pendingOld = none

def chActive {stages : Nat} (en : Bool) (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  w.val = true ∧ w.pendingOld ≠ some true ∧
  ((∃ k : Fin stages, sync k = true) → w.pendingOld = none) ∧
  (∀ i j : Fin stages, i.val ≤ j.val → sync j = true → sync i = true) ∧
  (en = true → (∀ k : Fin stages, sync k = true) ∧ w.pendingOld = none)

def chDraining {stages : Nat} (en : Bool) (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  en = true ∧ w.val = false ∧
  (w.pendingOld = some true → ∀ k : Fin stages, sync k = true) ∧
  (w.pendingOld ≠ some false) ∧
  (∀ i j : Fin stages, i.val ≤ j.val → sync i = true → sync j = true)

inductive ClkMuxEvent where
  | flipSel (nextSel : Bool)
  | posA
  | negA
  | posB
  | negB
  | rstBoth
  | relA
  | relB
  deriving DecidableEq, Repr

private def updateWires {stages : Nat} (s : ClkMuxState stages) : ClkMuxState stages :=
  { s with aWire := s.aWire.launch s.selAIn, bWire := s.bWire.launch s.selBIn }

inductive ClkMuxStep {stages : Nat} (hst : stages ≥ 2) :
    ClkMuxState stages → ClkMuxEvent → ClkMuxState stages → Prop where
  | flipSel (s : ClkMuxState stages) (nextSel : Bool)
      (h_ok : s.switchBusy = false ∨ nextSel = s.sel) :
      ClkMuxStep hst s (.flipSel nextSel) (updateWires { s with sel := nextSel })
  | posA (s : ClkMuxState stages) (qA0 : Bool)
      (hrst : s.rstAN = true) (hmeta : s.aWire.sample qA0) :
      ClkMuxStep hst s .posA
        { s with aSync := shiftStage qA0 s.aSync, aWire := s.aWire.settle }
  | negA (s : ClkMuxState stages) (hrst : s.rstAN = true) :
      ClkMuxStep hst s .negA
        (updateWires { s with enA := s.enAPos hst })
  | posB (s : ClkMuxState stages) (qB0 : Bool)
      (hrst : s.rstBN = true) (hmeta : s.bWire.sample qB0) :
      ClkMuxStep hst s .posB
        { s with bSync := shiftStage qB0 s.bSync, bWire := s.bWire.settle }
  | negB (s : ClkMuxState stages) (hrst : s.rstBN = true) :
      ClkMuxStep hst s .negB
        (updateWires { s with enB := s.enBPos hst })
  | rstBoth (s : ClkMuxState stages) :
      ClkMuxStep hst s .rstBoth (ClkMuxState.init stages s.sel)
  | relA (s : ClkMuxState stages) :
      ClkMuxStep hst s .relA { s with rstAN := true }
  | relB (s : ClkMuxState stages) :
      ClkMuxStep hst s .relB { s with rstBN := true }

def ClkMuxInv {stages : Nat} (_hst : stages ≥ 2) (s : ClkMuxState stages) : Prop :=
  s.aWire.val = s.selAIn ∧
  s.bWire.val = s.selBIn ∧
  (s.rstAN = false → (∀ k, s.aSync k = false) ∧ s.enA = false) ∧
  (s.rstBN = false → (∀ k, s.bSync k = false) ∧ s.enB = false) ∧
  (if s.sel = false then
      (chIdle s.enB s.bSync s.bWire ∧ chActive s.enA s.aSync s.aWire) ∨
      (chIdle s.enA s.aSync s.aWire ∧ chDraining s.enB s.bSync s.bWire)
   else
      (chIdle s.enA s.aSync s.aWire ∧ chActive s.enB s.bSync s.bWire) ∨
      (chIdle s.enB s.bSync s.bWire ∧ chDraining s.enA s.aSync s.aWire))

theorem clk_mux_inv_init (stages : Nat) (hst : stages ≥ 2) (selInit : Bool := false) :
    ClkMuxInv hst (ClkMuxState.init stages selInit) := by
  refine ⟨by cases selInit <;> rfl, by cases selInit <;> rfl,
    fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => ⟨fun _ => rfl, rfl⟩, ?_⟩
  cases selInit <;>
    simp [ClkMuxState.init, chIdle, chActive, BoolWire.init]

private theorem shift_mono_drain
    (q0 : Bool) {stages : Nat} (f : Fin stages → Bool)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → f i = true → f j = true)
    (hq : q0 = true → ∀ j : Fin stages, f j = true) :
    ∀ i j : Fin stages, i.val ≤ j.val → shiftStage q0 f i = true → shiftStage q0 f j = true := by
  intro i j hij hi
  by_cases hi0 : i.val = 0
  · rw [shiftStage_zero _ _ _ hi0] at hi
    by_cases hj0 : j.val = 0
    · rw [shiftStage_zero _ _ _ hj0]; exact hi
    · rw [shiftStage_pos _ _ _ (by omega)]; exact hq hi ⟨j.val - 1, by omega⟩
  · have hj0 : j.val ≠ 0 := by omega
    rw [shiftStage_pos _ _ _ (by omega)] at hi
    rw [shiftStage_pos _ _ _ (by omega)]
    exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hi

private theorem launch_false_preserves_idle (w : BoolWire)
    (hval : w.val = false) (hp : w.pendingOld = none) :
    (w.launch false).val = false ∧ (w.launch false).pendingOld = none := by
  simp [BoolWire.launch, hval, hp]

private theorem launch_true_preserves_active {stages : Nat} {en : Bool} {sync : Fin stages → Bool} {w : BoolWire}
    (hact : chActive en sync w) :
    chActive en sync (w.launch true) := by
  rcases hact with ⟨hv, hne, hnone, hmono, hfull⟩
  refine ⟨BoolWire.launch_val _ _, ?_, ?_, hmono, ?_⟩
  · simp [BoolWire.launch, hv, hne]
  · intro hk; rw [BoolWire.launch, hv]; simp [hnone hk]
  · intro hen; rcases hfull hen with ⟨hs, hp⟩
    refine ⟨hs, ?_⟩
    simp [BoolWire.launch, hv, hp]

private theorem launch_true_from_idle {stages : Nat} {en : Bool} {sync : Fin stages → Bool} {w : BoolWire}
    (hi : chIdle en sync w) :
    chActive en sync (w.launch true) := by
  rcases hi with ⟨hen, hsync, hv, hp⟩
  refine ⟨BoolWire.launch_val _ _, ?_, ?_, ?_, fun h => by rw [hen] at h; cases h⟩
  · simp [BoolWire.launch, hv, hp]
  · rintro ⟨k, hk⟩; rw [hsync k] at hk; cases hk
  · intro _ j _ hj; rw [hsync j] at hj; cases hj

private theorem launch_false_preserves_draining {stages : Nat} {en : Bool} {sync : Fin stages → Bool} {w : BoolWire}
    (hdr : chDraining en sync w) :
    chDraining en sync (w.launch false) := by
  rcases hdr with ⟨hen, hv, hpt, hpf, hmono⟩
  refine ⟨hen, BoolWire.launch_val _ _, ?_, ?_, hmono⟩
  · simp [BoolWire.launch, hv]; exact hpt
  · simp [BoolWire.launch, hv]; exact hpf

private theorem wire_sample_false_when_clean (w : BoolWire) (q : Bool)
    (hval : w.val = false) (hp : w.pendingOld = none) (hs : w.sample q) :
    q = false := by
  unfold BoolWire.sample BoolSample at hs
  rw [hp, Option.getD_none, hval] at hs
  exact boolSample_settled false q hs

private theorem wire_sample_true_when_clean (w : BoolWire) (q : Bool)
    (hval : w.val = true) (hp : w.pendingOld = none) (hs : w.sample q) :
    q = true := by
  unfold BoolWire.sample BoolSample at hs
  rw [hp, Option.getD_none, hval] at hs
  exact boolSample_settled true q hs

private theorem wire_sample_true_implies_pending_true (w : BoolWire)
    (hval : w.val = false) (hpne : w.pendingOld ≠ some false)
    (hs : w.sample true) : w.pendingOld = some true := by
  unfold BoolWire.sample BoolSample at hs
  cases hpo : w.pendingOld with
  | none =>
    rw [hpo, Option.getD_none, hval] at hs
    exact absurd (boolSample_settled false true hs) (by decide)
  | some old =>
    cases old with
    | true => rfl
    | false => exact absurd hpo hpne

private theorem chActive_on_pos {stages : Nat} (_hst : stages ≥ 2)
    {en : Bool} {sync : Fin stages → Bool} {w : BoolWire} {q0 : Bool}
    (hact : chActive en sync w) (hm : w.sample q0) :
    chActive en (shiftStage q0 sync) w.settle := by
  rcases hact with ⟨hv, hne, hnone, hmono, hfull⟩
  refine ⟨hv, by simp, fun _ => rfl, ?_, ?_⟩
  · intro i j hij hj
    by_cases hi0 : i.val = 0
    · rw [shiftStage_zero _ _ _ hi0]
      by_cases hj0 : j.val = 0
      · rw [shiftStage_zero _ _ _ hj0] at hj; exact hj
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        rw [shiftStage_pos _ _ _ hj_pos] at hj
        have hpo := hnone ⟨⟨j.val - 1, by omega⟩, hj⟩
        exact wire_sample_true_when_clean w q0 hv hpo hm
    · have hj_pos : 0 < j.val := by omega
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [shiftStage_pos _ _ _ hj_pos] at hj
      rw [shiftStage_pos _ _ _ hi_pos]
      exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hj
  · intro hen
    rcases hfull hen with ⟨hsync, hp⟩
    have hqt : q0 = true := wire_sample_true_when_clean w q0 hv hp hm
    refine ⟨?_, rfl⟩
    intro k
    by_cases hk0 : k.val = 0
    · simp [shiftStage, hk0, hqt]
    · simp [shiftStage, hk0, hsync]

private theorem chDraining_on_pos {stages : Nat} (_hst : stages ≥ 2)
    {en : Bool} {sync : Fin stages → Bool} {w : BoolWire} {q0 : Bool}
    (hdr : chDraining en sync w) (hm : w.sample q0) :
    chDraining en (shiftStage q0 sync) w.settle := by
  rcases hdr with ⟨hen, hv, hpt, hpf, hmono⟩
  refine ⟨hen, hv, fun h => by simp at h, by simp, ?_⟩
  refine shift_mono_drain q0 sync hmono ?_
  intro hq
  exact hpt (wire_sample_true_implies_pending_true w hv hpf (hq ▸ hm))

private theorem launch_drain_from_active {en : Bool} {stages : Nat} {sync : Fin stages → Bool} {w : BoolWire}
    (hen : en = true) (hact : chActive en sync w) :
    chDraining en sync (w.launch false) := by
  rcases hact with ⟨hv, _, _, _, hfull⟩
  rcases hfull hen with ⟨hsync, hp⟩
  refine ⟨hen, BoolWire.launch_val _ _, ?_, ?_, ?_⟩
  · intro _ k; exact hsync k
  · simp [BoolWire.launch, hv, hp]
  · intro _ _ _ _; exact hsync _

private theorem drain_all_false_of_last_false {stages : Nat} (hst : stages ≥ 2)
    (f : Fin stages → Bool)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → f i = true → f j = true)
    (hlast : f ⟨stages - 1, by omega⟩ = false) :
    ∀ k : Fin stages, f k = false := by
  intro k
  cases hfk : f k with
  | false => rfl
  | true =>
    have := hmono k ⟨stages - 1, by omega⟩ (by dsimp; omega) hfk
    rw [hlast] at this
    cases this

private theorem chActive_on_neg {stages : Nat} (hst : stages ≥ 2)
    {en : Bool} {sync : Fin stages → Bool} {w : BoolWire}
    (hact : chActive en sync w) :
    chActive (sync ⟨stages - 1, by omega⟩) sync (w.launch true) := by
  rcases hact with ⟨hv, hne, hnone, hmono, _⟩
  have hact0 : chActive false sync w := ⟨hv, hne, hnone, hmono, fun h => by cases h⟩
  have hl := launch_true_preserves_active hact0
  rcases hl with ⟨hlv, hlne, hlnone, _, _⟩
  refine ⟨hlv, hlne, hlnone, hmono, ?_⟩
  intro hlast
  have hall : ∀ k : Fin stages, sync k = true := fun k =>
    hmono k ⟨stages - 1, by omega⟩ (by dsimp; omega) hlast
  have hp : w.pendingOld = none := hnone ⟨⟨stages - 1, by omega⟩, hlast⟩
  refine ⟨hall, ?_⟩
  simp [BoolWire.launch, hv, hp]

theorem clk_mux_inv_preserved {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (ev : ClkMuxEvent)
    (hinv : ClkMuxInv hst s₁) (hstep : ClkMuxStep hst s₁ ev s₂) :
    ClkMuxInv hst s₂ := by
  rcases hinv with ⟨haw, hbw, har, hbr, hph⟩
  cases hstep with
  | rstBoth => exact clk_mux_inv_init stages hst s₁.sel
  | relA => exact ⟨haw, hbw, fun h => by simp at h, hbr, hph⟩
  | relB => exact ⟨haw, hbw, har, fun h => by simp at h, hph⟩
  | flipSel nextSel h_ok =>
    dsimp only [updateWires]
    refine ⟨BoolWire.launch_val _ _, BoolWire.launch_val _ _, har, hbr, ?_⟩
    by_cases heq : nextSel = s₁.sel
    · rw [heq]
      cases hs : s₁.sel with
      | false =>
        simp only [hs, ↓reduceIte] at hph ⊢
        rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
        · rcases hb with ⟨heb, hsb, hbv, hbp⟩
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selBIn = false by simp [ClkMuxState.selBIn]]
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selAIn = true by simp [ClkMuxState.selAIn, heb]]
          left; exact ⟨⟨heb, hsb, launch_false_preserves_idle _ hbv hbp⟩, launch_true_preserves_active ha⟩
        · rcases ha with ⟨hea, hsa, hav, hap⟩
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selAIn = false by
            rcases hb with ⟨heb, _⟩; simp [ClkMuxState.selAIn, heb]]
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selBIn = false by simp [ClkMuxState.selBIn]]
          right; exact ⟨⟨hea, hsa, launch_false_preserves_idle _ hav hap⟩,
            launch_false_preserves_draining hb⟩
      | true =>
        simp only [hs] at hph ⊢
        rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rcases ha with ⟨hea, hsa, hav, hap⟩
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selAIn = false by simp [ClkMuxState.selAIn]]
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selBIn = true by simp [ClkMuxState.selBIn, hea]]
          left; exact ⟨⟨hea, hsa, launch_false_preserves_idle _ hav hap⟩, launch_true_preserves_active hb⟩
        · rcases hb with ⟨heb, hsb, hbv, hbp⟩
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selBIn = false by
            rcases ha with ⟨hea, _⟩; simp [ClkMuxState.selBIn, hea]]
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selAIn = false by simp [ClkMuxState.selAIn]]
          right; exact ⟨⟨heb, hsb, launch_false_preserves_idle _ hbv hbp⟩,
            launch_false_preserves_draining ha⟩
    · have hnb : s₁.switchBusy = false := by
        rcases h_ok with h | h
        · exact h
        · exact absurd h heq
      cases hs : s₁.sel with
      | false =>
        have hnext : nextSel = true := by cases nextSel <;> simp_all
        subst hnext
        have hea : s₁.enA = true := by
          unfold ClkMuxState.switchBusy at hnb; rw [hs] at hnb
          cases h : s₁.enA <;> simp_all
        simp only [hs, ↓reduceIte] at hph
        rcases hph with ⟨hb, ha⟩ | ⟨ha, _⟩
        · rcases hb with ⟨heb, hsb, hbv, hbp⟩
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selAIn = false by simp [ClkMuxState.selAIn]]
          rw [show ({ s₁ with sel := true } : ClkMuxState stages).selBIn = false by simp [ClkMuxState.selBIn, hea]]
          right
          exact ⟨⟨heb, hsb, launch_false_preserves_idle _ hbv hbp⟩, launch_drain_from_active hea ha⟩
        · rcases ha with ⟨hea0, _⟩; rw [hea] at hea0; cases hea0
      | true =>
        have hnext : nextSel = false := by cases nextSel <;> simp_all
        subst hnext
        have heb : s₁.enB = true := by
          unfold ClkMuxState.switchBusy at hnb; rw [hs] at hnb
          cases h : s₁.enB <;> simp_all
        simp only [hs] at hph
        rcases hph with ⟨ha, hb⟩ | ⟨hb, _⟩
        · rcases ha with ⟨hea, hsa, hav, hap⟩
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selAIn = false by simp [ClkMuxState.selAIn, heb]]
          rw [show ({ s₁ with sel := false } : ClkMuxState stages).selBIn = false by simp [ClkMuxState.selBIn]]
          simp only [↓reduceIte]; right
          exact ⟨⟨hea, hsa, launch_false_preserves_idle _ hav hap⟩, launch_drain_from_active heb hb⟩
        · rcases hb with ⟨heb0, _⟩; rw [heb] at heb0; cases heb0
  | posA qA0 hrst hmeta =>
    refine ⟨haw, hbw, (fun h => by simp [hrst] at h), hbr, ?_⟩
    cases hs : s₁.sel with
    | false =>
      simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · left; exact ⟨hb, chActive_on_pos hst ha hmeta⟩
      · right
        rcases ha with ⟨hea, hsa, hav, hap⟩
        have hq : qA0 = false := wire_sample_false_when_clean s₁.aWire qA0 hav hap hmeta
        subst hq
        refine ⟨⟨hea, ?_, hav, rfl⟩, hb⟩
        exact fun k => by by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hsa]
    | true =>
      simp only [hs] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · left
        rcases ha with ⟨hea, hsa, hav, hap⟩
        have hq : qA0 = false := wire_sample_false_when_clean s₁.aWire qA0 hav hap hmeta
        subst hq
        refine ⟨⟨hea, ?_, hav, rfl⟩, hb⟩
        exact fun k => by by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hsa]
      · right; exact ⟨hb, chDraining_on_pos hst ha hmeta⟩
  | posB qB0 hrst hmeta =>
    refine ⟨haw, hbw, har, (fun h => by simp [hrst] at h), ?_⟩
    cases hs : s₁.sel with
    | false =>
      simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · left
        rcases hb with ⟨heb, hsb, hbv, hbp⟩
        have hq : qB0 = false := wire_sample_false_when_clean s₁.bWire qB0 hbv hbp hmeta
        subst hq
        refine ⟨⟨heb, ?_, hbv, rfl⟩, ha⟩
        exact fun k => by by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hsb]
      · right; exact ⟨ha, chDraining_on_pos hst hb hmeta⟩
    | true =>
      simp only [hs] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · left; exact ⟨ha, chActive_on_pos hst hb hmeta⟩
      · right
        rcases hb with ⟨heb, hsb, hbv, hbp⟩
        have hq : qB0 = false := wire_sample_false_when_clean s₁.bWire qB0 hbv hbp hmeta
        subst hq
        refine ⟨⟨heb, ?_, hbv, rfl⟩, ha⟩
        exact fun k => by by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hsb]
  | negA hrst =>
    dsimp only [updateWires]
    refine ⟨BoolWire.launch_val _ _, BoolWire.launch_val _ _,
      (fun h => by simp [hrst] at h), hbr, ?_⟩
    cases hs : s₁.sel with
    | false =>
      simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rcases hb with ⟨heb, hsb, hbv, hbp⟩
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, heb, Bool.not_false,
          Bool.and_true, Bool.false_and]
        left; exact ⟨⟨rfl, hsb, launch_false_preserves_idle _ hbv hbp⟩, chActive_on_neg hst ha⟩
      · rcases ha with ⟨_, hsa, hav, hap⟩
        have hlast : s₁.enAPos hst = false := hsa ⟨stages - 1, by omega⟩
        rw [hlast]
        rcases hb with ⟨heb, hpt, hpf1, hpf2, hpf3⟩
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, heb, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_and]
        right; exact ⟨⟨rfl, hsa, launch_false_preserves_idle _ hav hap⟩,
          launch_false_preserves_draining ⟨rfl, hpt, hpf1, hpf2, hpf3⟩⟩
    | true =>
      simp only [hs] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases ha with ⟨_, hsa, hav, hap⟩
        have hlast : s₁.enAPos hst = false := hsa ⟨stages - 1, by omega⟩
        rw [hlast]
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_false, Bool.not_true,
          Bool.and_true, Bool.false_and]
        left; exact ⟨⟨rfl, hsa, launch_false_preserves_idle _ hav hap⟩, launch_true_preserves_active hb⟩
      · cases hlast : s₁.enAPos hst with
        | true =>
          change s₁.aSync ⟨stages - 1, by omega⟩ = true at hlast
          simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_true,
            Bool.and_false, Bool.false_and]
          right; refine ⟨?_, ?_⟩
          · rcases hb with ⟨heb, hsb, hbv, hbp⟩
            exact ⟨heb, hsb, launch_false_preserves_idle _ hbv hbp⟩
          · have : chDraining true s₁.aSync s₁.aWire := by
              rcases ha with ⟨_, ha1, ha2, ha3, ha4⟩
              exact ⟨rfl, ha1, ha2, ha3, ha4⟩
            exact launch_false_preserves_draining this
        | false =>
          rcases ha with ⟨hea, hav, hat, haf, hmono⟩
          have hall := drain_all_false_of_last_false hst s₁.aSync hmono hlast
          have hnone : s₁.aWire.pendingOld = none := by
            cases hpo : s₁.aWire.pendingOld with
            | none => rfl
            | some old =>
              cases old with
              | false => exact absurd hpo haf
              | true =>
                have ht := hat hpo ⟨0, by omega⟩
                rw [hall ⟨0, by omega⟩] at ht; cases ht
          simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_false, Bool.not_true,
            Bool.and_true, Bool.false_and]
          left
          refine ⟨⟨rfl, hall, launch_false_preserves_idle _ hav hnone⟩, launch_true_from_idle hb⟩
  | negB hrst =>
    dsimp only [updateWires]
    refine ⟨BoolWire.launch_val _ _, BoolWire.launch_val _ _,
      har, (fun h => by simp [hrst] at h), ?_⟩
    cases hs : s₁.sel with
    | true =>
      simp only [hs] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases ha with ⟨hea, hsa, hav, hap⟩
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, hea, Bool.not_false, Bool.not_true,
          Bool.and_true, Bool.false_and]
        left; exact ⟨⟨rfl, hsa, launch_false_preserves_idle _ hav hap⟩, chActive_on_neg hst hb⟩
      · rcases hb with ⟨_, hsb, hbv, hbp⟩
        have hlast : s₁.enBPos hst = false := hsb ⟨stages - 1, by omega⟩
        rw [hlast]
        rcases ha with ⟨hea, ha1, ha2, ha3, ha4⟩
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, hea, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_and]
        right; exact ⟨⟨rfl, hsb, launch_false_preserves_idle _ hbv hbp⟩,
          launch_false_preserves_draining ⟨rfl, ha1, ha2, ha3, ha4⟩⟩
    | false =>
      simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rcases hb with ⟨_, hsb, hbv, hbp⟩
        have hlast : s₁.enBPos hst = false := hsb ⟨stages - 1, by omega⟩
        rw [hlast]
        simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_false,
          Bool.and_true, Bool.false_and]
        left; exact ⟨⟨rfl, hsb, launch_false_preserves_idle _ hbv hbp⟩, launch_true_preserves_active ha⟩
      · cases hlast : s₁.enBPos hst with
        | true =>
          change s₁.bSync ⟨stages - 1, by omega⟩ = true at hlast
          simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_true,
            Bool.and_false, Bool.false_and]
          right; refine ⟨?_, ?_⟩
          · rcases ha with ⟨hea, hsa, hav, hap⟩
            exact ⟨hea, hsa, launch_false_preserves_idle _ hav hap⟩
          · have : chDraining true s₁.bSync s₁.bWire := by
              rcases hb with ⟨_, hb1, hb2, hb3, hb4⟩
              exact ⟨rfl, hb1, hb2, hb3, hb4⟩
            exact launch_false_preserves_draining this
        | false =>
          rcases hb with ⟨heb, hbv, hbt, hbf, hmono⟩
          have hall := drain_all_false_of_last_false hst s₁.bSync hmono hlast
          have hnone : s₁.bWire.pendingOld = none := by
            cases hpo : s₁.bWire.pendingOld with
            | none => rfl
            | some old =>
              cases old with
              | false => exact absurd hpo hbf
              | true =>
                have ht := hbt hpo ⟨0, by omega⟩
                rw [hall ⟨0, by omega⟩] at ht; cases ht
          simp only [ClkMuxState.selAIn, ClkMuxState.selBIn, Bool.not_false,
            Bool.and_true, Bool.false_and]
          left
          refine ⟨⟨rfl, hall, launch_false_preserves_idle _ hbv hnone⟩, launch_true_from_idle ha⟩

/-- Flagship Mutual Exclusion Theorem: across arbitrary async `clk_a`/`clk_b` ticks,
    `enA` and `enB` are NEVER simultaneously `true` (guarantees zero glitch/contention on `clk_out`). -/
theorem clk_mux_mutual_exclusion {stages : Nat} (hst : stages ≥ 2)
    (s : ClkMuxState stages) (hinv : ClkMuxInv hst s) :
    ¬ (s.enA = true ∧ s.enB = true) := by
  rintro ⟨ha, hb⟩
  have hph := hinv.2.2.2.2
  cases hs : s.sel with
  | false =>
    simp only [hs, ↓reduceIte] at hph
    rcases hph with ⟨⟨hb0, _⟩, _⟩ | ⟨⟨ha0, _⟩, _⟩
    · rw [hb] at hb0; cases hb0
    · rw [ha] at ha0; cases ha0
  | true =>
    simp only [hs] at hph
    rcases hph with ⟨⟨ha0, _⟩, _⟩ | ⟨⟨hb0, _⟩, _⟩
    · rw [ha] at ha0; cases ha0
    · rw [hb] at hb0; cases hb0

theorem clk_mux_reset_safe {stages : Nat} (hst : stages ≥ 2)
    (s : ClkMuxState stages) (hinv : ClkMuxInv hst s) :
    (s.rstAN = false → s.enA = false) ∧ (s.rstBN = false → s.enB = false) :=
  ⟨fun h => (hinv.2.2.1 h).2, fun h => (hinv.2.2.2.1 h).2⟩

theorem clk_mux_safe_switch_from_a_to_b {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (hinv : ClkMuxInv hst s₁)
    (hstep : ClkMuxStep hst s₁ (.flipSel true) s₂)
    (ha : s₁.enA = true) :
    ClkMuxInv hst s₂ ∧ s₂.enA = true ∧ s₂.enB = false := by
  have hnb := clk_mux_mutual_exclusion hst s₁ hinv
  have hnb_f : s₁.enB = false := by
    cases hb : s₁.enB with
    | false => rfl
    | true => exact absurd ⟨ha, hb⟩ hnb
  have h2 := clk_mux_inv_preserved hst s₁ s₂ (.flipSel true) hinv hstep
  cases hstep
  exact ⟨h2, ha, by simp [updateWires, hnb_f]⟩

end CDCForge
