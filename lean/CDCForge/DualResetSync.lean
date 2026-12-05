/-
  CDCForge.DualResetSync — Coordinated Dual-Domain Reset Bridge & Handshake
  (`rtl/cdcforge_dual_reset_sync.sv` and `contracts/cdcforge_dual_reset_sync.vfc`).

  Models independent asynchronous reset inputs (`src_arst_n`, `dst_arst_n`)
  combined via `comb_arst_n = src_arst_n && dst_arst_n`, dual `cdcforge_reset_sync`
  release chains, and cross-domain release-confirmation synchronizers producing
  `src_rst_busy` and `dst_rst_busy` for ALL `stages >= 2`.
  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.ResetSync

namespace CDCForge

structure DualResetState (stages : Nat) where
  srcArstN    : Bool
  dstArstN    : Bool
  srcRst      : ResetSyncState stages
  dstRst      : ResetSyncState stages
  dst2srcSync : Fin stages → Bool
  src2dstSync : Fin stages → Bool
  dst2srcWire : BoolWire
  src2dstWire : BoolWire

def DualResetState.combArstN {stages : Nat} (s : DualResetState stages) : Bool :=
  s.srcArstN && s.dstArstN

def DualResetState.srcSrstN {stages : Nat} (hst : stages ≥ 2) (s : DualResetState stages) : Bool :=
  s.srcRst.srstN hst

def DualResetState.dstSrstN {stages : Nat} (hst : stages ≥ 2) (s : DualResetState stages) : Bool :=
  s.dstRst.srstN hst

def DualResetState.srcRstBusy {stages : Nat} (hst : stages ≥ 2) (s : DualResetState stages) : Bool :=
  !(s.srcSrstN hst) || !(s.dst2srcSync ⟨stages - 1, by omega⟩)

def DualResetState.dstRstBusy {stages : Nat} (hst : stages ≥ 2) (s : DualResetState stages) : Bool :=
  !(s.dstSrstN hst) || !(s.src2dstSync ⟨stages - 1, by omega⟩)

def DualResetState.initAsserted (stages : Nat) : DualResetState stages :=
  { srcArstN    := false
  , dstArstN    := false
  , srcRst      := ResetSyncState.initAsserted stages
  , dstRst      := ResetSyncState.initAsserted stages
  , dst2srcSync := fun _ => false
  , src2dstSync := fun _ => false
  , dst2srcWire := BoolWire.init false
  , src2dstWire := BoolWire.init false }

inductive DualResetEvent where
  | assertSrc
  | assertDst
  | deassertSrc
  | deassertDst
  | srcTick
  | dstTick
  | bothTick
  deriving DecidableEq, Repr

private def forceAsyncReset {stages : Nat} (srcA dstA : Bool) : DualResetState stages :=
  { srcArstN    := srcA
  , dstArstN    := dstA
  , srcRst      := ResetSyncState.initAsserted stages
  , dstRst      := ResetSyncState.initAsserted stages
  , dst2srcSync := fun _ => false
  , src2dstSync := fun _ => false
  , dst2srcWire := BoolWire.init false
  , src2dstWire := BoolWire.init false }

private def deassertResetOnly {stages : Nat} (_hst : stages ≥ 2)
    (srcA dstA : Bool) (s : DualResetState stages) : DualResetState stages :=
  if srcA && dstA then
    { s with
      srcArstN := true
      dstArstN := true
      srcRst   := { s.srcRst with arstN := true, recoveryPending := if s.srcRst.arstN then s.srcRst.recoveryPending else true }
      dstRst   := { s.dstRst with arstN := true, recoveryPending := if s.dstRst.arstN then s.dstRst.recoveryPending else true } }
  else
    forceAsyncReset srcA dstA

inductive DualResetStep {stages : Nat} (hst : stages ≥ 2) :
    DualResetState stages → DualResetEvent → DualResetState stages → Prop where
  | assertSrc (s : DualResetState stages) :
      DualResetStep hst s .assertSrc (forceAsyncReset false s.dstArstN)
  | assertDst (s : DualResetState stages) :
      DualResetStep hst s .assertDst (forceAsyncReset s.srcArstN false)
  | deassertSrc (s : DualResetState stages) :
      DualResetStep hst s .deassertSrc (deassertResetOnly hst true s.dstArstN s)
  | deassertDst (s : DualResetState stages) :
      DualResetStep hst s .deassertDst (deassertResetOnly hst s.srcArstN true s)
  | srcTick (s : DualResetState stages) (srcRst' : ResetSyncState stages) (qD2S : Bool)
      (h_src : ResetSyncStep hst s.srcRst .dstTick srcRst')
      (h_meta : s.dst2srcWire.sample qD2S) :
      DualResetStep hst s .srcTick
        { s with
          srcRst      := srcRst'
          dst2srcSync := if srcRst'.srstN hst then shiftStage qD2S s.dst2srcSync else fun _ => false
          src2dstWire := s.src2dstWire.launch (srcRst'.srstN hst)
          dst2srcWire := s.dst2srcWire.settle }
  | dstTick (s : DualResetState stages) (dstRst' : ResetSyncState stages) (qS2D : Bool)
      (h_dst : ResetSyncStep hst s.dstRst .dstTick dstRst')
      (h_meta : s.src2dstWire.sample qS2D) :
      DualResetStep hst s .dstTick
        { s with
          dstRst      := dstRst'
          src2dstSync := if dstRst'.srstN hst then shiftStage qS2D s.src2dstSync else fun _ => false
          dst2srcWire := s.dst2srcWire.launch (dstRst'.srstN hst)
          src2dstWire := s.src2dstWire.settle }
  | bothTick (s : DualResetState stages) (srcRst' dstRst' : ResetSyncState stages) (qD2S qS2D : Bool)
      (h_src : ResetSyncStep hst s.srcRst .dstTick srcRst')
      (h_dst : ResetSyncStep hst s.dstRst .dstTick dstRst')
      (h_m1 : s.dst2srcWire.sample qD2S)
      (h_m2 : s.src2dstWire.sample qS2D) :
      DualResetStep hst s .bothTick
        { s with
          srcRst      := srcRst'
          dstRst      := dstRst'
          dst2srcSync := if srcRst'.srstN hst then shiftStage qD2S s.dst2srcSync else fun _ => false
          src2dstSync := if dstRst'.srstN hst then shiftStage qS2D s.src2dstSync else fun _ => false
          dst2srcWire := s.dst2srcWire.settle.launch (dstRst'.srstN hst)
          src2dstWire := s.src2dstWire.settle.launch (srcRst'.srstN hst) }

structure DualResetInv {stages : Nat} (hst : stages ≥ 2) (s : DualResetState stages) : Prop where
  src_arst_eq  : s.srcRst.arstN = s.combArstN
  dst_arst_eq  : s.dstRst.arstN = s.combArstN
  src_inv      : ResetSyncInv s.srcRst
  dst_inv      : ResetSyncInv s.dstRst
  d2s_val      : s.dst2srcWire.val = s.dstSrstN hst
  d2s_pend     : ∀ old, s.dst2srcWire.pendingOld = some old → s.dstSrstN hst = true ∧ old = false
  s2d_val      : s.src2dstWire.val = s.srcSrstN hst
  s2d_pend     : ∀ old, s.src2dstWire.pendingOld = some old → s.srcSrstN hst = true ∧ old = false
  d2s_high     : ∀ k : Fin stages, s.dst2srcSync k = true → s.dstSrstN hst = true ∧ s.srcSrstN hst = true
  s2d_high     : ∀ k : Fin stages, s.src2dstSync k = true → s.srcSrstN hst = true ∧ s.dstSrstN hst = true

theorem dual_reset_inv_init (stages : Nat) (hst : stages ≥ 2) :
    DualResetInv hst (DualResetState.initAsserted stages) :=
  ⟨rfl, rfl, reset_sync_inv_init stages, reset_sync_inv_init stages, rfl,
    (fun _ h => nomatch h), rfl, (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem forceAsyncReset_inv {stages : Nat} (hst : stages ≥ 2) (srcA dstA : Bool)
    (hf : (srcA && dstA) = false) :
    DualResetInv hst (forceAsyncReset srcA dstA) :=
  ⟨by simp [forceAsyncReset, DualResetState.combArstN, hf, ResetSyncState.initAsserted],
    by simp [forceAsyncReset, DualResetState.combArstN, hf, ResetSyncState.initAsserted],
    reset_sync_inv_init stages, reset_sync_inv_init stages, rfl,
    (fun _ h => nomatch h), rfl, (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem reset_step_arst {stages : Nat} {hst : stages ≥ 2} {r₁ r₂ : ResetSyncState stages}
    (hstep : ResetSyncStep hst r₁ .dstTick r₂) : r₂.arstN = r₁.arstN := by
  cases hstep with
  | dstTickAsserted h => exact h.symm
  | dstTickReleased h _ _ => exact h.symm

private theorem reset_step_mono_true {stages : Nat} (hst : stages ≥ 2)
    (r₁ r₂ : ResetSyncState stages) (hinv : ResetSyncInv r₁)
    (hstep : ResetSyncStep hst r₁ .dstTick r₂)
    (htrue : r₁.srstN hst = true) :
    r₂.srstN hst = true := by
  have har : r₁.arstN = true := by
    cases h : r₁.arstN
    · have := async_assert_immediate hst r₁ hinv h
      rw [htrue] at this; cases this
    · rfl
  exact (monotonic_glitch_free_release hst r₁ r₂ hinv htrue har hstep).2

private theorem boolWire_sample_true_implies {w : BoolWire} {cur : Bool}
    (hval : w.val = cur)
    (hpend : ∀ old, w.pendingOld = some old → cur = true ∧ old = false)
    (hsamp : w.sample true) :
    cur = true := by
  unfold BoolWire.sample BoolSample at hsamp
  cases hpo : w.pendingOld with
  | none =>
    rw [hpo, Option.getD_none, hval] at hsamp
    cases hsamp with
    | inl h => exact h.symm
    | inr h => exact h.symm
  | some old =>
    exact (hpend old hpo).1

private theorem boolWire_launch_preserves {w : BoolWire} {cur next : Bool}
    (hval : w.val = cur)
    (hpend : ∀ old, w.pendingOld = some old → cur = true ∧ old = false)
    (hmono : cur = true → next = true) :
    (w.launch next).val = next ∧
    (∀ old, (w.launch next).pendingOld = some old → next = true ∧ old = false) := by
  refine ⟨BoolWire.launch_val w next, ?_⟩
  intro old hold
  unfold BoolWire.launch at hold
  rw [hval] at hold
  by_cases heq : (next == cur) = true
  · simp only [heq, ↓reduceIte] at hold
    rcases hpend old hold with ⟨hc, ho⟩
    exact ⟨hmono hc, ho⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hold
    cases hpo : w.pendingOld with
    | none =>
      rw [hpo] at hold
      cases hold
      have hcur_f : cur = false := by
        cases cur
        · rfl
        · have hn := hmono rfl; subst hn; simp at heq
      have hnext_t : next = true := by
        cases next
        · rw [hcur_f] at heq; simp at heq
        · rfl
      exact ⟨hnext_t, hcur_f⟩
    | some old0 =>
      rw [hpo] at hold
      cases hold
      rcases hpend old hpo with ⟨hc, ho⟩
      exact ⟨hmono hc, ho⟩

private theorem sync_shift_inv {stages : Nat} (_hst : stages ≥ 2)
    (f : Fin stages → Bool) (q0 curRst otherRst otherRst' : Bool)
    (h_other_mono : otherRst = true → otherRst' = true)
    (h_q0 : q0 = true → otherRst = true)
    (hf : ∀ k : Fin stages, f k = true → otherRst = true ∧ curRst = true)
    (hrst' : curRst' = true) :
    ∀ k : Fin stages, shiftStage q0 f k = true → otherRst' = true ∧ curRst' = true := by
  intro k hk
  by_cases hk0 : k.val = 0
  · rw [shiftStage_zero _ _ _ hk0] at hk
    exact ⟨h_other_mono (h_q0 hk), hrst'⟩
  · rw [shiftStage_pos _ _ _ (by omega)] at hk
    exact ⟨h_other_mono (hf ⟨k.val - 1, by omega⟩ hk).1, hrst'⟩

theorem dual_reset_inv_preserved {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : DualResetState stages) (ev : DualResetEvent)
    (hinv : DualResetInv hst s₁) (hstep : DualResetStep hst s₁ ev s₂) :
    DualResetInv hst s₂ := by
  cases hstep with
  | assertSrc => exact forceAsyncReset_inv hst false s₁.dstArstN (by simp)
  | assertDst => exact forceAsyncReset_inv hst s₁.srcArstN false (by simp)
  | deassertSrc =>
    dsimp [deassertResetOnly]
    by_cases hd : s₁.dstArstN = true
    · simp only [hd, Bool.and_self, ↓reduceIte]
      have h1 : ResetSyncInv { s₁.srcRst with arstN := true, recoveryPending := if s₁.srcRst.arstN then s₁.srcRst.recoveryPending else true } :=
        reset_sync_inv_preserved hst s₁.srcRst _ .deassertReset hinv.src_inv (.deassertReset s₁.srcRst)
      have h2 : ResetSyncInv { s₁.dstRst with arstN := true, recoveryPending := if s₁.dstRst.arstN then s₁.dstRst.recoveryPending else true } :=
        reset_sync_inv_preserved hst s₁.dstRst _ .deassertReset hinv.dst_inv (.deassertReset s₁.dstRst)
      exact
        { src_arst_eq := rfl
        , dst_arst_eq := rfl
        , src_inv     := h1
        , dst_inv     := h2
        , d2s_val     := hinv.d2s_val
        , d2s_pend    := hinv.d2s_pend
        , s2d_val     := hinv.s2d_val
        , s2d_pend    := hinv.s2d_pend
        , d2s_high    := hinv.d2s_high
        , s2d_high    := hinv.s2d_high }
    · have hdf : s₁.dstArstN = false := by cases b : s₁.dstArstN <;> simp_all
      simp only [hdf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact forceAsyncReset_inv hst true false (by simp)
  | deassertDst =>
    dsimp [deassertResetOnly]
    by_cases hs : s₁.srcArstN = true
    · simp only [hs, Bool.and_self, ↓reduceIte]
      have h1 : ResetSyncInv { s₁.srcRst with arstN := true, recoveryPending := if s₁.srcRst.arstN then s₁.srcRst.recoveryPending else true } :=
        reset_sync_inv_preserved hst s₁.srcRst _ .deassertReset hinv.src_inv (.deassertReset s₁.srcRst)
      have h2 : ResetSyncInv { s₁.dstRst with arstN := true, recoveryPending := if s₁.dstRst.arstN then s₁.dstRst.recoveryPending else true } :=
        reset_sync_inv_preserved hst s₁.dstRst _ .deassertReset hinv.dst_inv (.deassertReset s₁.dstRst)
      exact
        { src_arst_eq := rfl
        , dst_arst_eq := rfl
        , src_inv     := h1
        , dst_inv     := h2
        , d2s_val     := hinv.d2s_val
        , d2s_pend    := hinv.d2s_pend
        , s2d_val     := hinv.s2d_val
        , s2d_pend    := hinv.s2d_pend
        , d2s_high    := hinv.d2s_high
        , s2d_high    := hinv.s2d_high }
    · have hsf : s₁.srcArstN = false := by cases b : s₁.srcArstN <;> simp_all
      simp only [hsf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact forceAsyncReset_inv hst false true (by simp)
  | srcTick srcRst' qD2S h_src h_meta =>
    have har := reset_step_arst h_src
    have hsmono := reset_step_mono_true hst s₁.srcRst srcRst' hinv.src_inv h_src
    have hs2d := boolWire_launch_preserves hinv.s2d_val hinv.s2d_pend hsmono
    exact
      { src_arst_eq := har.trans hinv.src_arst_eq
      , dst_arst_eq := hinv.dst_arst_eq
      , src_inv     := reset_sync_inv_preserved hst s₁.srcRst srcRst' .dstTick hinv.src_inv h_src
      , dst_inv     := hinv.dst_inv
      , d2s_val     := hinv.d2s_val
      , d2s_pend    := fun _ h => by simp at h
      , s2d_val     := hs2d.1
      , s2d_pend    := hs2d.2
      , d2s_high    := by
          intro k hk
          dsimp at hk
          by_cases hst' : srcRst'.srstN hst = true
          · simp only [hst', ↓reduceIte] at hk
            exact sync_shift_inv hst s₁.dst2srcSync qD2S _ _ _ (fun h => h)
              (fun hq => boolWire_sample_true_implies hinv.d2s_val hinv.d2s_pend (hq ▸ h_meta))
              hinv.d2s_high hst' k hk
          · have hf : srcRst'.srstN hst = false := by cases b : srcRst'.srstN hst <;> simp_all
            simp [hf] at hk
      , s2d_high    := fun k hk => ⟨hsmono (hinv.s2d_high k hk).1, (hinv.s2d_high k hk).2⟩ }
  | dstTick dstRst' qS2D h_dst h_meta =>
    have har := reset_step_arst h_dst
    have hdmono := reset_step_mono_true hst s₁.dstRst dstRst' hinv.dst_inv h_dst
    have hd2s := boolWire_launch_preserves hinv.d2s_val hinv.d2s_pend hdmono
    exact
      { src_arst_eq := hinv.src_arst_eq
      , dst_arst_eq := har.trans hinv.dst_arst_eq
      , src_inv     := hinv.src_inv
      , dst_inv     := reset_sync_inv_preserved hst s₁.dstRst dstRst' .dstTick hinv.dst_inv h_dst
      , d2s_val     := hd2s.1
      , d2s_pend    := hd2s.2
      , s2d_val     := hinv.s2d_val
      , s2d_pend    := fun _ h => by simp at h
      , d2s_high    := fun k hk => ⟨hdmono (hinv.d2s_high k hk).1, (hinv.d2s_high k hk).2⟩
      , s2d_high    := by
          intro k hk
          dsimp at hk
          by_cases hdt' : dstRst'.srstN hst = true
          · simp only [hdt', ↓reduceIte] at hk
            exact sync_shift_inv hst s₁.src2dstSync qS2D _ _ _ (fun h => h)
              (fun hq => boolWire_sample_true_implies hinv.s2d_val hinv.s2d_pend (hq ▸ h_meta))
              hinv.s2d_high hdt' k hk
          · have hf : dstRst'.srstN hst = false := by cases b : dstRst'.srstN hst <;> simp_all
            simp [hf] at hk }
  | bothTick srcRst' dstRst' qD2S qS2D h_src h_dst h_m1 h_m2 =>
    have har1 := reset_step_arst h_src
    have har2 := reset_step_arst h_dst
    have hsmono := reset_step_mono_true hst s₁.srcRst srcRst' hinv.src_inv h_src
    have hdmono := reset_step_mono_true hst s₁.dstRst dstRst' hinv.dst_inv h_dst
    have hd2s := boolWire_launch_preserves (w := s₁.dst2srcWire.settle)
      ((BoolWire.settle_val _).trans hinv.d2s_val) (fun _ h => by simp at h) hdmono
    have hs2d := boolWire_launch_preserves (w := s₁.src2dstWire.settle)
      ((BoolWire.settle_val _).trans hinv.s2d_val) (fun _ h => by simp at h) hsmono
    exact
      { src_arst_eq := har1.trans hinv.src_arst_eq
      , dst_arst_eq := har2.trans hinv.dst_arst_eq
      , src_inv     := reset_sync_inv_preserved hst s₁.srcRst srcRst' .dstTick hinv.src_inv h_src
      , dst_inv     := reset_sync_inv_preserved hst s₁.dstRst dstRst' .dstTick hinv.dst_inv h_dst
      , d2s_val     := hd2s.1
      , d2s_pend    := hd2s.2
      , s2d_val     := hs2d.1
      , s2d_pend    := hs2d.2
      , d2s_high    := by
          intro k hk
          dsimp at hk
          by_cases hst' : srcRst'.srstN hst = true
          · simp only [hst', ↓reduceIte] at hk
            exact sync_shift_inv hst s₁.dst2srcSync qD2S _ _ _ hdmono
              (fun hq => boolWire_sample_true_implies hinv.d2s_val hinv.d2s_pend (hq ▸ h_m1))
              hinv.d2s_high hst' k hk
          · have hf : srcRst'.srstN hst = false := by cases b : srcRst'.srstN hst <;> simp_all
            simp [hf] at hk
      , s2d_high    := by
          intro k hk
          dsimp at hk
          by_cases hdt' : dstRst'.srstN hst = true
          · simp only [hdt', ↓reduceIte] at hk
            exact sync_shift_inv hst s₁.src2dstSync qS2D _ _ _ hsmono
              (fun hq => boolWire_sample_true_implies hinv.s2d_val hinv.s2d_pend (hq ▸ h_m2))
              hinv.s2d_high hdt' k hk
          · have hf : dstRst'.srstN hst = false := by cases b : dstRst'.srstN hst <;> simp_all
            simp [hf] at hk }

/-! ### Flagship Unilateral-Reset & Coordinated-Release Safety Theorems -/

theorem unilateral_src_assert_resets_both {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : DualResetState stages) (hstep : DualResetStep hst s₁ .assertSrc s₂) :
    s₂.srcSrstN hst = false ∧ s₂.dstSrstN hst = false ∧
    s₂.srcRstBusy hst = true ∧ s₂.dstRstBusy hst = true := by
  cases hstep
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unilateral_dst_assert_resets_both {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : DualResetState stages) (hstep : DualResetStep hst s₁ .assertDst s₂) :
    s₂.srcSrstN hst = false ∧ s₂.dstSrstN hst = false ∧
    s₂.srcRstBusy hst = true ∧ s₂.dstRstBusy hst = true := by
  cases hstep
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dual_reset_no_premature_release {stages : Nat} (hst : stages ≥ 2)
    (s : DualResetState stages) (hinv : DualResetInv hst s)
    (h_either : s.srcArstN = false ∨ s.dstArstN = false) :
    s.srcSrstN hst = false ∧ s.dstSrstN hst = false ∧
    s.srcRstBusy hst = true ∧ s.dstRstBusy hst = true := by
  have hcomb : s.combArstN = false := by
    unfold DualResetState.combArstN
    rcases h_either with h | h <;> simp [h]
  have hs := async_assert_immediate hst s.srcRst hinv.src_inv (hinv.src_arst_eq.trans hcomb)
  have hd := async_assert_immediate hst s.dstRst hinv.dst_inv (hinv.dst_arst_eq.trans hcomb)
  change s.srcSrstN hst = false at hs
  change s.dstSrstN hst = false at hd
  refine ⟨hs, hd, ?_, ?_⟩ <;> simp [DualResetState.srcRstBusy, DualResetState.dstRstBusy, hs, hd]

theorem src_not_busy_implies_both_released {stages : Nat} (hst : stages ≥ 2)
    (s : DualResetState stages) (hinv : DualResetInv hst s)
    (hnb : s.srcRstBusy hst = false) :
    s.srcSrstN hst = true ∧ s.dstSrstN hst = true := by
  unfold DualResetState.srcRstBusy at hnb
  have hs : s.srcSrstN hst = true := by
    cases h : s.srcSrstN hst <;> simp_all
  have hd2s : s.dst2srcSync ⟨stages - 1, by omega⟩ = true := by
    cases h : s.dst2srcSync ⟨stages - 1, by omega⟩ <;> simp_all
  exact ⟨hs, (hinv.d2s_high ⟨stages - 1, by omega⟩ hd2s).1⟩

theorem dst_not_busy_implies_both_released {stages : Nat} (hst : stages ≥ 2)
    (s : DualResetState stages) (hinv : DualResetInv hst s)
    (hnb : s.dstRstBusy hst = false) :
    s.dstSrstN hst = true ∧ s.srcSrstN hst = true := by
  unfold DualResetState.dstRstBusy at hnb
  have hd : s.dstSrstN hst = true := by
    cases h : s.dstSrstN hst <;> simp_all
  have hs2d : s.src2dstSync ⟨stages - 1, by omega⟩ = true := by
    cases h : s.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
  exact ⟨hd, (hinv.s2d_high ⟨stages - 1, by omega⟩ hs2d).1⟩

end CDCForge
