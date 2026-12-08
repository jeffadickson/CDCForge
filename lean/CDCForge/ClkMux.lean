/-
  CDCForge.ClkMux — Glitch-Free Dual-Clock Multiplexer (`rtl/cdcforge_clk_mux.sv`
  and `contracts/cdcforge_clk_mux.vfc`) for ALL `stages >= 2`.

  Models the default `ASYNC_RST_GATE = 0` architecture:
  - Per-domain `cdcforge_reset_sync` bridges (`u_rst_a`, `u_rst_b`) feed `u_sync_a` / `u_sync_b`
    and gate `sel_a_in` / `sel_b_in` with synchronized `rst_*_pos_n`.
  - Unilateral async reset assertion clears `rst_*_pos_n` and `aSync`/`bSync` immediately,
    and glitch-lessly clears `en_a_neg` / `en_b_neg` on the very next `negedge clk_*` with
    ZERO runt clock glitches on `clk_out`.
  - Unconditional `clk_mux_glitch_free_clk_out` (NO `hno_rst` exclusion needed) and
    unconditional `clk_mux_unilateral_reset_safe` (NO `h_clean` precondition needed).

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.SyncFF
import CDCForge.ResetSync

namespace CDCForge

structure ClkMuxState (stages : Nat) where
  sel   : Bool
  clkA  : Bool
  clkB  : Bool
  rstA  : ResetSyncState stages
  rstB  : ResetSyncState stages
  aSync : Fin stages → Bool
  bSync : Fin stages → Bool
  aWire : BoolWire
  bWire : BoolWire
  enA   : Bool
  enB   : Bool

def ClkMuxState.init (stages : Nat) (selInit : Bool := false) : ClkMuxState stages :=
  { sel   := selInit
  , clkA  := false
  , clkB  := false
  , rstA  := ResetSyncState.initAsserted stages
  , rstB  := ResetSyncState.initAsserted stages
  , aSync := fun _ => false
  , bSync := fun _ => false
  , aWire := BoolWire.init false
  , bWire := BoolWire.init false
  , enA   := false
  , enB   := false }

def ClkMuxState.rstAN {stages : Nat} (s : ClkMuxState stages) : Bool :=
  s.rstA.arstN

def ClkMuxState.rstBN {stages : Nat} (s : ClkMuxState stages) : Bool :=
  s.rstB.arstN

def ClkMuxState.rstAPosN {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.rstA.srstN hst

def ClkMuxState.rstBPosN {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.rstB.srstN hst

def ClkMuxState.enAPos {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.aSync ⟨stages - 1, by omega⟩

def ClkMuxState.enBPos {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.bSync ⟨stages - 1, by omega⟩

/-- Matches `rtl/cdcforge_clk_mux.sv`:
    `assign sel_a_in = rst_a_pos_n && !sel && !en_b_neg && !en_b_pos;` -/
def ClkMuxState.selAIn {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.rstAPosN hst && !s.sel && !s.enB && !(s.enBPos hst)

/-- Matches `rtl/cdcforge_clk_mux.sv`:
    `assign sel_b_in = rst_b_pos_n && sel && !en_a_neg && !en_a_pos;` -/
def ClkMuxState.selBIn {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  s.rstBPosN hst && s.sel && !s.enA && !(s.enAPos hst)

def ClkMuxState.switchBusy {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Bool :=
  if s.sel then (!s.enB || s.enA || s.enAPos hst) else (!s.enA || s.enB || s.enBPos hst)

def ClkMuxState.clkOut {stages : Nat} (s : ClkMuxState stages) : Bool :=
  (s.clkA && s.enA) || (s.clkB && s.enB)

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

def chReset {stages : Nat} (hst : stages ≥ 2) (clk en : Bool) (r : ResetSyncState stages)
    (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  r.srstN hst = false ∧
  (∀ k : Fin stages, sync k = false) ∧
  w.val = false ∧
  (∀ old : Bool, w.pendingOld = some old → ∀ k : Fin stages, r.regs k = false) ∧
  (en = true → clk = false → ∀ k : Fin stages, r.regs k = false)

def chOff {stages : Nat} (hst : stages ≥ 2) (en : Bool) (r : ResetSyncState stages)
    (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  en = false ∧ (∀ k : Fin stages, sync k = false) ∧ w.val = false ∧
  ((r.srstN hst = true ∧ w.pendingOld = none) ∨
   (r.srstN hst = false ∧ ∀ old : Bool, w.pendingOld = some old → ∀ k : Fin stages, r.regs k = false))

def chActiveOrReset {stages : Nat} (hst : stages ≥ 2) (clk en : Bool) (r : ResetSyncState stages)
    (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  (r.srstN hst = true ∧ chActive en sync w) ∨
  (r.srstN hst = false ∧ chReset hst clk en r sync w)

def chDrainOrReset {stages : Nat} (hst : stages ≥ 2) (clk en : Bool) (r : ResetSyncState stages)
    (sync : Fin stages → Bool) (w : BoolWire) : Prop :=
  (r.srstN hst = true ∧ chDraining en sync w) ∨
  (r.srstN hst = false ∧ en = true ∧ chReset hst clk en r sync w)

inductive ClkMuxEvent where
  | flipSel (nextSel : Bool)
  | posA
  | negA
  | posB
  | negB
  | rstA
  | rstB
  | rstBoth
  | relA
  | relB
  deriving DecidableEq, Repr

private def updateWires {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) :
    ClkMuxState stages :=
  { s with aWire := s.aWire.launch (s.selAIn hst), bWire := s.bWire.launch (s.selBIn hst) }

inductive ClkMuxStep {stages : Nat} (hst : stages ≥ 2) :
    ClkMuxState stages → ClkMuxEvent → ClkMuxState stages → Prop where
  | flipSel (s : ClkMuxState stages) (nextSel : Bool)
      (h_ok : s.switchBusy hst = false ∨ nextSel = s.sel) :
      ClkMuxStep hst s (.flipSel nextSel) (updateWires hst { s with sel := nextSel })
  | posA (s : ClkMuxState stages) (rstA' : ResetSyncState stages) (qA0 : Bool)
      (hclk : s.clkA = false)
      (h_rst : ResetSyncStep hst s.rstA .dstTick rstA')
      (hmeta : s.aWire.sample qA0) :
      ClkMuxStep hst s .posA
        (updateWires hst
          { s with
            clkA := true
            rstA := rstA'
            aSync := if rstA'.srstN hst then shiftStage qA0 s.aSync else fun _ => false
            aWire := s.aWire.settle })
  | negA (s : ClkMuxState stages) (hclk : s.clkA = true) :
      ClkMuxStep hst s .negA
        (updateWires hst
          { s with
            clkA := false
            enA := if s.rstAPosN hst then s.enAPos hst else false })
  | posB (s : ClkMuxState stages) (rstB' : ResetSyncState stages) (qB0 : Bool)
      (hclk : s.clkB = false)
      (h_rst : ResetSyncStep hst s.rstB .dstTick rstB')
      (hmeta : s.bWire.sample qB0) :
      ClkMuxStep hst s .posB
        (updateWires hst
          { s with
            clkB := true
            rstB := rstB'
            bSync := if rstB'.srstN hst then shiftStage qB0 s.bSync else fun _ => false
            bWire := s.bWire.settle })
  | negB (s : ClkMuxState stages) (hclk : s.clkB = true) :
      ClkMuxStep hst s .negB
        (updateWires hst
          { s with
            clkB := false
            enB := if s.rstBPosN hst then s.enBPos hst else false })
  /-- Unilateral async reset assertion on A (`ASYNC_RST_GATE = 0`, no `h_clean` needed). -/
  | rstA (s : ClkMuxState stages) :
      ClkMuxStep hst s .rstA
        (updateWires hst
          { s with
            rstA := ResetSyncState.initAsserted stages
            aSync := fun _ => false })
  /-- Unilateral async reset assertion on B (`ASYNC_RST_GATE = 0`, no `h_clean` needed). -/
  | rstB (s : ClkMuxState stages) :
      ClkMuxStep hst s .rstB
        (updateWires hst
          { s with
            rstB := ResetSyncState.initAsserted stages
            bSync := fun _ => false })
  /-- Simultaneous async reset assertion on both domains (glitch-lessly clears `enA`/`enB` on negedge). -/
  | rstBoth (s : ClkMuxState stages) :
      ClkMuxStep hst s .rstBoth
        (updateWires hst
          { s with
            rstA := ResetSyncState.initAsserted stages
            rstB := ResetSyncState.initAsserted stages
            aSync := fun _ => false
            bSync := fun _ => false })
  | relA (s : ClkMuxState stages) (rstA' : ResetSyncState stages)
      (h_rst : ResetSyncStep hst s.rstA .deassertReset rstA') :
      ClkMuxStep hst s .relA { s with rstA := rstA' }
  | relB (s : ClkMuxState stages) (rstB' : ResetSyncState stages)
      (h_rst : ResetSyncStep hst s.rstB .deassertReset rstB') :
      ClkMuxStep hst s .relB { s with rstB := rstB' }

def ClkMuxInv {stages : Nat} (hst : stages ≥ 2) (s : ClkMuxState stages) : Prop :=
  ResetSyncInv s.rstA ∧
  ResetSyncInv s.rstB ∧
  s.aWire.val = s.selAIn hst ∧
  s.bWire.val = s.selBIn hst ∧
  (if s.sel = false then
      (chOff hst s.enB s.rstB s.bSync s.bWire ∧
       chActiveOrReset hst s.clkA s.enA s.rstA s.aSync s.aWire) ∨
      (chOff hst s.enA s.rstA s.aSync s.aWire ∧
       chDrainOrReset hst s.clkB s.enB s.rstB s.bSync s.bWire)
   else
      (chOff hst s.enA s.rstA s.aSync s.aWire ∧
       chActiveOrReset hst s.clkB s.enB s.rstB s.bSync s.bWire) ∨
      (chOff hst s.enB s.rstB s.bSync s.bWire ∧
       chDrainOrReset hst s.clkA s.enA s.rstA s.aSync s.aWire))

theorem clk_mux_inv_init (stages : Nat) (hst : stages ≥ 2) (selInit : Bool := false) :
    ClkMuxInv hst (ClkMuxState.init stages selInit) := by
  refine ⟨reset_sync_inv_init stages, reset_sync_inv_init stages, ?_, ?_, ?_⟩
  · simp [ClkMuxState.init, ClkMuxState.selAIn, ClkMuxState.rstAPosN, ResetSyncState.srstN,
      ResetSyncState.initAsserted, BoolWire.init]
  · simp [ClkMuxState.init, ClkMuxState.selBIn, ClkMuxState.rstBPosN, ResetSyncState.srstN,
      ResetSyncState.initAsserted, BoolWire.init]
  · have h0 : chOff hst false (ResetSyncState.initAsserted stages) (fun _ => false) (BoolWire.init false) :=
      ⟨rfl, fun _ => rfl, rfl, Or.inr ⟨rfl, fun _ h => by simp [BoolWire.init] at h⟩⟩
    have h1 : chActiveOrReset hst false false (ResetSyncState.initAsserted stages) (fun _ => false) (BoolWire.init false) :=
      Or.inr ⟨rfl, rfl, fun _ => rfl, rfl, fun _ h => by simp [BoolWire.init] at h, fun h => by cases h⟩
    cases selInit <;> simp [ClkMuxState.init] <;> exact Or.inl ⟨h0, h1⟩

private theorem selAIn_of_sel {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.sel = true) : s.selAIn hst = false := by
  simp [ClkMuxState.selAIn, h]

private theorem selAIn_of_rst {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.rstAPosN hst = false) : s.selAIn hst = false := by
  simp [ClkMuxState.selAIn, h]

private theorem selAIn_of_enB {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.enB = true) : s.selAIn hst = false := by
  simp [ClkMuxState.selAIn, h]

private theorem selAIn_of_idle {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (hs : s.sel = false) (heb : s.enB = false) (hebp : s.enBPos hst = false) :
    s.selAIn hst = s.rstAPosN hst := by
  simp [ClkMuxState.selAIn, hs, heb, hebp]

private theorem selBIn_of_ns {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.sel = false) : s.selBIn hst = false := by
  simp [ClkMuxState.selBIn, h]

private theorem selBIn_of_rst {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.rstBPosN hst = false) : s.selBIn hst = false := by
  simp [ClkMuxState.selBIn, h]

private theorem selBIn_of_enA {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (h : s.enA = true) : s.selBIn hst = false := by
  simp [ClkMuxState.selBIn, h]

private theorem selBIn_of_idle {stages : Nat} {hst : stages ≥ 2} {s : ClkMuxState stages}
    (hs : s.sel = true) (hea : s.enA = false) (heap : s.enAPos hst = false) :
    s.selBIn hst = s.rstBPosN hst := by
  simp [ClkMuxState.selBIn, hs, hea, heap]

private theorem reset_step_mono_true {stages : Nat} (hst : stages ≥ 2)
    {r₁ r₂ : ResetSyncState stages} (hinv : ResetSyncInv r₁)
    (hstep : ResetSyncStep hst r₁ .dstTick r₂) (ht : r₁.srstN hst = true) :
    r₂.srstN hst = true := by
  have har : r₁.arstN = true := by
    cases h : r₁.arstN
    · have := async_assert_immediate hst r₁ hinv h
      rw [ht] at this; cases this
    · rfl
  exact (monotonic_glitch_free_release hst r₁ r₂ hinv ht har hstep).2

private theorem reset_step_srst_false_of_all_false {stages : Nat} (hst : stages ≥ 2)
    {r₁ r₂ : ResetSyncState stages}
    (hstep : ResetSyncStep hst r₁ .dstTick r₂)
    (hall : ∀ k : Fin stages, r₁.regs k = false) :
    r₂.srstN hst = false := by
  cases hstep with
  | dstTickAsserted => simp [ResetSyncState.srstN]
  | dstTickReleased =>
    simp [ResetSyncState.srstN, (show ¬(stages - 1 = 0) by omega), hall]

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

private theorem launch_false_preserves_w (w : BoolWire) (hval : w.val = false) :
    w.launch false = w := by
  simp [BoolWire.launch, hval]

private theorem chOff_launch_false {stages : Nat} {hst : stages ≥ 2} {en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (ho : chOff hst en r sync w) :
    chOff hst en r sync (w.launch false) := by
  rw [launch_false_preserves_w w ho.2.2.1]; exact ho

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
    (hen : en = false) (hsync : ∀ k : Fin stages, sync k = false)
    (hv : w.val = false) (hp : w.pendingOld = none) :
    chActive en sync (w.launch true) := by
  refine ⟨BoolWire.launch_val _ _, ?_, ?_, ?_, fun h => by rw [hen] at h; cases h⟩
  · simp [BoolWire.launch, hv, hp]
  · rintro ⟨k, hk⟩; rw [hsync k] at hk; cases hk
  · intro _ j _ hj; rw [hsync j] at hj; cases hj

private theorem launch_false_preserves_draining {stages : Nat} {en : Bool} {sync : Fin stages → Bool} {w : BoolWire}
    (hdr : chDraining en sync w) :
    chDraining en sync (w.launch false) := by
  rcases hdr with ⟨hen, hv, hpt, hpf, hmono⟩
  rw [launch_false_preserves_w w hv]
  exact ⟨hen, hv, hpt, hpf, hmono⟩

private theorem chReset_launch_false {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hr : chReset hst clk en r sync w) :
    chReset hst clk en r sync (w.launch false) := by
  rw [launch_false_preserves_w w hr.2.2.1]; exact hr

private theorem chActiveOrReset_launch_srst {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hact : chActiveOrReset hst clk en r sync w) :
    chActiveOrReset hst clk en r sync (w.launch (r.srstN hst)) := by
  rcases hact with ⟨hr, ha⟩ | ⟨hf, hrs⟩
  · rw [hr]; exact Or.inl ⟨hr, launch_true_preserves_active ha⟩
  · rw [hf]; exact Or.inr ⟨hf, chReset_launch_false hrs⟩

private theorem chDrainOrReset_launch_false {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hdr : chDrainOrReset hst clk en r sync w) :
    chDrainOrReset hst clk en r sync (w.launch false) := by
  rcases hdr with ⟨hr, hd⟩ | ⟨hf, hen, hrs⟩
  · exact Or.inl ⟨hr, launch_false_preserves_draining hd⟩
  · exact Or.inr ⟨hf, hen, chReset_launch_false hrs⟩

private theorem chOff_to_chActiveOrReset {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (ho : chOff hst en r sync w) :
    chActiveOrReset hst clk en r sync (w.launch (r.srstN hst)) := by
  rcases ho with ⟨hen, hsync, hv, hsub⟩
  rcases hsub with ⟨hr, hp⟩ | ⟨hf, hpt⟩
  · rw [hr]; exact Or.inl ⟨hr, launch_true_from_idle hen hsync hv hp⟩
  · rw [hf, launch_false_preserves_w w hv]
    exact Or.inr ⟨hf, hf, hsync, hv, hpt, fun h => by rw [hen] at h; cases h⟩

private theorem chActiveOrReset_to_reset {stages : Nat} {hst : stages ≥ 2} {clk clk' en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (_hact : chActiveOrReset hst clk en r sync w) :
    chReset hst clk' en (ResetSyncState.initAsserted stages) (fun _ => false) (w.launch false) :=
  ⟨rfl, fun _ => rfl, BoolWire.launch_val _ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem chOff_to_reset {stages : Nat} {hst : stages ≥ 2} {en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (ho : chOff hst en r sync w) :
    chOff hst en (ResetSyncState.initAsserted stages) (fun _ => false) (w.launch false) :=
  ⟨ho.1, fun _ => rfl, BoolWire.launch_val _ _, Or.inr ⟨rfl, fun _ _ _ => rfl⟩⟩

private theorem chDrainOrReset_to_reset {stages : Nat} {hst : stages ≥ 2} {clk clk' en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hdr : chDrainOrReset hst clk en r sync w) :
    chDrainOrReset hst clk' en (ResetSyncState.initAsserted stages) (fun _ => false) (w.launch false) := by
  have hen : en = true := by
    rcases hdr with ⟨_, hd⟩ | ⟨_, hen, _⟩
    · exact hd.1
    · exact hen
  exact Or.inr ⟨rfl, hen, rfl, fun _ => rfl, BoolWire.launch_val _ _,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem launch_drain_from_active {en : Bool} {stages : Nat} {sync : Fin stages → Bool} {w : BoolWire}
    (hen : en = true) (hact : chActive en sync w) :
    chDraining en sync (w.launch false) := by
  rcases hact with ⟨hv, _, _, _, hfull⟩
  rcases hfull hen with ⟨hsync, hp⟩
  refine ⟨hen, BoolWire.launch_val _ _, ?_, ?_, ?_⟩
  · intro _ k; exact hsync k
  · simp [BoolWire.launch, hv, hp]
  · intro _ _ _ _; exact hsync _

private theorem chActiveOrReset_to_drain {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hen : en = true) (hact : chActiveOrReset hst clk en r sync w) :
    chDrainOrReset hst clk en r sync (w.launch false) := by
  rcases hact with ⟨hr, ha⟩ | ⟨hf, hrs⟩
  · exact Or.inl ⟨hr, launch_drain_from_active hen ha⟩
  · exact Or.inr ⟨hf, hen, chReset_launch_false hrs⟩

private theorem chOff_rel {stages : Nat} {hst : stages ≥ 2} {en : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hstep : ResetSyncStep hst r .deassertReset r') (ho : chOff hst en r sync w) :
    chOff hst en r' sync w := by
  cases hstep
  simpa [chOff, ResetSyncState.srstN] using ho

private theorem chActiveOrReset_rel {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hstep : ResetSyncStep hst r .deassertReset r') (ha : chActiveOrReset hst clk en r sync w) :
    chActiveOrReset hst clk en r' sync w := by
  cases hstep
  simpa [chActiveOrReset, chReset, ResetSyncState.srstN] using ha

private theorem chDrainOrReset_rel {stages : Nat} {hst : stages ≥ 2} {clk en : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hstep : ResetSyncStep hst r .deassertReset r') (hd : chDrainOrReset hst clk en r sync w) :
    chDrainOrReset hst clk en r' sync w := by
  cases hstep
  simpa [chDrainOrReset, chReset, ResetSyncState.srstN] using hd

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

private theorem chOff_sync_after_pos {stages : Nat} {hst : stages ≥ 2} {en q0 : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (h_rst : ResetSyncStep hst r .dstTick r') (hmeta : w.sample q0)
    (ho : chOff hst en r sync w) :
    let sync' := if r'.srstN hst then shiftStage q0 sync else fun _ => false
    (∀ k : Fin stages, sync' k = false) ∧
    (r'.srstN hst = true → w.pendingOld = none) := by
  dsimp only
  rcases ho with ⟨_, hsync, hv, hsub⟩
  by_cases hrs : r'.srstN hst = true
  · have hpo_none : w.pendingOld = none := by
      rcases hsub with ⟨_, hp⟩ | ⟨_, hpt⟩
      · exact hp
      · cases hpo : w.pendingOld with
        | none => rfl
        | some old =>
          have hf := reset_step_srst_false_of_all_false hst h_rst (hpt old hpo)
          rw [hrs] at hf; cases hf
    have hq0 : q0 = false := wire_sample_false_when_clean w q0 hv hpo_none hmeta
    refine ⟨?_, fun _ => hpo_none⟩
    simp only [hrs, ↓reduceIte]
    intro k; by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hq0, hsync]
  · have hrf : r'.srstN hst = false := Bool.eq_false_iff.mpr hrs
    exact ⟨by simp [hrf], fun h => by rw [hrf] at h; cases h⟩

private theorem chOff_step_pos_stays_off {stages : Nat} {hst : stages ≥ 2} {en q0 : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (h_rst : ResetSyncStep hst r .dstTick r') (hmeta : w.sample q0)
    (ho : chOff hst en r sync w) :
    let sync' := if r'.srstN hst then shiftStage q0 sync else fun _ => false
    chOff hst en r' sync' (w.settle.launch false) := by
  have hs := chOff_sync_after_pos h_rst hmeta ho
  rcases ho with ⟨hen, _, hv, _⟩
  refine ⟨hen, hs.1, BoolWire.launch_val _ _, ?_⟩
  by_cases hrs : r'.srstN hst = true
  · left; refine ⟨hrs, ?_⟩
    simp [BoolWire.launch, hv]
  · have hrf : r'.srstN hst = false := Bool.eq_false_iff.mpr hrs
    right; refine ⟨hrf, ?_⟩
    intro _ h; simp [BoolWire.launch, hv] at h

private theorem chActiveOrReset_step_pos {stages : Nat} {hst : stages ≥ 2} {en q0 : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hrinv : ResetSyncInv r) (h_rst : ResetSyncStep hst r .dstTick r')
    (hmeta : w.sample q0) (ha : chActiveOrReset hst false en r sync w) :
    let sync' := if r'.srstN hst then shiftStage q0 sync else fun _ => false
    chActiveOrReset hst true en r' sync' (w.settle.launch (r'.srstN hst)) := by
  dsimp only
  rcases ha with ⟨hr, hact⟩ | ⟨_, _, hsync, hv, hpt, hen0⟩
  · have hr' : r'.srstN hst = true := reset_step_mono_true hst hrinv h_rst hr
    simp only [hr', ↓reduceIte]
    left; refine ⟨hr', ?_⟩
    have hact' := chActive_on_pos hst hact hmeta
    have hv' : w.settle.val = true := hact'.1
    unfold BoolWire.launch
    rw [hv']; simp; exact hact'
  · by_cases hr' : r'.srstN hst = true
    · have h_not_all : ¬ (∀ k : Fin stages, r.regs k = false) := fun hall => by
        have hf := reset_step_srst_false_of_all_false hst h_rst hall
        rw [hr'] at hf; cases hf
      have henf : en = false := by
        cases hen_b : en
        · rfl
        · exact absurd (hen0 hen_b rfl) h_not_all
      have hpo_none : w.pendingOld = none := by
        cases hpo : w.pendingOld with
        | none => rfl
        | some old => exact absurd (hpt old hpo) h_not_all
      have hq0 : q0 = false := wire_sample_false_when_clean w q0 hv hpo_none hmeta
      have hsync' : shiftStage q0 sync = fun _ => false := by
        funext k; by_cases hk0 : k.val = 0 <;> simp [shiftStage, hk0, hq0, hsync]
      simp only [hr', ↓reduceIte]
      left; refine ⟨hr', ?_⟩
      rw [hsync']
      exact launch_true_from_idle henf (fun _ => rfl) (by simp [hv]) (by simp)
    · have hrf : r'.srstN hst = false := Bool.eq_false_iff.mpr hr'
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      right; refine ⟨hrf, hrf, fun _ => rfl, BoolWire.launch_val _ _, ?_, fun _ hc => by cases hc⟩
      intro _ h; simp [BoolWire.launch, hv] at h

private theorem chDrainOrReset_step_pos {stages : Nat} {hst : stages ≥ 2} {en q0 : Bool}
    {r r' : ResetSyncState stages} {sync : Fin stages → Bool} {w : BoolWire}
    (hrinv : ResetSyncInv r) (h_rst : ResetSyncStep hst r .dstTick r')
    (hmeta : w.sample q0) (hd : chDrainOrReset hst false en r sync w) :
    let sync' := if r'.srstN hst then shiftStage q0 sync else fun _ => false
    chDrainOrReset hst true en r' sync' (w.settle.launch false) := by
  dsimp only
  rcases hd with ⟨hr, hdr⟩ | ⟨_, hen, _, hsync, hv, hpt, hen0⟩
  · have hr' : r'.srstN hst = true := reset_step_mono_true hst hrinv h_rst hr
    simp only [hr', ↓reduceIte]
    left; refine ⟨hr', ?_⟩
    exact launch_false_preserves_draining (chDraining_on_pos hst hdr hmeta)
  · have hall := hen0 hen rfl
    have hrf : r'.srstN hst = false := reset_step_srst_false_of_all_false hst h_rst hall
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    right; refine ⟨hrf, hen, hrf, fun _ => rfl, BoolWire.launch_val _ _, ?_, fun _ hc => by cases hc⟩
    intro _ h; simp [BoolWire.launch, hv] at h

theorem clk_mux_inv_preserved {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (ev : ClkMuxEvent)
    (hinv : ClkMuxInv hst s₁) (hstep : ClkMuxStep hst s₁ ev s₂) :
    ClkMuxInv hst s₂ := by
  rcases hinv with ⟨hriA, hriB, haw, hbw, hph⟩
  cases hstep with
  | relA rstA' h_rst =>
    have heq : rstA'.srstN hst = s₁.rstA.srstN hst := by cases h_rst; rfl
    have hselA : ({ s₁ with rstA := rstA' } : ClkMuxState stages).selAIn hst = s₁.selAIn hst := by
      simp [ClkMuxState.selAIn, ClkMuxState.rstAPosN, ClkMuxState.enBPos, heq]
    have hselB : ({ s₁ with rstA := rstA' } : ClkMuxState stages).selBIn hst = s₁.selBIn hst := by
      simp [ClkMuxState.selBIn, ClkMuxState.rstBPosN, ClkMuxState.enAPos]
    refine ⟨reset_sync_inv_preserved hst s₁.rstA rstA' .deassertReset hriA h_rst, hriB,
      haw.trans hselA.symm, hbw.trans hselB.symm, ?_⟩
    cases hs : s₁.sel <;> simp only [hs, ↓reduceIte] at hph ⊢
    · rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hb, chActiveOrReset_rel h_rst ha⟩
      · exact Or.inr ⟨chOff_rel h_rst ha, hb⟩
    · rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨chOff_rel h_rst ha, hb⟩
      · exact Or.inr ⟨hb, chDrainOrReset_rel h_rst ha⟩
  | relB rstB' h_rst =>
    have heq : rstB'.srstN hst = s₁.rstB.srstN hst := by cases h_rst; rfl
    have hselA : ({ s₁ with rstB := rstB' } : ClkMuxState stages).selAIn hst = s₁.selAIn hst := by
      simp [ClkMuxState.selAIn, ClkMuxState.rstAPosN, ClkMuxState.enBPos]
    have hselB : ({ s₁ with rstB := rstB' } : ClkMuxState stages).selBIn hst = s₁.selBIn hst := by
      simp [ClkMuxState.selBIn, ClkMuxState.rstBPosN, ClkMuxState.enAPos, heq]
    refine ⟨hriA, reset_sync_inv_preserved hst s₁.rstB rstB' .deassertReset hriB h_rst,
      haw.trans hselA.symm, hbw.trans hselB.symm, ?_⟩
    cases hs : s₁.sel <;> simp only [hs, ↓reduceIte] at hph ⊢
    · rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨chOff_rel h_rst hb, ha⟩
      · exact Or.inr ⟨ha, chDrainOrReset_rel h_rst hb⟩
    · rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨ha, chActiveOrReset_rel h_rst hb⟩
      · exact Or.inr ⟨chOff_rel h_rst hb, ha⟩
  | rstA =>
    dsimp only [updateWires]
    refine ⟨reset_sync_inv_init stages, hriB, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [selAIn_of_rst (by rfl), selBIn_of_ns (by rfl)]
        exact Or.inl ⟨chOff_launch_false hb, Or.inr ⟨rfl, chActiveOrReset_to_reset ha⟩⟩
      · rw [selAIn_of_rst (by rfl), selBIn_of_ns (by rfl)]
        exact Or.inr ⟨chOff_to_reset ha, chDrainOrReset_launch_false hb⟩
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [selAIn_of_rst (by rfl), selBIn_of_idle (by rfl) (by exact ha.1) (by rfl)]
        exact Or.inl ⟨chOff_to_reset ha, chActiveOrReset_launch_srst hb⟩
      · have hea : s₁.enA = true := by rcases ha with ⟨_, hdr⟩ | ⟨_, hea, _⟩; exact hdr.1; exact hea
        rw [selAIn_of_rst (by rfl), selBIn_of_enA (by exact hea)]
        exact Or.inr ⟨chOff_launch_false hb, chDrainOrReset_to_reset ha⟩
  | rstB =>
    dsimp only [updateWires]
    refine ⟨hriA, reset_sync_inv_init stages, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [selBIn_of_rst (by rfl), selAIn_of_idle (by rfl) (by exact hb.1) (by rfl)]
        exact Or.inl ⟨chOff_to_reset hb, chActiveOrReset_launch_srst ha⟩
      · have heb : s₁.enB = true := by rcases hb with ⟨_, hdr⟩ | ⟨_, heb, _⟩; exact hdr.1; exact heb
        rw [selBIn_of_rst (by rfl), selAIn_of_enB (by exact heb)]
        exact Or.inr ⟨chOff_launch_false ha, chDrainOrReset_to_reset hb⟩
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [selAIn_of_sel (by rfl), selBIn_of_rst (by rfl)]
        exact Or.inl ⟨chOff_launch_false ha, Or.inr ⟨rfl, chActiveOrReset_to_reset hb⟩⟩
      · rw [selAIn_of_sel (by rfl), selBIn_of_rst (by rfl)]
        exact Or.inr ⟨chOff_to_reset hb, chDrainOrReset_launch_false ha⟩
  | rstBoth =>
    dsimp only [updateWires]
    refine ⟨reset_sync_inv_init stages, reset_sync_inv_init stages,
      BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    rw [selAIn_of_rst (by rfl), selBIn_of_rst (by rfl)]
    cases hs : s₁.sel <;> simp only [hs, ↓reduceIte, Bool.true_eq_false] at hph ⊢
    · rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨chOff_to_reset hb, Or.inr ⟨rfl, chActiveOrReset_to_reset ha⟩⟩
      · exact Or.inr ⟨chOff_to_reset ha, chDrainOrReset_to_reset hb⟩
    · rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨chOff_to_reset ha, Or.inr ⟨rfl, chActiveOrReset_to_reset hb⟩⟩
      · exact Or.inr ⟨chOff_to_reset hb, chDrainOrReset_to_reset ha⟩
  | flipSel nextSel h_ok =>
    dsimp only [updateWires]
    refine ⟨hriA, hriB, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    by_cases heq : nextSel = s₁.sel
    · subst heq
      cases hs : s₁.sel
      · simp only [hs, ↓reduceIte] at hph ⊢
        rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
        · rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by exact hb.1) (by exact hb.2.1 ⟨stages - 1, by omega⟩)]
          exact Or.inl ⟨chOff_launch_false hb, chActiveOrReset_launch_srst ha⟩
        · have heb : s₁.enB = true := by rcases hb with ⟨_, hdr⟩ | ⟨_, heb, _⟩; exact hdr.1; exact heb
          rw [selBIn_of_ns (by rfl), selAIn_of_enB (by exact heb)]
          exact Or.inr ⟨chOff_launch_false ha, chDrainOrReset_launch_false hb⟩
      · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
        rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by exact ha.1) (by exact ha.2.1 ⟨stages - 1, by omega⟩)]
          exact Or.inl ⟨chOff_launch_false ha, chActiveOrReset_launch_srst hb⟩
        · have hea : s₁.enA = true := by rcases ha with ⟨_, hdr⟩ | ⟨_, hea, _⟩; exact hdr.1; exact hea
          rw [selAIn_of_sel (by rfl), selBIn_of_enA (by exact hea)]
          exact Or.inr ⟨chOff_launch_false hb, chDrainOrReset_launch_false ha⟩
    · have hnb : s₁.switchBusy hst = false := by
        rcases h_ok with h | h
        · exact h
        · exact absurd h heq
      cases hs : s₁.sel
      · have hnext : nextSel = true := by cases nextSel <;> simp_all
        subst hnext
        have hea : s₁.enA = true := by
          unfold ClkMuxState.switchBusy at hnb; rw [hs] at hnb
          cases h : s₁.enA <;> simp_all
        simp only [hs, ↓reduceIte] at hph
        rcases hph with ⟨hb, ha⟩ | ⟨ha, _⟩
        · rw [selAIn_of_sel (by rfl), selBIn_of_enA (by exact hea)]
          simp only [Bool.true_eq_false, ↓reduceIte]
          exact Or.inr ⟨chOff_launch_false hb, chActiveOrReset_to_drain hea ha⟩
        · rw [ha.1] at hea; cases hea
      · have hnext : nextSel = false := by cases nextSel <;> simp_all
        subst hnext
        have heb : s₁.enB = true := by
          unfold ClkMuxState.switchBusy at hnb; rw [hs] at hnb
          cases h : s₁.enB <;> simp_all
        simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph
        rcases hph with ⟨ha, hb⟩ | ⟨hb, _⟩
        · rw [selBIn_of_ns (by rfl), selAIn_of_enB (by exact heb)]
          simp only [↓reduceIte]
          exact Or.inr ⟨chOff_launch_false ha, chActiveOrReset_to_drain heb hb⟩
        · rw [hb.1] at heb; cases heb
  | posA rstA' qA0 hclk h_rst hmeta =>
    dsimp only [updateWires]
    have hriA' := reset_sync_inv_preserved hst s₁.rstA rstA' .dstTick hriA h_rst
    refine ⟨hriA', hriB, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    rw [hclk] at hph
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by exact hb.1) (by exact hb.2.1 ⟨stages - 1, by omega⟩)]
        exact Or.inl ⟨chOff_launch_false hb, chActiveOrReset_step_pos hriA h_rst hmeta ha⟩
      · have heb : s₁.enB = true := by rcases hb with ⟨_, hdr⟩ | ⟨_, heb, _⟩; exact hdr.1; exact heb
        rw [selBIn_of_ns (by rfl), selAIn_of_enB (by exact heb)]
        exact Or.inr ⟨chOff_step_pos_stays_off h_rst hmeta ha, chDrainOrReset_launch_false hb⟩
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hs' := chOff_sync_after_pos h_rst hmeta ha
        have hena_pos : (if rstA'.srstN hst then shiftStage qA0 s₁.aSync else fun _ => false)
            ⟨stages - 1, by omega⟩ = false := hs'.1 ⟨stages - 1, by omega⟩
        rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by exact ha.1) (by simpa [ClkMuxState.enAPos] using hena_pos)]
        exact Or.inl ⟨chOff_step_pos_stays_off h_rst hmeta ha, chActiveOrReset_launch_srst hb⟩
      · have hea : s₁.enA = true := by rcases ha with ⟨_, hdr⟩ | ⟨_, hea, _⟩; exact hdr.1; exact hea
        rw [selAIn_of_sel (by rfl), selBIn_of_enA (by exact hea)]
        exact Or.inr ⟨chOff_launch_false hb, chDrainOrReset_step_pos hriA h_rst hmeta ha⟩
  | posB rstB' qB0 hclk h_rst hmeta =>
    dsimp only [updateWires]
    have hriB' := reset_sync_inv_preserved hst s₁.rstB rstB' .dstTick hriB h_rst
    refine ⟨hriA, hriB', BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    rw [hclk] at hph
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · have hs' := chOff_sync_after_pos h_rst hmeta hb
        have henb_pos : (if rstB'.srstN hst then shiftStage qB0 s₁.bSync else fun _ => false)
            ⟨stages - 1, by omega⟩ = false := hs'.1 ⟨stages - 1, by omega⟩
        rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by exact hb.1) (by simpa [ClkMuxState.enBPos] using henb_pos)]
        exact Or.inl ⟨chOff_step_pos_stays_off h_rst hmeta hb, chActiveOrReset_launch_srst ha⟩
      · have heb : s₁.enB = true := by rcases hb with ⟨_, hdr⟩ | ⟨_, heb, _⟩; exact hdr.1; exact heb
        rw [selBIn_of_ns (by rfl), selAIn_of_enB (by exact heb)]
        exact Or.inr ⟨chOff_launch_false ha, chDrainOrReset_step_pos hriB h_rst hmeta hb⟩
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by exact ha.1) (by exact ha.2.1 ⟨stages - 1, by omega⟩)]
        exact Or.inl ⟨chOff_launch_false ha, chActiveOrReset_step_pos hriB h_rst hmeta hb⟩
      · have hea : s₁.enA = true := by rcases ha with ⟨_, hdr⟩ | ⟨_, hea, _⟩; exact hdr.1; exact hea
        rw [selAIn_of_sel (by rfl), selBIn_of_enA (by exact hea)]
        exact Or.inr ⟨chOff_step_pos_stays_off h_rst hmeta hb, chDrainOrReset_launch_false ha⟩
  | negA hclk =>
    dsimp only [updateWires]
    refine ⟨hriA, hriB, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by exact hb.1) (by exact hb.2.1 ⟨stages - 1, by omega⟩)]
        left; refine ⟨chOff_launch_false hb, ?_⟩
        rcases ha with ⟨hr, hact⟩ | ⟨hf, _, hsync, hv, hpt, _⟩
        · dsimp only [ClkMuxState.rstAPosN]
          simp only [hr, ↓reduceIte]
          left; refine ⟨hr, ?_⟩
          simpa [ClkMuxState.enAPos, hr] using chActive_on_neg hst hact
        · dsimp only [ClkMuxState.rstAPosN]
          simp only [hf, Bool.false_eq_true, ↓reduceIte, launch_false_preserves_w _ hv]
          right; exact ⟨hf, hf, hsync, hv, hpt, fun h => by cases h⟩
      · have heb : s₁.enB = true := by rcases hb with ⟨_, hdr⟩ | ⟨_, heb, _⟩; exact hdr.1; exact heb
        have hena' : (if s₁.rstAPosN hst then s₁.enAPos hst else false) = false := by
          simp [ClkMuxState.enAPos, ha.2.1 ⟨stages - 1, by omega⟩]
        rw [hena', selBIn_of_ns (by rfl), selAIn_of_enB (by exact heb)]
        right
        rcases ha with ⟨_, hsync, hv, hsub⟩
        exact ⟨⟨rfl, hsync, BoolWire.launch_val _ _, by
          rw [launch_false_preserves_w s₁.aWire hv]; exact hsub⟩, chDrainOrReset_launch_false hb⟩
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hena' : (if s₁.rstAPosN hst then s₁.enAPos hst else false) = false := by
          simp [ClkMuxState.enAPos, ha.2.1 ⟨stages - 1, by omega⟩]
        rw [hena', selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by rfl) (by exact ha.2.1 ⟨stages - 1, by omega⟩)]
        rcases ha with ⟨_, hsync, hv, hsub⟩
        exact Or.inl ⟨⟨rfl, hsync, BoolWire.launch_val _ _, by
          rw [launch_false_preserves_w s₁.aWire hv]; exact hsub⟩, chActiveOrReset_launch_srst hb⟩
      · rcases ha with ⟨hr, hea, hav, hat, haf, hmono⟩ | ⟨hf, _, _, hsync, hv, hpt, _⟩
        · cases hlast : s₁.enAPos hst with
          | true =>
            have hrp : s₁.rstAPosN hst = true := hr
            simp only [hrp, ↓reduceIte]
            rw [selAIn_of_sel (by rfl), selBIn_of_enA (by rfl)]
            exact Or.inr ⟨chOff_launch_false hb, Or.inl ⟨hr, launch_false_preserves_draining ⟨rfl, hav, hat, haf, hmono⟩⟩⟩
          | false =>
            have hena' : (if s₁.rstAPosN hst then false else false) = false := by cases s₁.rstAPosN hst <;> rfl
            rw [hena']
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
            rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by rfl) (by exact hlast)]
            refine Or.inl ⟨⟨rfl, hall, BoolWire.launch_val _ _, Or.inl ⟨hr, ?_⟩⟩, chOff_to_chActiveOrReset hb⟩
            rw [launch_false_preserves_w s₁.aWire hav]; exact hnone
        · have hfp : s₁.rstAPosN hst = false := hf
          simp only [hfp, Bool.false_eq_true, ↓reduceIte]
          have hlast : s₁.enAPos hst = false := hsync ⟨stages - 1, by omega⟩
          rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by rfl) (by exact hlast)]
          refine Or.inl ⟨⟨rfl, hsync, BoolWire.launch_val _ _, Or.inr ⟨hf, ?_⟩⟩, chOff_to_chActiveOrReset hb⟩
          rw [launch_false_preserves_w s₁.aWire hv]; exact hpt
  | negB hclk =>
    dsimp only [updateWires]
    refine ⟨hriA, hriB, BoolWire.launch_val _ _, BoolWire.launch_val _ _, ?_⟩
    cases hs : s₁.sel
    · simp only [hs, ↓reduceIte] at hph ⊢
      rcases hph with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · have henb' : (if s₁.rstBPosN hst then s₁.enBPos hst else false) = false := by
          simp [ClkMuxState.enBPos, hb.2.1 ⟨stages - 1, by omega⟩]
        rw [henb', selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by rfl) (by exact hb.2.1 ⟨stages - 1, by omega⟩)]
        rcases hb with ⟨_, hsync, hv, hsub⟩
        exact Or.inl ⟨⟨rfl, hsync, BoolWire.launch_val _ _, by
          rw [launch_false_preserves_w s₁.bWire hv]; exact hsub⟩, chActiveOrReset_launch_srst ha⟩
      · rcases hb with ⟨hr, heb, hbv, hbt, hbf, hmono⟩ | ⟨hf, _, _, hsync, hv, hpt, _⟩
        · cases hlast : s₁.enBPos hst with
          | true =>
            have hrp : s₁.rstBPosN hst = true := hr
            simp only [hrp, ↓reduceIte]
            rw [selBIn_of_ns (by rfl), selAIn_of_enB (by rfl)]
            exact Or.inr ⟨chOff_launch_false ha, Or.inl ⟨hr, launch_false_preserves_draining ⟨rfl, hbv, hbt, hbf, hmono⟩⟩⟩
          | false =>
            have henb' : (if s₁.rstBPosN hst then false else false) = false := by cases s₁.rstBPosN hst <;> rfl
            rw [henb']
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
            rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by rfl) (by exact hlast)]
            refine Or.inl ⟨⟨rfl, hall, BoolWire.launch_val _ _, Or.inl ⟨hr, ?_⟩⟩, chOff_to_chActiveOrReset ha⟩
            rw [launch_false_preserves_w s₁.bWire hbv]; exact hnone
        · have hfp : s₁.rstBPosN hst = false := hf
          simp only [hfp, Bool.false_eq_true, ↓reduceIte]
          have hlast : s₁.enBPos hst = false := hsync ⟨stages - 1, by omega⟩
          rw [selBIn_of_ns (by rfl), selAIn_of_idle (by rfl) (by rfl) (by exact hlast)]
          refine Or.inl ⟨⟨rfl, hsync, BoolWire.launch_val _ _, Or.inr ⟨hf, ?_⟩⟩, chOff_to_chActiveOrReset ha⟩
          rw [launch_false_preserves_w s₁.bWire hv]; exact hpt
    · simp only [hs, Bool.true_eq_false, ↓reduceIte] at hph ⊢
      rcases hph with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [selAIn_of_sel (by rfl), selBIn_of_idle (by rfl) (by exact ha.1) (by exact ha.2.1 ⟨stages - 1, by omega⟩)]
        left; refine ⟨chOff_launch_false ha, ?_⟩
        rcases hb with ⟨hr, hact⟩ | ⟨hf, _, hsync, hv, hpt, _⟩
        · dsimp only [ClkMuxState.rstBPosN]
          simp only [hr, ↓reduceIte]
          left; refine ⟨hr, ?_⟩
          simpa [ClkMuxState.enBPos, hr] using chActive_on_neg hst hact
        · dsimp only [ClkMuxState.rstBPosN]
          simp only [hf, Bool.false_eq_true, ↓reduceIte, launch_false_preserves_w _ hv]
          right; exact ⟨hf, hf, hsync, hv, hpt, fun h => by cases h⟩
      · have hea : s₁.enA = true := by rcases ha with ⟨_, hdr⟩ | ⟨_, hea, _⟩; exact hdr.1; exact hea
        have henb' : (if s₁.rstBPosN hst then s₁.enBPos hst else false) = false := by
          simp [ClkMuxState.enBPos, hb.2.1 ⟨stages - 1, by omega⟩]
        rw [henb', selAIn_of_sel (by rfl), selBIn_of_enA (by exact hea)]
        right
        rcases hb with ⟨_, hsync, hv, hsub⟩
        exact ⟨⟨rfl, hsync, BoolWire.launch_val _ _, by
          rw [launch_false_preserves_w s₁.bWire hv]; exact hsub⟩, chDrainOrReset_launch_false ha⟩

/-- Flagship Mutual Exclusion Theorem: across arbitrary async `clk_a`/`clk_b` ticks
    and unilateral resets, `enA` and `enB` are NEVER simultaneously `true`. -/
theorem clk_mux_mutual_exclusion {stages : Nat} (hst : stages ≥ 2)
    (s : ClkMuxState stages) (hinv : ClkMuxInv hst s) :
    ¬ (s.enA = true ∧ s.enB = true) := by
  rintro ⟨ha, hb⟩
  have hph := hinv.2.2.2.2
  cases hs : s.sel with
  | false =>
    simp only [hs, ↓reduceIte] at hph
    rcases hph with ⟨hb0, _⟩ | ⟨ha0, _⟩
    · rw [hb] at hb0; cases hb0.1
    · rw [ha] at ha0; cases ha0.1
  | true =>
    simp only [hs] at hph
    rcases hph with ⟨ha0, _⟩ | ⟨hb0, _⟩
    · rw [ha] at ha0; cases ha0.1
    · rw [hb] at hb0; cases hb0.1

theorem clk_mux_reset_safe {stages : Nat} (hst : stages ≥ 2)
    (s : ClkMuxState stages) (hinv : ClkMuxInv hst s) :
    (s.rstAPosN hst = false → (∀ k : Fin stages, s.aSync k = false) ∧ s.aWire.val = false) ∧
    (s.rstBPosN hst = false → (∀ k : Fin stages, s.bSync k = false) ∧ s.bWire.val = false) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have hph := hinv.2.2.2.2
    cases hs : s.sel <;> simp only [hs, ↓reduceIte] at hph
    · rcases hph with ⟨_, ha⟩ | ⟨ha, _⟩
      · rcases ha with ⟨ht, _⟩ | ⟨_, _, hsync, _⟩
        · unfold ClkMuxState.rstAPosN at h; rw [h] at ht; cases ht
        · exact hsync
      · exact ha.2.1
    · rcases hph with ⟨ha, _⟩ | ⟨_, ha⟩
      · exact ha.2.1
      · rcases ha with ⟨ht, _⟩ | ⟨_, _, _, hsync, _⟩
        · unfold ClkMuxState.rstAPosN at h; rw [h] at ht; cases ht
        · exact hsync
  · rw [hinv.2.2.1]; simp [ClkMuxState.selAIn, h]
  · have hph := hinv.2.2.2.2
    cases hs : s.sel <;> simp only [hs, ↓reduceIte] at hph
    · rcases hph with ⟨hb, _⟩ | ⟨_, hb⟩
      · exact hb.2.1
      · rcases hb with ⟨ht, _⟩ | ⟨_, _, _, hsync, _⟩
        · unfold ClkMuxState.rstBPosN at h; rw [h] at ht; cases ht
        · exact hsync
    · rcases hph with ⟨_, hb⟩ | ⟨hb, _⟩
      · rcases hb with ⟨ht, _⟩ | ⟨_, _, hsync, _⟩
        · unfold ClkMuxState.rstBPosN at h; rw [h] at ht; cases ht
        · exact hsync
      · exact hb.2.1
  · rw [hinv.2.2.2.1]; simp [ClkMuxState.selBIn, h]

/-- Unconditional Glitch-Free Clock-Out Theorem (`ASYNC_RST_GATE = 0`, ZERO exclusions):
    1) `clkOut` NEVER combines both clocks simultaneously (`!(enA && enB)`).
    2) Any change to `enA` across ANY event (including `.rstA`, `.rstB`, `.rstBoth`)
       occurs ONLY on `negedge clkA` (`clkA: true -> false`), and any change to `enB`
       occurs ONLY on `negedge clkB` (`clkB: true -> false`), keeping `clkOut = 0`
       at every enable transition (zero runt clock glitches). -/
theorem clk_mux_glitch_free_clk_out {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (ev : ClkMuxEvent)
    (hinv : ClkMuxInv hst s₁) (hstep : ClkMuxStep hst s₁ ev s₂) :
    ¬ (s₂.enA = true ∧ s₂.enB = true) ∧
    (s₂.enA ≠ s₁.enA → ev = .negA ∧ s₁.clkA = true ∧ s₂.clkA = false) ∧
    (s₂.enB ≠ s₁.enB → ev = .negB ∧ s₁.clkB = true ∧ s₂.clkB = false) := by
  have hinv2 := clk_mux_inv_preserved hst s₁ s₂ ev hinv hstep
  refine ⟨clk_mux_mutual_exclusion hst s₂ hinv2, fun hca => ?_, fun hcb => ?_⟩
  · cases hstep with
    | negA hclk => exact ⟨rfl, hclk, rfl⟩
    | flipSel => cases hca rfl
    | posA => cases hca rfl
    | posB => cases hca rfl
    | negB => cases hca rfl
    | rstA => cases hca rfl
    | rstB => cases hca rfl
    | rstBoth => cases hca rfl
    | relA => cases hca rfl
    | relB => cases hca rfl
  · cases hstep with
    | negB hclk => exact ⟨rfl, hclk, rfl⟩
    | flipSel => cases hcb rfl
    | posA => cases hcb rfl
    | negA => cases hcb rfl
    | posB => cases hcb rfl
    | rstA => cases hcb rfl
    | rstB => cases hcb rfl
    | rstBoth => cases hcb rfl
    | relA => cases hcb rfl
    | relB => cases hcb rfl

/-- Unconditional Unilateral Reset Safety Theorem (ZERO `h_clean` precondition):
    Asserting `.rstA` immediately clears `rstAN`, `rstAPosN`, `aSync`/`enAPos` while keeping
    `bSync`/`enB` untouched and clearing `enA` cleanly on the very next `.negA` (symmetric for `.rstB`). -/
theorem clk_mux_unilateral_reset_safe {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (hinv : ClkMuxInv hst s₁) :
    (ClkMuxStep hst s₁ .rstA s₂ →
      ClkMuxInv hst s₂ ∧ s₂.rstAN = false ∧ s₂.rstAPosN hst = false ∧
      s₂.enAPos hst = false ∧ s₂.bSync = s₁.bSync ∧ s₂.enB = s₁.enB ∧
      ¬ (s₂.enA = true ∧ s₂.enB = true) ∧
      (∀ s₃, ClkMuxStep hst s₂ .negA s₃ → s₃.enA = false)) ∧
    (ClkMuxStep hst s₁ .rstB s₂ →
      ClkMuxInv hst s₂ ∧ s₂.rstBN = false ∧ s₂.rstBPosN hst = false ∧
      s₂.enBPos hst = false ∧ s₂.aSync = s₁.aSync ∧ s₂.enA = s₁.enA ∧
      ¬ (s₂.enA = true ∧ s₂.enB = true) ∧
      (∀ s₃, ClkMuxStep hst s₂ .negB s₃ → s₃.enB = false)) := by
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · have hinv2 := clk_mux_inv_preserved hst s₁ s₂ .rstA hinv ha
    cases ha
    refine ⟨hinv2, rfl, rfl, rfl, rfl, rfl, clk_mux_mutual_exclusion hst _ hinv2, fun s₃ hneg => ?_⟩
    cases hneg
    simp [ClkMuxState.rstAPosN, ResetSyncState.srstN, ResetSyncState.initAsserted, updateWires]
  · have hinv2 := clk_mux_inv_preserved hst s₁ s₂ .rstB hinv hb
    cases hb
    refine ⟨hinv2, rfl, rfl, rfl, rfl, rfl, clk_mux_mutual_exclusion hst _ hinv2, fun s₃ hneg => ?_⟩
    cases hneg
    simp [ClkMuxState.rstBPosN, ResetSyncState.srstN, ResetSyncState.initAsserted, updateWires]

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

theorem clk_mux_safe_switch_from_b_to_a {stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ClkMuxState stages) (hinv : ClkMuxInv hst s₁)
    (hstep : ClkMuxStep hst s₁ (.flipSel false) s₂)
    (hb : s₁.enB = true) :
    ClkMuxInv hst s₂ ∧ s₂.enB = true ∧ s₂.enA = false := by
  have hnb := clk_mux_mutual_exclusion hst s₁ hinv
  have hna_f : s₁.enA = false := by
    cases ha : s₁.enA with
    | false => rfl
    | true => exact absurd ⟨ha, hb⟩ hnb
  have h2 := clk_mux_inv_preserved hst s₁ s₂ (.flipSel false) hinv hstep
  cases hstep
  exact ⟨h2, hb, by simp [updateWires, hna_f]⟩

end CDCForge
