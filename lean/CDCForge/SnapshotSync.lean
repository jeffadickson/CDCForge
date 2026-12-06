/-
  CDCForge.SnapshotSync — Autonomous Telemetry Snapshot Synchronizer
  (`rtl/cdcforge_snapshot_sync.sv` and `contracts/cdcforge_snapshot_sync.vfc`).

  Covers ALL data widths `dw` and synchronizer depths `stages >= 2` by composing
  directly with `CDCForge.McpReg` (autonomous closed-loop `src_valid = true`).

  Proves:
  - Inductive invariant preservation under arbitrary dual-clock interleavings
  - Monotonic `dst_valid` latch (once first snapshot arrives, stays valid until reset)
  - Zero bit-tearing (`dst_data` is ALWAYS an atomic single-cycle word from `src_log`,
    never a bitwise tear across two source updates)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.McpReg

namespace CDCForge

structure SnapshotState (dw stages : Nat) where
  mcp       : McpRegState dw stages
  snapValid : Bool

def SnapshotState.dstValid {dw stages : Nat} (s : SnapshotState dw stages) : Bool :=
  s.snapValid

def SnapshotState.dstUpdated {dw stages : Nat} (s : SnapshotState dw stages) : Bool :=
  s.mcp.dstValid

def SnapshotState.dstData {dw stages : Nat} (s : SnapshotState dw stages) : BitVec dw :=
  s.mcp.dstData

def SnapshotState.init (dw stages : Nat) (initHold : BitVec dw := 0#dw)
    (srcRst dstRst : Bool := true) : SnapshotState dw stages :=
  { mcp := McpRegState.init dw stages initHold srcRst dstRst
  , snapValid := false }

inductive SnapshotEvent (dw : Nat) where
  | srcTick (srcData : BitVec dw)
  | dstTick
  | bothTick (srcData : BitVec dw)
  | rstBoth (initHold : BitVec dw)
  deriving DecidableEq, Repr

inductive SnapshotStep {dw stages : Nat} (hst : stages ≥ 2) :
    SnapshotState dw stages → SnapshotEvent dw → SnapshotState dw stages → Prop where
  | srcTick (s : SnapshotState dw stages) (srcData : BitVec dw) (qAck0 : Bool)
      (h_rst : s.mcp.srcRstN = true)
      (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.srcTick srcData)
        { s with mcp := mcpSrcUpdate hst s.mcp true srcData qAck0 }
  | dstTick (s : SnapshotState dw stages) (qReq0 : Bool)
      (h_rst : s.mcp.dstRstN = true)
      (h_req : s.mcp.reqWire.sample qReq0) :
      SnapshotStep hst s .dstTick
        { mcp := mcpDstUpdate hst s.mcp qReq0
        , snapValid := s.snapValid || (mcpDstUpdate hst s.mcp qReq0).dstValid }
  | bothTick (s : SnapshotState dw stages) (srcData : BitVec dw) (qReq0 qAck0 : Bool)
      (h_srst : s.mcp.srcRstN = true) (h_drst : s.mcp.dstRstN = true)
      (h_req : s.mcp.reqWire.sample qReq0) (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.bothTick srcData)
        { mcp := mcpBothUpdate hst s.mcp true srcData qReq0 qAck0
        , snapValid := s.snapValid || (mcpBothUpdate hst s.mcp true srcData qReq0 qAck0).dstValid }
  | rstBoth (s : SnapshotState dw stages) (initHold : BitVec dw) :
      SnapshotStep hst s (.rstBoth initHold) (SnapshotState.init dw stages initHold true true)

structure SnapshotInv {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Prop where
  mcp_inv : McpRegInv hst s.mcp
  valid_iff : s.snapValid = true ↔ 0 < s.mcp.dstCnt
  data_coherent : s.snapValid = true → s.mcp.dstLog.getLast? = some s.mcp.dstData

theorem snapshot_inv_init (dw stages : Nat) (hst : stages ≥ 2)
    (initHold : BitVec dw := 0#dw) (srcRst dstRst : Bool := true) :
    SnapshotInv hst (SnapshotState.init dw stages initHold srcRst dstRst) :=
  { mcp_inv := mcp_reg_inv_init dw stages hst initHold srcRst dstRst
  , valid_iff := by simp [SnapshotState.init, McpRegState.init]
  , data_coherent := fun h => by simp [SnapshotState.init] at h }

private theorem getLast?_append_eq_left {α : Type} {xs : List α} {x : α} :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => simp
  | cons _ ys ih =>
    cases ys with
    | nil => simp
    | cons _ _ => simpa [List.cons_append] using ih

theorem snapshot_inv_preserved {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SnapshotState dw stages) (ev : SnapshotEvent dw)
    (hinv : SnapshotInv hst s₁) (hstep : SnapshotStep hst s₁ ev s₂) :
    SnapshotInv hst s₂ := by
  cases hstep with
  | srcTick srcData qAck0 h_rst h_ack =>
    have hm : McpRegInv hst (mcpSrcUpdate hst s₁.mcp true srcData qAck0) :=
      mcp_reg_inv_preserved hst s₁.mcp _ (.srcTick, true, srcData) hinv.mcp_inv
        (McpRegStep.srcTick s₁.mcp true srcData qAck0 h_rst h_ack)
    refine { mcp_inv := hm, valid_iff := ?_, data_coherent := ?_ }
    · simpa [mcpSrcUpdate] using hinv.valid_iff
    · simpa [mcpSrcUpdate] using hinv.data_coherent
  | dstTick qReq0 h_rst h_req =>
    have hm : McpRegInv hst (mcpDstUpdate hst s₁.mcp qReq0) :=
      mcp_reg_inv_preserved hst s₁.mcp _ (.dstTick, false, 0#dw) hinv.mcp_inv
        (McpRegStep.dstTick s₁.mcp qReq0 h_rst h_req)
    refine { mcp_inv := hm, valid_iff := ?_, data_coherent := ?_ }
    · dsimp [mcpDstUpdate]
      by_cases hl : s₁.mcp.dstLoad hst = true
      · simp only [hl, Bool.or_true, true_iff, ↓reduceIte]
        have hlt := hinv.mcp_inv.dr_le
        have : s₁.mcp.dstCnt < s₁.mcp.reqCnt ⟨stages - 1, by omega⟩ := by
          by_cases he : s₁.mcp.dstCnt = s₁.mcp.reqCnt ⟨stages - 1, by omega⟩
          · exfalso
            have h0 : s₁.mcp.dstLoad hst = false := by
              unfold McpRegState.dstLoad McpRegState.dstReqSync
              rw [hinv.mcp_inv.rs ⟨stages - 1, by omega⟩, hinv.mcp_inv.dtog, he]
              simp
            rw [hl] at h0; cases h0
          · omega
        omega
      · have hlf : s₁.mcp.dstLoad hst = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.or_false]
        exact hinv.valid_iff
    · dsimp [mcpDstUpdate]
      intro h_or
      by_cases hl : s₁.mcp.dstLoad hst = true
      · simp only [hl, ↓reduceIte]
        exact getLast?_append_eq_left
      · have hlf : s₁.mcp.dstLoad hst = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.or_false] at h_or ⊢
        exact hinv.data_coherent h_or
  | bothTick srcData qReq0 qAck0 h_srst h_drst h_req h_ack =>
    have hm : McpRegInv hst (mcpBothUpdate hst s₁.mcp true srcData qReq0 qAck0) :=
      mcp_reg_inv_preserved hst s₁.mcp _ (.bothTick, true, srcData) hinv.mcp_inv
        (McpRegStep.bothTick s₁.mcp true srcData qReq0 qAck0 h_srst h_drst h_req h_ack)
    refine { mcp_inv := hm, valid_iff := ?_, data_coherent := ?_ }
    · dsimp [mcpBothUpdate]
      by_cases hl : s₁.mcp.dstLoad hst = true
      · simp only [hl, Bool.or_true, true_iff, ↓reduceIte]
        have hlt := hinv.mcp_inv.dr_le
        have : s₁.mcp.dstCnt < s₁.mcp.reqCnt ⟨stages - 1, by omega⟩ := by
          by_cases he : s₁.mcp.dstCnt = s₁.mcp.reqCnt ⟨stages - 1, by omega⟩
          · exfalso
            have h0 : s₁.mcp.dstLoad hst = false := by
              unfold McpRegState.dstLoad McpRegState.dstReqSync
              rw [hinv.mcp_inv.rs ⟨stages - 1, by omega⟩, hinv.mcp_inv.dtog, he]
              simp
            rw [hl] at h0; cases h0
          · omega
        omega
      · have hlf : s₁.mcp.dstLoad hst = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.or_false]
        exact hinv.valid_iff
    · dsimp [mcpBothUpdate]
      intro h_or
      by_cases hl : s₁.mcp.dstLoad hst = true
      · simp only [hl, ↓reduceIte]
        exact getLast?_append_eq_left
      · have hlf : s₁.mcp.dstLoad hst = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.or_false] at h_or ⊢
        exact hinv.data_coherent h_or
  | rstBoth initHold =>
    exact snapshot_inv_init dw stages hst initHold true true

/-- Monotonic Valid Theorem: across all non-reset ticks (`srcTick`, `dstTick`, `bothTick`),
    once `dstValid` becomes `true`, it remains `true`. -/
theorem snapshot_valid_monotonic {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SnapshotState dw stages) (ev : SnapshotEvent dw)
    (h_no_rst : ∀ initHold, ev ≠ .rstBoth initHold)
    (hstep : SnapshotStep hst s₁ ev s₂)
    (hv : s₁.dstValid = true) :
    s₂.dstValid = true := by
  cases hstep with
  | srcTick => exact hv
  | dstTick => simp [SnapshotState.dstValid] at hv ⊢; exact Or.inl hv
  | bothTick => simp [SnapshotState.dstValid] at hv ⊢; exact Or.inl hv
  | rstBoth initHold => exact absurd rfl (h_no_rst initHold)

private theorem list_getLast?_mem {α : Type} (xs : List α) (a : α)
    (h : xs.getLast? = some a) : a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h; simp [h]
    | cons y ys =>
      have : (y :: ys).getLast? = some a := by simpa [List.getLast?_cons_cons] using h
      exact List.mem_cons_of_mem x (ih this)

/-- Flagship Coherence / No-Bit-Tearing Theorem: whenever `dstValid = true`, `dstData`
    equals the last delivered word AND appears as a whole atomic word in `srcLog`
    (zero bitwise tearing across clock boundaries), while `holdReg` is guaranteed
    quiescent during every destination capture (`hold_reg_stable_when_busy`). -/
theorem snapshot_no_bit_tearing {dw stages : Nat} (hst : stages ≥ 2)
    (s : SnapshotState dw stages) (hinv : SnapshotInv hst s)
    (hv : s.dstValid = true) :
    s.mcp.dstLog.getLast? = some s.dstData ∧
    s.dstData ∈ s.mcp.srcLog := by
  have hlast := hinv.data_coherent hv
  refine ⟨hlast, ?_⟩
  rw [hinv.mcp_inv.stream_eq]
  exact List.mem_append_left _ (list_getLast?_mem s.mcp.dstLog s.dstData hlast)

end CDCForge
