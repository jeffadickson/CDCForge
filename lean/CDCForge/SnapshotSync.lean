/-
  CDCForge.SnapshotSync — Autonomous Telemetry Snapshot Synchronizer
  (`rtl/cdcforge_snapshot_sync.sv`, `contracts/cdcforge_snapshot_sync.vfc`, and
   `contracts/cdcforge_snapshot_sync_coord.vfc`).

  Covers ALL data widths `dw`, synchronizer depths `stages >= 2`, and BOTH reset
  modes (`coordRst = false` and `coordRst = true` via `CDCForge.DualResetSync`).

  Proves:
  - Inductive invariant preservation under arbitrary dual-clock interleavings AND
    multi-cycle coordinated unilateral reset / asymmetric release (`src_rst_busy_i`,
    `dst_rst_busy_i`, `int_src_rst_n`, `int_dst_rst_n`)
  - Immediate cycle-0 coherent `dst_valid` (`(dstValidReg || dstUpdated) && ...`)
  - Monotonic `dst_valid` latch while out of reset/busy
  - Zero bit-tearing (`dst_data` is ALWAYS an atomic single-cycle word from `src_log`,
    never a bitwise tear across two source updates)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.McpReg
import CDCForge.DualResetSync

namespace CDCForge

structure SnapshotState (dw stages : Nat) where
  coordRst    : Bool
  drst        : DualResetState stages
  mcp         : McpRegState dw stages
  dstValidReg : Bool

def SnapshotState.srcRstBusy {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Bool :=
  if s.coordRst then s.drst.srcRstBusy hst else false

def SnapshotState.dstRstBusy {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Bool :=
  if s.coordRst then s.drst.dstRstBusy hst else false

def SnapshotState.mcpSrcValid {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Bool :=
  !(s.coordRst && s.srcRstBusy hst)

/-- Matches `rtl/cdcforge_snapshot_sync.sv`:
    `assign dst_updated = dst_updated_i && int_dst_rst_n && !(COORD_RST && dst_rst_busy_i);` -/
def SnapshotState.dstUpdated {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Bool :=
  s.mcp.dstValid && s.mcp.dstRstN && !(s.coordRst && s.dstRstBusy hst)

/-- Matches `rtl/cdcforge_snapshot_sync.sv`:
    `assign dst_valid = (dst_valid_reg || dst_updated) && int_dst_rst_n && !(COORD_RST && dst_rst_busy_i);`
    Zero 1-cycle gap on first capture edge and reset/busy-safe under COORD_RST. -/
def SnapshotState.dstValid {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Bool :=
  (s.dstValidReg || s.dstUpdated hst) && s.mcp.dstRstN && !(s.coordRst && s.dstRstBusy hst)

def SnapshotState.dstData {dw stages : Nat} (s : SnapshotState dw stages) : BitVec dw :=
  s.mcp.dstData

def SnapshotState.init (dw stages : Nat) (initHold : BitVec dw := 0#dw)
    (srcRst dstRst : Bool := true) : SnapshotState dw stages :=
  { coordRst    := false
  , drst        := DualResetState.initAsserted stages
  , mcp         := McpRegState.init dw stages initHold srcRst dstRst
  , dstValidReg := false }

def SnapshotState.initCoordAsserted (dw stages : Nat) (initHold : BitVec dw := 0#dw) :
    SnapshotState dw stages :=
  { coordRst    := true
  , drst        := DualResetState.initAsserted stages
  , mcp         := McpRegState.init dw stages initHold false false
  , dstValidReg := false }

inductive SnapshotEvent (dw : Nat) where
  | srcTick (srcData : BitVec dw)
  | dstTick
  | bothTick (srcData : BitVec dw)
  | assertSrcRst (initHold : BitVec dw)
  | assertDstRst (initHold : BitVec dw)
  | deassertSrcRst
  | deassertDstRst
  | rstCoord (initHold : BitVec dw)
  deriving DecidableEq, Repr

private def resetMcpKeepStream {dw stages : Nat} (initHold : BitVec dw) : McpRegState dw stages :=
  McpRegState.init dw stages initHold false false

private def mcpQuiet {dw stages : Nat} (m : McpRegState dw stages) : Prop :=
  m.srcCnt = 0 ∧ m.dstCnt = 0 ∧ m.dstValid = false ∧
  m.srcReqTog = false ∧ m.dstAckTog = false ∧
  m.reqWire.val = false ∧ m.reqWire.pendingOld = none ∧
  m.ackWire.val = false ∧ m.ackWire.pendingOld = none ∧
  (∀ k : Fin stages, m.reqSync k = false ∧ m.reqCnt k = 0 ∧ m.ackSync k = false ∧ m.ackCnt k = 0) ∧
  m.srcLog = [] ∧ m.dstLog = []

inductive SnapshotStep {dw stages : Nat} (hst : stages ≥ 2) :
    SnapshotState dw stages → SnapshotEvent dw → SnapshotState dw stages → Prop where
  | srcTickDirect (s : SnapshotState dw stages) (srcData : BitVec dw) (qAck0 : Bool)
      (h_nc : s.coordRst = false)
      (h_rst : s.mcp.srcRstN = true)
      (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.srcTick srcData)
        { s with mcp := mcpSrcUpdate hst s.mcp true srcData qAck0 }
  | dstTickDirect (s : SnapshotState dw stages) (qReq0 : Bool)
      (h_nc : s.coordRst = false)
      (h_rst : s.mcp.dstRstN = true)
      (h_req : s.mcp.reqWire.sample qReq0) :
      SnapshotStep hst s .dstTick
        { s with
          mcp := mcpDstUpdate hst s.mcp qReq0
          dstValidReg := s.dstValidReg || s.mcp.dstValid }
  | bothTickDirect (s : SnapshotState dw stages) (srcData : BitVec dw) (qReq0 qAck0 : Bool)
      (h_nc : s.coordRst = false)
      (h_srst : s.mcp.srcRstN = true) (h_drst : s.mcp.dstRstN = true)
      (h_req : s.mcp.reqWire.sample qReq0) (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.bothTick srcData)
        { s with
          mcp := mcpBothUpdate hst s.mcp true srcData qReq0 qAck0
          dstValidReg := s.dstValidReg || s.mcp.dstValid }
  | srcTickCoord (s : SnapshotState dw stages) (drst' : DualResetState stages)
      (srcData : BitVec dw) (qAck0 : Bool)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .srcTick drst')
      (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.srcTick srcData)
        (if s.drst.srcSrstN hst then
           { s with
             drst := drst'
             mcp  := mcpSrcUpdate hst s.mcp (!(s.drst.srcRstBusy hst)) srcData qAck0 }
         else
           { s with
             drst := drst'
             mcp  := { s.mcp with srcRstN := drst'.srcSrstN hst } })
  | dstTickCoord (s : SnapshotState dw stages) (drst' : DualResetState stages)
      (qReq0 : Bool)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .dstTick drst')
      (h_req : s.mcp.reqWire.sample qReq0) :
      SnapshotStep hst s .dstTick
        (let busBusy := s.drst.dstRstBusy hst
         if s.drst.dstSrstN hst then
           { s with
             drst := drst'
             mcp  := mcpDstUpdate hst s.mcp qReq0
             dstValidReg := if busBusy then false else (s.dstValidReg || (s.mcp.dstValid && !busBusy)) }
         else
           { s with
             drst := drst'
             mcp  := { s.mcp with dstRstN := drst'.dstSrstN hst }
             dstValidReg := false })
  | bothTickCoord (s : SnapshotState dw stages) (drst' : DualResetState stages)
      (srcData : BitVec dw) (qReq0 qAck0 : Bool)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .bothTick drst')
      (h_req : s.mcp.reqWire.sample qReq0) (h_ack : s.mcp.ackWire.sample qAck0) :
      SnapshotStep hst s (.bothTick srcData)
        (let sBusy := s.drst.srcRstBusy hst
         let dBusy := s.drst.dstRstBusy hst
         if s.drst.srcSrstN hst && s.drst.dstSrstN hst then
           { s with
             drst := drst'
             mcp  := mcpBothUpdate hst s.mcp (!sBusy) srcData qReq0 qAck0
             dstValidReg := if dBusy then false else (s.dstValidReg || (s.mcp.dstValid && !dBusy)) }
         else
           { s with
             drst := drst'
             mcp  := { s.mcp with srcRstN := drst'.srcSrstN hst, dstRstN := drst'.dstSrstN hst }
             dstValidReg := false })
  | assertSrcRst (s : SnapshotState dw stages) (drst' : DualResetState stages) (initHold : BitVec dw)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .assertSrc drst') :
      SnapshotStep hst s (.assertSrcRst initHold)
        { coordRst := true, drst := drst', mcp := resetMcpKeepStream initHold, dstValidReg := false }
  | assertDstRst (s : SnapshotState dw stages) (drst' : DualResetState stages) (initHold : BitVec dw)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .assertDst drst') :
      SnapshotStep hst s (.assertDstRst initHold)
        { coordRst := true, drst := drst', mcp := resetMcpKeepStream initHold, dstValidReg := false }
  | deassertSrcRst (s : SnapshotState dw stages) (drst' : DualResetState stages)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .deassertSrc drst') :
      SnapshotStep hst s .deassertSrcRst
        (if drst'.combArstN then
           { s with drst := drst' }
         else
           { s with drst := drst', mcp := resetMcpKeepStream 0#dw, dstValidReg := false })
  | deassertDstRst (s : SnapshotState dw stages) (drst' : DualResetState stages)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .deassertDst drst') :
      SnapshotStep hst s .deassertDstRst
        (if drst'.combArstN then
           { s with drst := drst' }
         else
           { s with drst := drst', mcp := resetMcpKeepStream 0#dw, dstValidReg := false })
  | rstCoord (s : SnapshotState dw stages) (initHold : BitVec dw)
      (h_nc : s.coordRst = false) :
      SnapshotStep hst s (.rstCoord initHold) (SnapshotState.init dw stages initHold true true)

structure SnapshotInv {dw stages : Nat} (hst : stages ≥ 2) (s : SnapshotState dw stages) : Prop where
  mcp_inv : McpRegInv hst s.mcp
  drst_inv : DualResetInv hst s.drst
  reg_le_cnt : s.dstValidReg = true → 0 < s.mcp.dstCnt
  reg_coherent : s.dstValidReg = true → s.mcp.dstLog.getLast? = some s.mcp.dstData
  coord_src_eq : s.coordRst = true → s.mcp.srcRstN = s.drst.srcSrstN hst
  coord_dst_eq : s.coordRst = true → s.mcp.dstRstN = s.drst.dstSrstN hst
  coord_busy_quiet : s.coordRst = true →
    (s.drst.srcSrstN hst = false ∨ s.drst.dstSrstN hst = false) →
    mcpQuiet s.mcp ∧ s.dstValidReg = false
  coord_reg_quiet_when_busy : s.coordRst = true → s.drst.dstRstBusy hst = true → s.dstValidReg = false
  s2d_prefix_settled : s.coordRst = true →
    ∀ i j : Fin stages, i.val ≤ j.val → s.drst.src2dstSync j = true →
      s.drst.src2dstSync i = true ∧ s.drst.src2dstWire.pendingOld = none

theorem snapshot_inv_init (dw stages : Nat) (hst : stages ≥ 2)
    (initHold : BitVec dw := 0#dw) (srcRst dstRst : Bool := true) :
    SnapshotInv hst (SnapshotState.init dw stages initHold srcRst dstRst) :=
  { mcp_inv := mcp_reg_inv_init dw stages hst initHold srcRst dstRst
  , drst_inv := dual_reset_inv_init stages hst
  , reg_le_cnt := fun h => by simp [SnapshotState.init] at h
  , reg_coherent := fun h => by simp [SnapshotState.init] at h
  , coord_src_eq := (fun h => by cases h)
  , coord_dst_eq := (fun h => by cases h)
  , coord_busy_quiet := (fun h => by cases h)
  , coord_reg_quiet_when_busy := (fun h => by cases h)
  , s2d_prefix_settled := (fun h => by cases h) }

theorem snapshot_inv_init_coord (dw stages : Nat) (hst : stages ≥ 2) (initHold : BitVec dw := 0#dw) :
    SnapshotInv hst (SnapshotState.initCoordAsserted dw stages initHold) :=
  { mcp_inv := mcp_reg_inv_init dw stages hst initHold false false
  , drst_inv := dual_reset_inv_init stages hst
  , reg_le_cnt := fun h => by simp [SnapshotState.initCoordAsserted] at h
  , reg_coherent := fun h => by simp [SnapshotState.initCoordAsserted] at h
  , coord_src_eq := fun _ => rfl
  , coord_dst_eq := fun _ => rfl
  , coord_busy_quiet := fun _ _ =>
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => ⟨rfl, rfl, rfl, rfl⟩), rfl, rfl⟩, rfl⟩
  , coord_reg_quiet_when_busy := fun _ _ => rfl
  , s2d_prefix_settled := fun _ _ _ _ h => by simp [SnapshotState.initCoordAsserted, DualResetState.initAsserted] at h }

private theorem getLast?_append_eq_left {α : Type} {xs : List α} {x : α} :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => simp
  | cons _ ys ih =>
    cases ys with
    | nil => simp
    | cons _ _ => simpa [List.cons_append] using ih

private theorem mcpQuiet_inv {dw stages : Nat} (hst : stages ≥ 2)
    {m : McpRegState dw stages} (hq : mcpQuiet m) (sr dr : Bool) :
    McpRegInv hst { m with srcRstN := sr, dstRstN := dr } := by
  rcases hq with ⟨hsc, hdc, hdv, hstog, hdtog, hrw_v, hrw_p, haw_v, haw_p, hchains, hsl, hdl⟩
  refine
    { stog := by simp [hstog, hsc, parityBit]
    , rs := fun i => by simp [(hchains i).1, (hchains i).2.1, parityBit]
    , dtog := by simp [hdtog, hdc, parityBit]
    , as_eq := fun i => by simp [(hchains i).2.2.1, (hchains i).2.2.2, parityBit]
    , rwv := by simp [hrw_v, hstog]
    , rwp := fun _ h => by simp [hrw_p] at h
    , awv := by simp [haw_v, hdtog]
    , awp := fun _ h => by simp [haw_p] at h
    , amono := fun i j _ => by simp [(hchains i).2.2.2, (hchains j).2.2.2]
    , ad_le := by simp [(hchains ⟨0, by omega⟩).2.2.2, hdc]
    , dr_le := by simp [(hchains ⟨stages - 1, by omega⟩).2.1, hdc]
    , rmono := fun i j _ => by simp [(hchains i).2.1, (hchains j).2.1]
    , rs_le := by simp [(hchains ⟨0, by omega⟩).2.1, hsc]
    , sa_le := by simp [hsc, (hchains ⟨stages - 1, by omega⟩).2.2.2]
    , stream_eq := by simp [hsl, hdl, hsc, hdc]
    , dst_len := by simp [hdl, hdc]
    , valid_last := fun h => by simp [hdv] at h
    , srst := fun _ => ⟨hsc, (hchains ⟨stages - 1, by omega⟩).2.2.2⟩
    , drst := fun _ => ⟨(hchains ⟨stages - 1, by omega⟩).2.1, hdc, hdv⟩ }

private theorem mcpQuiet_src_false {dw stages : Nat} (hst : stages ≥ 2)
    {m : McpRegState dw stages} (hq : mcpQuiet m) (srcData : BitVec dw) {qAck0 : Bool}
    (ha : m.ackWire.sample qAck0) :
    mcpQuiet (mcpSrcUpdate hst m false srcData qAck0) := by
  rcases hq with ⟨hsc, hdc, hdv, hstog, hdtog, hrw_v, hrw_p, haw_v, haw_p, hchains, hsl, hdl⟩
  have hqa0 : qAck0 = false := by
    unfold BoolWire.sample BoolSample at ha
    rw [haw_p, Option.getD_none, haw_v] at ha
    exact boolSample_settled false qAck0 ha
  subst hqa0
  refine ⟨hsc, hdc, hdv, hstog, hdtog, ?_, ?_, ?_, ?_, fun i => ?_, hsl, hdl⟩
  · simp [mcpSrcUpdate, hrw_v, hstog, BoolWire.launch]
  · simp only [mcpSrcUpdate]
    unfold BoolWire.launch
    simp [hrw_v, hrw_p, hstog]
  · simp [mcpSrcUpdate, haw_v]
  · simp [mcpSrcUpdate]
  · by_cases hi0 : i.val = 0
    · simp [mcpSrcUpdate, shiftStage, hi0, resolveStage0Cnt, haw_v, hdc, (hchains i).1, (hchains i).2.1]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [mcpSrcUpdate, hchains]
      · simp [mcpSrcUpdate, hchains]
      · simp [mcpSrcUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.2.1]
      · simp [mcpSrcUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.2.2]

private theorem mcpQuiet_dst {dw stages : Nat} (hst : stages ≥ 2)
    {m : McpRegState dw stages} (hq : mcpQuiet m) {qReq0 : Bool}
    (hr : m.reqWire.sample qReq0) :
    mcpQuiet (mcpDstUpdate hst m qReq0) := by
  rcases hq with ⟨hsc, hdc, hdv, hstog, hdtog, hrw_v, hrw_p, haw_v, haw_p, hchains, hsl, hdl⟩
  have hqr0 : qReq0 = false := by
    unfold BoolWire.sample BoolSample at hr
    rw [hrw_p, Option.getD_none, hrw_v] at hr
    exact boolSample_settled false qReq0 hr
  subst hqr0
  have hld : m.dstLoad hst = false := by
    simp [McpRegState.dstLoad, McpRegState.dstReqSync, (hchains ⟨stages - 1, by omega⟩).1, hdtog]
  refine ⟨hsc, ?_, ?_, hstog, ?_, ?_, ?_, ?_, ?_, fun i => ?_, hsl, ?_⟩
  · simp [mcpDstUpdate, hld, hdc]
  · simp [mcpDstUpdate, hld]
  · simp [mcpDstUpdate, hld, hdtog]
  · simp [mcpDstUpdate, hrw_v]
  · simp [mcpDstUpdate]
  · simp [mcpDstUpdate, hld, haw_v, hdtog, BoolWire.launch]
  · simp only [mcpDstUpdate, hld]
    unfold BoolWire.launch
    simp [haw_v, haw_p, hdtog]
  · by_cases hi0 : i.val = 0
    · simp [mcpDstUpdate, shiftStage, hi0, resolveStage0Cnt, hrw_v, hsc, (hchains i).2.2.1, (hchains i).2.2.2]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [mcpDstUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).1]
      · simp [mcpDstUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.1]
      · simp [mcpDstUpdate, hchains]
      · simp [mcpDstUpdate, hchains]
  · simp [mcpDstUpdate, hld, hdl]

private theorem reset_step_src_mono {stages : Nat} (hst : stages ≥ 2)
    {r r' : ResetSyncState stages} (hi : ResetSyncInv r)
    (hs : ResetSyncStep hst r .dstTick r') (ht : r.srstN hst = true) :
    r'.srstN hst = true := by
  have har : r.arstN = true := by
    cases h : r.arstN with
    | false => have := async_assert_immediate hst r hi h; rw [ht] at this; cases this
    | true => rfl
  exact (monotonic_glitch_free_release hst r r' hi ht har hs).2

private theorem drst_src_tick_mono {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .srcTick d') (ht : d.srcSrstN hst = true) :
    d'.srcSrstN hst = true := by
  cases hdr with
  | srcTick _ _ h_src _ => exact reset_step_src_mono hst hi.src_inv h_src ht

private theorem drst_dst_tick_mono {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .dstTick d') (ht : d.dstSrstN hst = true) :
    d'.dstSrstN hst = true := by
  cases hdr with
  | dstTick _ _ h_dst _ => exact reset_step_src_mono hst hi.dst_inv h_dst ht

private theorem drst_both_tick_mono {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .bothTick d') :
    (d.srcSrstN hst = true → d'.srcSrstN hst = true) ∧
    (d.dstSrstN hst = true → d'.dstSrstN hst = true) := by
  cases hdr with
  | bothTick _ _ _ _ h_src h_dst _ _ =>
    exact ⟨reset_step_src_mono hst hi.src_inv h_src, reset_step_src_mono hst hi.dst_inv h_dst⟩

private theorem drst_srcSrst_false_implies_dstBusy {stages : Nat} (hst : stages ≥ 2)
    {d : DualResetState stages} (hi : DualResetInv hst d) (hf : d.srcSrstN hst = false) :
    d.dstRstBusy hst = true := by
  cases hb : d.dstRstBusy hst with
  | true => rfl
  | false => have hrel := (dst_not_busy_implies_both_released hst d hi hb).2; rw [hf] at hrel; cases hrel

private theorem drst_dstSrst_false_implies_srcBusy {stages : Nat} (hst : stages ≥ 2)
    {d : DualResetState stages} (hi : DualResetInv hst d) (hf : d.dstSrstN hst = false) :
    d.srcRstBusy hst = true := by
  cases hb : d.srcRstBusy hst with
  | true => rfl
  | false => have hrel := (src_not_busy_implies_both_released hst d hi hb).2; rw [hf] at hrel; cases hrel

private theorem s2d_prefix_shift {stages : Nat} (hst : stages ≥ 2)
    (s2dSync : Fin stages → Bool) (w : BoolWire) (srcSrst' dstSrst' qS2D : Bool)
    (h_s2d_high : ∀ k : Fin stages, s2dSync k = true → srcSrst' = true)
    (h_wval : w.val = srcSrst')
    (_h_wpend : ∀ old, w.pendingOld = some old → srcSrst' = true ∧ old = false)
    (h_wm : w.sample qS2D)
    (h_pre : ∀ i j : Fin stages, i.val ≤ j.val → s2dSync j = true →
      s2dSync i = true ∧ w.pendingOld = none) :
    ∀ i j : Fin stages, i.val ≤ j.val →
      (if dstSrst' then shiftStage qS2D s2dSync else fun _ => false) j = true →
      (if dstSrst' then shiftStage qS2D s2dSync else fun _ => false) i = true ∧
      w.settle.pendingOld = none := by
  intro i j hij hj
  have hdt : dstSrst' = true := by cases dstSrst' <;> simp_all
  simp only [hdt, ↓reduceIte] at hj ⊢
  refine ⟨?_, rfl⟩
  by_cases hi0 : i.val = 0
  · rw [shiftStage_zero _ _ _ hi0]
    by_cases hj0 : j.val = 0
    · rw [shiftStage_zero _ _ _ hj0] at hj; exact hj
    · rw [shiftStage_pos _ _ _ (by omega)] at hj
      have hjpre := (h_pre ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hj)
      have hs1 := h_s2d_high ⟨j.val - 1, by omega⟩ hj
      unfold BoolWire.sample BoolSample at h_wm
      rw [hjpre.2, Option.getD_none, h_wval, hs1] at h_wm
      exact boolSample_settled true qS2D h_wm
  · have hj0 : j.val ≠ 0 := by omega
    rw [shiftStage_pos _ _ _ (by omega)] at hj
    rw [shiftStage_pos _ _ _ (by omega)]
    exact (h_pre ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hj).1

private theorem s2d_prefix_launch {stages : Nat} (_hst : stages ≥ 2)
    (s2dSync : Fin stages → Bool) (w : BoolWire) (cur next : Bool)
    (h_high : ∀ k : Fin stages, s2dSync k = true → cur = true)
    (h_wval : w.val = cur)
    (h_mono : cur = true → next = true)
    (h_pre : ∀ i j : Fin stages, i.val ≤ j.val → s2dSync j = true →
      s2dSync i = true ∧ w.pendingOld = none) :
    ∀ i j : Fin stages, i.val ≤ j.val → s2dSync j = true →
      s2dSync i = true ∧ (w.launch next).pendingOld = none := by
  intro i j hij hj
  have hpre := h_pre i j hij hj
  refine ⟨hpre.1, ?_⟩
  have hc : cur = true := h_high j hj
  have hn : next = true := h_mono hc
  simp [BoolWire.launch, h_wval, hc, hn, hpre.2]

private theorem snapshot_dst_step_coherent {dw stages : Nat} (hst : stages ≥ 2)
    {m : McpRegState dw stages} (hm : McpRegInv hst m)
    {vreg : Bool} (hreg_cnt : vreg = true → 0 < m.dstCnt)
    (hreg_coh : vreg = true → m.dstLog.getLast? = some m.dstData)
    {qReq0 : Bool} :
    let m' := mcpDstUpdate hst m qReq0
    let vreg' := vreg || m.dstValid
    (vreg' = true → 0 < m'.dstCnt) ∧
    (vreg' = true → m'.dstLog.getLast? = some m'.dstData) := by
  dsimp only
  have hvor_cnt : (vreg || m.dstValid) = true → 0 < m.dstCnt := fun h => by
    simp only [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact hreg_cnt h1
    · have : m.dstLog.length = m.dstCnt := hm.dst_len
      have hlast := hm.valid_last h2
      cases hdl : m.dstLog with
      | nil => simp [hdl] at hlast
      | cons _ _ => rw [hdl] at this; simp at this; omega
  have hvor_coh : (vreg || m.dstValid) = true → m.dstLog.getLast? = some m.dstData := fun h => by
    simp only [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact hreg_coh h1
    · exact hm.valid_last h2
  by_cases hl : m.dstLoad hst = true
  · have hlt : m.dstCnt < m.reqCnt ⟨stages - 1, by omega⟩ := by
      have hle := hm.dr_le
      by_cases he : m.dstCnt = m.reqCnt ⟨stages - 1, by omega⟩
      · exfalso
        have h0 : m.dstLoad hst = false := by
          unfold McpRegState.dstLoad McpRegState.dstReqSync
          rw [hm.rs ⟨stages - 1, by omega⟩, hm.dtog, he]; simp
        rw [hl] at h0; cases h0
      · omega
    refine ⟨fun h => by dsimp [mcpDstUpdate]; simp only [hl, ↓reduceIte]; have := hvor_cnt h; omega,
            fun _ => by dsimp [mcpDstUpdate]; simp only [hl, ↓reduceIte]; exact getLast?_append_eq_left⟩
  · have hlf : m.dstLoad hst = false := Bool.eq_false_iff.mpr hl
    refine ⟨fun h => by dsimp [mcpDstUpdate]; simp only [hlf, Bool.false_eq_true, ↓reduceIte]; exact hvor_cnt h,
            fun h => by dsimp [mcpDstUpdate]; simp only [hlf, Bool.false_eq_true, ↓reduceIte]; exact hvor_coh h⟩

private theorem snapshot_both_step_coherent {dw stages : Nat} (hst : stages ≥ 2)
    {m : McpRegState dw stages} (hm : McpRegInv hst m)
    {vreg : Bool} (hreg_cnt : vreg = true → 0 < m.dstCnt)
    (hreg_coh : vreg = true → m.dstLog.getLast? = some m.dstData)
    (srcV : Bool) (srcD : BitVec dw) (qReq0 qAck0 : Bool) :
    let m' := mcpBothUpdate hst m srcV srcD qReq0 qAck0
    let vreg' := vreg || m.dstValid
    (vreg' = true → 0 < m'.dstCnt) ∧
    (vreg' = true → m'.dstLog.getLast? = some m'.dstData) := by
  have hdst := snapshot_dst_step_coherent hst hm hreg_cnt hreg_coh (qReq0 := qReq0)
  dsimp only [mcpBothUpdate, mcpDstUpdate] at hdst ⊢
  exact hdst

private theorem snapshot_inv_force_async (dw stages : Nat) (hst : stages ≥ 2)
    (initHold : BitVec dw) (srcA dstA : Bool) (hf : (srcA && dstA) = false) :
    SnapshotInv hst
      { coordRst := true
      , drst := forceAsyncReset srcA dstA
      , mcp := resetMcpKeepStream initHold
      , dstValidReg := false } := by
  have hdr' : DualResetInv hst (forceAsyncReset srcA dstA) :=
    ⟨by simp [forceAsyncReset, DualResetState.combArstN, hf, ResetSyncState.initAsserted],
      by simp [forceAsyncReset, DualResetState.combArstN, hf, ResetSyncState.initAsserted],
      reset_sync_inv_init stages, reset_sync_inv_init stages, rfl,
      (fun _ h => nomatch h), rfl, (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  exact
    { mcp_inv := mcp_reg_inv_init dw stages hst initHold false false
    , drst_inv := hdr'
    , reg_le_cnt := (fun h => by cases h)
    , reg_coherent := (fun h => by cases h)
    , coord_src_eq := (fun _ => rfl)
    , coord_dst_eq := (fun _ => rfl)
    , coord_busy_quiet := (fun _ _ =>
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => ⟨rfl, rfl, rfl, rfl⟩), rfl, rfl⟩, rfl⟩)
    , coord_reg_quiet_when_busy := (fun _ _ => rfl)
    , s2d_prefix_settled := (fun _ _ _ _ h => by simp [forceAsyncReset] at h) }

theorem snapshot_inv_preserved {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SnapshotState dw stages) (ev : SnapshotEvent dw)
    (hinv : SnapshotInv hst s₁) (hstep : SnapshotStep hst s₁ ev s₂) :
    SnapshotInv hst s₂ := by
  cases hstep with
  | srcTickDirect srcData qAck0 h_nc h_rst h_ack =>
    have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.srcTick, true, srcData) hinv.mcp_inv
      (McpRegStep.srcTick s₁.mcp true srcData qAck0 h_rst h_ack)
    exact
      { mcp_inv := hm
      , drst_inv := hinv.drst_inv
      , reg_le_cnt := fun h => by simpa [mcpSrcUpdate] using hinv.reg_le_cnt h
      , reg_coherent := fun h => by simpa [mcpSrcUpdate] using hinv.reg_coherent h
      , coord_src_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_dst_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_busy_quiet := (fun h => by rw [h_nc] at h; cases h)
      , coord_reg_quiet_when_busy := (fun h => by rw [h_nc] at h; cases h)
      , s2d_prefix_settled := (fun h => by rw [h_nc] at h; cases h) }
  | dstTickDirect qReq0 h_nc h_rst h_req =>
    have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.dstTick, false, 0#dw) hinv.mcp_inv
      (McpRegStep.dstTick s₁.mcp qReq0 h_rst h_req)
    have hcoh := snapshot_dst_step_coherent hst hinv.mcp_inv hinv.reg_le_cnt hinv.reg_coherent (qReq0 := qReq0)
    exact
      { mcp_inv := hm
      , drst_inv := hinv.drst_inv
      , reg_le_cnt := hcoh.1
      , reg_coherent := hcoh.2
      , coord_src_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_dst_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_busy_quiet := (fun h => by rw [h_nc] at h; cases h)
      , coord_reg_quiet_when_busy := (fun h => by rw [h_nc] at h; cases h)
      , s2d_prefix_settled := (fun h => by rw [h_nc] at h; cases h) }
  | bothTickDirect srcData qReq0 qAck0 h_nc h_srst h_drst h_req h_ack =>
    have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.bothTick, true, srcData) hinv.mcp_inv
      (McpRegStep.bothTick s₁.mcp true srcData qReq0 qAck0 h_srst h_drst h_req h_ack)
    have hcoh := snapshot_both_step_coherent hst hinv.mcp_inv hinv.reg_le_cnt hinv.reg_coherent true srcData qReq0 qAck0
    exact
      { mcp_inv := hm
      , drst_inv := hinv.drst_inv
      , reg_le_cnt := hcoh.1
      , reg_coherent := hcoh.2
      , coord_src_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_dst_eq := (fun h => by rw [h_nc] at h; cases h)
      , coord_busy_quiet := (fun h => by rw [h_nc] at h; cases h)
      , coord_reg_quiet_when_busy := (fun h => by rw [h_nc] at h; cases h)
      , s2d_prefix_settled := (fun h => by rw [h_nc] at h; cases h) }
  | srcTickCoord drst' srcData qAck0 h_c h_dr h_ack =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .srcTick hinv.drst_inv h_dr
    have h_s2d' : ∀ i j : Fin stages, i.val ≤ j.val → drst'.src2dstSync j = true →
        drst'.src2dstSync i = true ∧ drst'.src2dstWire.pendingOld = none := by
      cases h_dr with
      | srcTick _ _ h_src _ =>
        exact s2d_prefix_launch hst s₁.drst.src2dstSync s₁.drst.src2dstWire
          (s₁.drst.srcSrstN hst) _ (fun k hk => (hinv.drst_inv.s2d_high k hk).1)
          hinv.drst_inv.s2d_val (reset_step_src_mono hst hinv.drst_inv.src_inv h_src)
          (hinv.s2d_prefix_settled h_c)
    have h_deq : drst'.dstSrstN hst = s₁.drst.dstSrstN hst := by cases h_dr; rfl
    have h_d2s_eq : drst'.src2dstSync = s₁.drst.src2dstSync := by cases h_dr; rfl
    cases hsn : s₁.drst.srcSrstN hst with
    | true =>
      have hm_sr : s₁.mcp.srcRstN = true := (hinv.coord_src_eq h_c).trans hsn
      have hsr' : drst'.srcSrstN hst = true := drst_src_tick_mono hst hinv.drst_inv h_dr hsn
      have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.srcTick, !(s₁.drst.srcRstBusy hst), srcData) hinv.mcp_inv
        (McpRegStep.srcTick s₁.mcp (!(s₁.drst.srcRstBusy hst)) srcData qAck0 hm_sr h_ack)
      have hbq : (drst'.srcSrstN hst = false ∨ drst'.dstSrstN hst = false) →
          mcpQuiet (mcpSrcUpdate hst s₁.mcp (!(s₁.drst.srcRstBusy hst)) srcData qAck0) ∧ s₁.dstValidReg = false := by
        intro hor
        have hdf : s₁.drst.dstSrstN hst = false := by
          rcases hor with h | h
          · rw [hsr'] at h; cases h
          · exact h_deq ▸ h
        have hq1 := hinv.coord_busy_quiet h_c (Or.inr hdf)
        have hsb : s₁.drst.srcRstBusy hst = true := drst_dstSrst_false_implies_srcBusy hst hinv.drst_inv hdf
        rw [hsb]; simp only [Bool.not_true]
        exact ⟨mcpQuiet_src_false hst hq1.1 srcData h_ack, hq1.2⟩
      simp only [↓reduceIte]
      exact
        { mcp_inv := hm
        , drst_inv := hdr_inv'
        , reg_le_cnt := fun h => by simpa [mcpSrcUpdate] using hinv.reg_le_cnt h
        , reg_coherent := fun h => by simpa [mcpSrcUpdate] using hinv.reg_coherent h
        , coord_src_eq := fun _ => by simp [mcpSrcUpdate, hm_sr, hsr']
        , coord_dst_eq := fun _ => by simp [mcpSrcUpdate, h_deq, hinv.coord_dst_eq h_c]
        , coord_busy_quiet := fun _ => hbq
        , coord_reg_quiet_when_busy := fun _ hb => by
            apply hinv.coord_reg_quiet_when_busy h_c
            simpa [DualResetState.dstRstBusy, h_deq, h_d2s_eq] using hb
        , s2d_prefix_settled := fun _ => h_s2d' }
    | false =>
      have hq1 := hinv.coord_busy_quiet h_c (Or.inl hsn)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { mcp_inv := mcpQuiet_inv hst hq1.1 (drst'.srcSrstN hst) s₁.mcp.dstRstN
        , drst_inv := hdr_inv'
        , reg_le_cnt := (fun h => by rw [hq1.2] at h; cases h)
        , reg_coherent := (fun h => by rw [hq1.2] at h; cases h)
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => by simp [h_deq, hinv.coord_dst_eq h_c])
        , coord_busy_quiet := (fun _ _ => hq1)
        , coord_reg_quiet_when_busy := (fun _ _ => hq1.2)
        , s2d_prefix_settled := (fun _ => h_s2d') }
  | dstTickCoord drst' qReq0 h_c h_dr h_req =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .dstTick hinv.drst_inv h_dr
    have h_s2d' : ∀ i j : Fin stages, i.val ≤ j.val → drst'.src2dstSync j = true →
        drst'.src2dstSync i = true ∧ drst'.src2dstWire.pendingOld = none := by
      cases h_dr with
      | dstTick dstRst' qS2D h_dst h_m2 =>
        exact s2d_prefix_shift hst s₁.drst.src2dstSync s₁.drst.src2dstWire _ _ qS2D
          (fun k hk => (hinv.drst_inv.s2d_high k hk).1)
          hinv.drst_inv.s2d_val hinv.drst_inv.s2d_pend h_m2
          (hinv.s2d_prefix_settled h_c)
    have h_seq : drst'.srcSrstN hst = s₁.drst.srcSrstN hst := by cases h_dr; rfl
    have h_s2d_mono : s₁.drst.dstRstBusy hst = false → drst'.dstRstBusy hst = false := by
      intro hnb
      have hrel := dst_not_busy_implies_both_released hst s₁.drst hinv.drst_inv hnb
      have htail : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ = true := by
        unfold DualResetState.dstRstBusy at hnb
        cases h : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
      have hpre := hinv.s2d_prefix_settled h_c ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail
      have hdt' := drst_dst_tick_mono hst hinv.drst_inv h_dr hrel.1
      cases h_dr with
      | dstTick dstRst' qS2D h_dst h_m2 =>
        have hq : qS2D = true := by
          unfold BoolWire.sample BoolSample at h_m2
          rw [hpre.2, Option.getD_none, hinv.drst_inv.s2d_val, hrel.2] at h_m2
          exact boolSample_settled true qS2D h_m2
        have hm0 : (if dstRst'.srstN hst = true then shiftStage qS2D s₁.drst.src2dstSync else fun _ => false)
            ⟨stages - 1, by omega⟩ = true := by
          have hdt_sync : dstRst'.srstN hst = true := hdt'
          simp only [hdt_sync, ↓reduceIte]
          rw [shiftStage_pos _ _ _ (by dsimp; omega)]
          exact (hinv.s2d_prefix_settled h_c ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail).1
        simp [DualResetState.dstRstBusy, hdt', hm0]
    cases hdn : s₁.drst.dstSrstN hst with
    | true =>
      have hm_dr : s₁.mcp.dstRstN = true := (hinv.coord_dst_eq h_c).trans hdn
      have hdr' : drst'.dstSrstN hst = true := drst_dst_tick_mono hst hinv.drst_inv h_dr hdn
      have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.dstTick, false, 0#dw) hinv.mcp_inv
        (McpRegStep.dstTick s₁.mcp qReq0 hm_dr h_req)
      have hcoh := snapshot_dst_step_coherent hst hinv.mcp_inv hinv.reg_le_cnt hinv.reg_coherent (qReq0 := qReq0)
      simp only [↓reduceIte]
      cases hdb : s₁.drst.dstRstBusy hst with
      | true =>
        simp only [↓reduceIte]
        have hbq : (drst'.srcSrstN hst = false ∨ drst'.dstSrstN hst = false) →
            mcpQuiet (mcpDstUpdate hst s₁.mcp qReq0) := by
          intro hor
          rcases hor with h | h
          · have hsf : s₁.drst.srcSrstN hst = false := h_seq ▸ h
            have hq1 := hinv.coord_busy_quiet h_c (Or.inl hsf)
            exact mcpQuiet_dst hst hq1.1 h_req
          · rw [hdr'] at h; cases h
        exact
          { mcp_inv := hm
          , drst_inv := hdr_inv'
          , reg_le_cnt := (fun h => by cases h)
          , reg_coherent := (fun h => by cases h)
          , coord_src_eq := (fun _ => by simp [mcpDstUpdate, h_seq, hinv.coord_src_eq h_c])
          , coord_dst_eq := (fun _ => by simp [mcpDstUpdate, hm_dr, hdr'])
          , coord_busy_quiet := (fun _ hor => ⟨hbq hor, rfl⟩)
          , coord_reg_quiet_when_busy := (fun _ _ => rfl)
          , s2d_prefix_settled := (fun _ => h_s2d') }
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
        have hrel := dst_not_busy_implies_both_released hst s₁.drst hinv.drst_inv hdb
        have hnb' := h_s2d_mono hdb
        exact
          { mcp_inv := hm
          , drst_inv := hdr_inv'
          , reg_le_cnt := hcoh.1
          , reg_coherent := hcoh.2
          , coord_src_eq := (fun _ => by simp [mcpDstUpdate, h_seq, hinv.coord_src_eq h_c])
          , coord_dst_eq := (fun _ => by simp [mcpDstUpdate, hm_dr, hdr'])
          , coord_busy_quiet := (fun _ hor => by
              rcases hor with h | h
              · rw [h_seq, hrel.2] at h; cases h
              · rw [hdr'] at h; cases h)
          , coord_reg_quiet_when_busy := (fun _ hbt => by rw [hnb'] at hbt; cases hbt)
          , s2d_prefix_settled := (fun _ => h_s2d') }
    | false =>
      have hq1 := hinv.coord_busy_quiet h_c (Or.inr hdn)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { mcp_inv := mcpQuiet_inv hst hq1.1 s₁.mcp.srcRstN (drst'.dstSrstN hst)
        , drst_inv := hdr_inv'
        , reg_le_cnt := (fun h => by cases h)
        , reg_coherent := (fun h => by cases h)
        , coord_src_eq := (fun _ => by simp [h_seq, hinv.coord_src_eq h_c])
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => ⟨hq1.1, rfl⟩)
        , coord_reg_quiet_when_busy := (fun _ _ => rfl)
        , s2d_prefix_settled := (fun _ => h_s2d') }
  | bothTickCoord drst' srcData qReq0 qAck0 h_c h_dr h_req h_ack =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .bothTick hinv.drst_inv h_dr
    have hmono := drst_both_tick_mono hst hinv.drst_inv h_dr
    have h_s2d' : ∀ i j : Fin stages, i.val ≤ j.val → drst'.src2dstSync j = true →
        drst'.src2dstSync i = true ∧ drst'.src2dstWire.pendingOld = none := by
      cases h_dr with
      | bothTick srcRst' dstRst' qD2S qS2D h_src h_dst _ h_m2 =>
        have hp := s2d_prefix_shift hst s₁.drst.src2dstSync s₁.drst.src2dstWire
          (s₁.drst.srcSrstN hst) (dstRst'.srstN hst) qS2D
          (fun k hk => (hinv.drst_inv.s2d_high k hk).1)
          hinv.drst_inv.s2d_val hinv.drst_inv.s2d_pend h_m2 (hinv.s2d_prefix_settled h_c)
        exact s2d_prefix_launch hst _ s₁.drst.src2dstWire.settle (s₁.drst.srcSrstN hst) (srcRst'.srstN hst)
          (fun k hk => by
            cases hdt' : dstRst'.srstN hst with
            | false => simp [hdt'] at hk
            | true =>
              simp only [hdt', ↓reduceIte] at hk
              by_cases hk0 : k.val = 0
              · rw [shiftStage_zero _ _ _ hk0] at hk
                cases hpo : s₁.drst.src2dstWire.pendingOld with
                | none =>
                  unfold BoolWire.sample BoolSample at h_m2
                  rw [hpo, Option.getD_none, hinv.drst_inv.s2d_val] at h_m2
                  exact hk ▸ (boolSample_settled _ qS2D h_m2).symm
                | some old => exact (hinv.drst_inv.s2d_pend old hpo).1
              · rw [shiftStage_pos _ _ _ (by omega)] at hk
                exact (hinv.drst_inv.s2d_high _ hk).1)
          ((BoolWire.settle_val _).trans hinv.drst_inv.s2d_val) (reset_step_src_mono hst hinv.drst_inv.src_inv h_src) hp
    cases hbd : (s₁.drst.srcSrstN hst && s₁.drst.dstSrstN hst) with
    | false =>
      have hor : s₁.drst.srcSrstN hst = false ∨ s₁.drst.dstSrstN hst = false := by
        cases hs : s₁.drst.srcSrstN hst <;> cases hd : s₁.drst.dstSrstN hst <;> simp_all
      have hq1 := hinv.coord_busy_quiet h_c hor
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { mcp_inv := mcpQuiet_inv hst hq1.1 (drst'.srcSrstN hst) (drst'.dstSrstN hst)
        , drst_inv := hdr_inv'
        , reg_le_cnt := (fun h => by cases h)
        , reg_coherent := (fun h => by cases h)
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => ⟨hq1.1, rfl⟩)
        , coord_reg_quiet_when_busy := (fun _ _ => rfl)
        , s2d_prefix_settled := (fun _ => h_s2d') }
    | true =>
      have hsn : s₁.drst.srcSrstN hst = true := by cases h : s₁.drst.srcSrstN hst <;> simp_all
      have hdn : s₁.drst.dstSrstN hst = true := by cases h : s₁.drst.dstSrstN hst <;> simp_all
      have hm_sr : s₁.mcp.srcRstN = true := (hinv.coord_src_eq h_c).trans hsn
      have hm_dr : s₁.mcp.dstRstN = true := (hinv.coord_dst_eq h_c).trans hdn
      have hsr' := hmono.1 hsn
      have hdr' := hmono.2 hdn
      have hm := mcp_reg_inv_preserved hst s₁.mcp _ (.bothTick, !(s₁.drst.srcRstBusy hst), srcData) hinv.mcp_inv
        (McpRegStep.bothTick s₁.mcp (!(s₁.drst.srcRstBusy hst)) srcData qReq0 qAck0 hm_sr hm_dr h_req h_ack)
      have hcoh := snapshot_both_step_coherent hst hinv.mcp_inv hinv.reg_le_cnt hinv.reg_coherent
        (!(s₁.drst.srcRstBusy hst)) srcData qReq0 qAck0
      simp only [↓reduceIte]
      cases hdb : s₁.drst.dstRstBusy hst with
      | true =>
        simp only [↓reduceIte]
        exact
          { mcp_inv := hm
          , drst_inv := hdr_inv'
          , reg_le_cnt := (fun h => by cases h)
          , reg_coherent := (fun h => by cases h)
          , coord_src_eq := (fun _ => by simp [mcpBothUpdate, hm_sr, hsr'])
          , coord_dst_eq := (fun _ => by simp [mcpBothUpdate, hm_dr, hdr'])
          , coord_busy_quiet := (fun _ hor => by rcases hor with h | h <;> first | (rw [hsr'] at h; cases h) | (rw [hdr'] at h; cases h))
          , coord_reg_quiet_when_busy := (fun _ _ => rfl)
          , s2d_prefix_settled := (fun _ => h_s2d') }
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
        have htail : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ = true := by
          unfold DualResetState.dstRstBusy at hdb
          cases h : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
        have hpre := hinv.s2d_prefix_settled h_c ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail
        have hnb' : drst'.dstRstBusy hst = false := by
          cases h_dr with
          | bothTick _ dstRst' _ qS2D _ _ _ h_m2 =>
            have hq : qS2D = true := by
              unfold BoolWire.sample BoolSample at h_m2
              rw [hpre.2, Option.getD_none, hinv.drst_inv.s2d_val, hsn] at h_m2
              exact boolSample_settled true qS2D h_m2
            have hm0 : (if dstRst'.srstN hst = true then shiftStage qS2D s₁.drst.src2dstSync else fun _ => false)
                ⟨stages - 1, by omega⟩ = true := by
              have hdt_sync : dstRst'.srstN hst = true := hdr'
              simp only [hdt_sync, ↓reduceIte]
              rw [shiftStage_pos _ _ _ (by dsimp; omega)]
              exact (hinv.s2d_prefix_settled h_c ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail).1
            simp [DualResetState.dstRstBusy, hdr', hm0]
        exact
          { mcp_inv := hm
          , drst_inv := hdr_inv'
          , reg_le_cnt := hcoh.1
          , reg_coherent := hcoh.2
          , coord_src_eq := (fun _ => by simp [mcpBothUpdate, hm_sr, hsr'])
          , coord_dst_eq := (fun _ => by simp [mcpBothUpdate, hm_dr, hdr'])
          , coord_busy_quiet := (fun _ hor => by rcases hor with h | h <;> first | (rw [hsr'] at h; cases h) | (rw [hdr'] at h; cases h))
          , coord_reg_quiet_when_busy := (fun _ hbt => by rw [hnb'] at hbt; cases hbt)
          , s2d_prefix_settled := (fun _ => h_s2d') }
  | assertSrcRst drst' initHold h_c h_dr =>
    cases h_dr
    exact snapshot_inv_force_async dw stages hst initHold false s₁.drst.dstArstN (by simp)
  | assertDstRst drst' initHold h_c h_dr =>
    cases h_dr
    exact snapshot_inv_force_async dw stages hst initHold s₁.drst.srcArstN false (by simp)
  | deassertSrcRst drst' h_c h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .deassertSrc hinv.drst_inv h_dr
    cases h_dr
    cases hd : s₁.drst.dstArstN with
    | false =>
      simp only [deassertResetOnly, Bool.false_eq_true, ↓reduceIte, DualResetState.combArstN,
        forceAsyncReset, Bool.and_false]
      simpa [h_c, forceAsyncReset] using snapshot_inv_force_async dw stages hst 0#dw true false rfl
    | true =>
      dsimp [deassertResetOnly] at hdr_inv' ⊢
      simp only [hd, ↓reduceIte, DualResetState.combArstN, Bool.and_self] at hdr_inv' ⊢
      have heq_sr : ResetSyncState.srstN hst
          { arstN := true, regs := s₁.drst.srcRst.regs,
            recoveryPending := if s₁.drst.srcRst.arstN = true then s₁.drst.srcRst.recoveryPending else true } =
          s₁.drst.srcSrstN hst := by
        cases ha : s₁.drst.srcRst.arstN <;> simp [DualResetState.srcSrstN, ResetSyncState.srstN]
      have heq_dr : ResetSyncState.srstN hst
          { arstN := true, regs := s₁.drst.dstRst.regs,
            recoveryPending := if s₁.drst.dstRst.arstN = true then s₁.drst.dstRst.recoveryPending else true } =
          s₁.drst.dstSrstN hst := by
        cases ha : s₁.drst.dstRst.arstN <;> simp [DualResetState.dstSrstN, ResetSyncState.srstN]
      exact
        { mcp_inv := hinv.mcp_inv
        , drst_inv := hdr_inv'
        , reg_le_cnt := hinv.reg_le_cnt
        , reg_coherent := hinv.reg_coherent
        , coord_src_eq := (fun hc => by dsimp only [DualResetState.srcSrstN]; rw [heq_sr]; exact hinv.coord_src_eq hc)
        , coord_dst_eq := (fun hc => by dsimp only [DualResetState.dstSrstN]; rw [heq_dr]; exact hinv.coord_dst_eq hc)
        , coord_busy_quiet := (fun hc hor => by
            dsimp only [DualResetState.srcSrstN, DualResetState.dstSrstN] at hor
            rw [heq_sr, heq_dr] at hor
            exact hinv.coord_busy_quiet hc hor)
        , coord_reg_quiet_when_busy := (fun hc hb => by
            apply hinv.coord_reg_quiet_when_busy hc
            cases ha : s₁.drst.dstRst.arstN <;>
              simp_all [DualResetState.dstRstBusy, DualResetState.dstSrstN, ResetSyncState.srstN])
        , s2d_prefix_settled := hinv.s2d_prefix_settled }
  | deassertDstRst drst' h_c h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .deassertDst hinv.drst_inv h_dr
    cases h_dr
    cases hs : s₁.drst.srcArstN with
    | false =>
      simp only [deassertResetOnly, Bool.false_eq_true, ↓reduceIte, DualResetState.combArstN,
        forceAsyncReset, Bool.false_and]
      simpa [h_c, forceAsyncReset] using snapshot_inv_force_async dw stages hst 0#dw false true rfl
    | true =>
      dsimp [deassertResetOnly] at hdr_inv' ⊢
      simp only [hs, Bool.and_self, ↓reduceIte, DualResetState.combArstN] at hdr_inv' ⊢
      have heq_sr : ResetSyncState.srstN hst
          { arstN := true, regs := s₁.drst.srcRst.regs,
            recoveryPending := if s₁.drst.srcRst.arstN = true then s₁.drst.srcRst.recoveryPending else true } =
          s₁.drst.srcSrstN hst := by
        cases ha : s₁.drst.srcRst.arstN <;> simp [DualResetState.srcSrstN, ResetSyncState.srstN]
      have heq_dr : ResetSyncState.srstN hst
          { arstN := true, regs := s₁.drst.dstRst.regs,
            recoveryPending := if s₁.drst.dstRst.arstN = true then s₁.drst.dstRst.recoveryPending else true } =
          s₁.drst.dstSrstN hst := by
        cases ha : s₁.drst.dstRst.arstN <;> simp [DualResetState.dstSrstN, ResetSyncState.srstN]
      exact
        { mcp_inv := hinv.mcp_inv
        , drst_inv := hdr_inv'
        , reg_le_cnt := hinv.reg_le_cnt
        , reg_coherent := hinv.reg_coherent
        , coord_src_eq := (fun hc => by dsimp only [DualResetState.srcSrstN]; rw [heq_sr]; exact hinv.coord_src_eq hc)
        , coord_dst_eq := (fun hc => by dsimp only [DualResetState.dstSrstN]; rw [heq_dr]; exact hinv.coord_dst_eq hc)
        , coord_busy_quiet := (fun hc hor => by
            dsimp only [DualResetState.srcSrstN, DualResetState.dstSrstN] at hor
            rw [heq_sr, heq_dr] at hor
            exact hinv.coord_busy_quiet hc hor)
        , coord_reg_quiet_when_busy := (fun hc hb => by
            apply hinv.coord_reg_quiet_when_busy hc
            cases ha : s₁.drst.dstRst.arstN <;>
              simp_all [DualResetState.dstRstBusy, DualResetState.dstSrstN, ResetSyncState.srstN])
        , s2d_prefix_settled := hinv.s2d_prefix_settled }
  | rstCoord initHold _ =>
    exact snapshot_inv_init dw stages hst initHold true true

private theorem dstValid_implies_out_of_reset {dw stages : Nat} (hst : stages ≥ 2)
    (s : SnapshotState dw stages) (hinv : SnapshotInv hst s) (hv : s.dstValid hst = true) :
    s.mcp.dstRstN = true ∧ s.dstRstBusy hst = false ∧
    (s.coordRst = true →
      s.drst.srcArstN = true ∧ s.drst.dstArstN = true ∧
      s.drst.srcSrstN hst = true ∧ s.drst.dstSrstN hst = true) := by
  simp only [SnapshotState.dstValid, Bool.and_eq_true] at hv
  refine ⟨hv.1.2, ?_, fun hc => ?_⟩
  · unfold SnapshotState.dstRstBusy
    cases hco : s.coordRst with
    | false => rfl
    | true =>
      have hnb := hv.2
      simp only [hco, SnapshotState.dstRstBusy, Bool.true_and, Bool.not_eq_true'] at hnb
      exact hnb
  · have hnb : s.drst.dstRstBusy hst = false := by
      have := hv.2; simp only [hc, SnapshotState.dstRstBusy, Bool.true_and, Bool.not_eq_true'] at this
      exact this
    have hrel := dst_not_busy_implies_both_released hst s.drst hinv.drst_inv hnb
    have hsa : s.drst.srcArstN = true := by
      cases h : s.drst.srcArstN with
      | true => rfl
      | false =>
        have hf := (dual_reset_no_premature_release hst s.drst hinv.drst_inv (Or.inl h)).1
        rw [hrel.2] at hf; cases hf
    have hda : s.drst.dstArstN = true := by
      cases h : s.drst.dstArstN with
      | true => rfl
      | false =>
        have hf := (dual_reset_no_premature_release hst s.drst hinv.drst_inv (Or.inr h)).2.1
        rw [hrel.1] at hf; cases hf
    exact ⟨hsa, hda, hrel.2, hrel.1⟩

/-- Monotonic Valid Theorem (across BOTH `COORD_RST = false` and `COORD_RST = true`!):
    for ALL non-reset transitions (`srcTick`, `dstTick`, `bothTick`, `deassertSrcRst`,
    `deassertDstRst`), once `dstValid = true` (including cycle-0 capture), it remains `true`. -/
theorem snapshot_valid_monotonic {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SnapshotState dw stages) (ev : SnapshotEvent dw)
    (h_no_rst : (∀ h, ev ≠ .assertSrcRst h) ∧ (∀ h, ev ≠ .assertDstRst h) ∧ (∀ h, ev ≠ .rstCoord h))
    (hinv : SnapshotInv hst s₁)
    (hstep : SnapshotStep hst s₁ ev s₂)
    (hv : s₁.dstValid hst = true) :
    s₂.dstValid hst = true := by
  have hinv2 := snapshot_inv_preserved hst s₁ s₂ ev hinv hstep
  have hout := dstValid_implies_out_of_reset hst s₁ hinv hv
  cases hstep with
  | srcTickDirect => simpa [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, mcpSrcUpdate] using hv
  | dstTickDirect qReq0 _ h_rst _ =>
    cases hvr : s₁.dstValidReg <;> cases hmu : s₁.mcp.dstValid <;>
      simp_all [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, mcpDstUpdate]
  | bothTickDirect srcData qReq0 qAck0 _ _ h_drst _ _ =>
    cases hvr : s₁.dstValidReg <;> cases hmu : s₁.mcp.dstValid <;>
      simp_all [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, mcpBothUpdate]
  | srcTickCoord drst' srcData qAck0 h_c h_dr _ =>
    have hrel := hout.2.2 h_c
    have hsr' := drst_src_tick_mono hst hinv.drst_inv h_dr hrel.2.2.1
    have hdeq : drst'.dstSrstN hst = s₁.drst.dstSrstN hst := by cases h_dr; rfl
    have hd2s : drst'.src2dstSync = s₁.drst.src2dstSync := by cases h_dr; rfl
    have hnb : s₁.drst.dstRstBusy hst = false := by simpa [SnapshotState.dstRstBusy, h_c] using hout.2.1
    simp only [hrel.2.2.1, ↓reduceIte, SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, h_c]
    have hm1 : s₁.dstValidReg = true ∨ s₁.mcp.dstValid = true := by
      cases hvr : s₁.dstValidReg <;> cases hmu : s₁.mcp.dstValid <;>
        simp_all [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy]
    have htail : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ = true := by
      unfold DualResetState.dstRstBusy at hnb
      cases h : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
    rcases hm1 with hvr | hmu
    · simp [hvr, hrel.2.2.2, hdeq, hd2s, htail, mcpSrcUpdate, hout.1, DualResetState.dstRstBusy]
    · simp [hmu, hrel.2.2.2, hdeq, hd2s, htail, mcpSrcUpdate, hout.1, DualResetState.dstRstBusy]
  | dstTickCoord drst' qReq0 h_c h_dr h_req =>
    have hrel := hout.2.2 h_c
    have hnb : s₁.drst.dstRstBusy hst = false := by simpa [SnapshotState.dstRstBusy, h_c] using hout.2.1
    have hm1 : s₁.dstValidReg = true ∨ s₁.mcp.dstValid = true := by
      cases hvr : s₁.dstValidReg <;> cases hmu : s₁.mcp.dstValid <;>
        simp_all [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy]
    have htail : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ = true := by
      unfold DualResetState.dstRstBusy at hnb
      cases h : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
    have hpre := hinv.s2d_prefix_settled h_c ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail
    have hdt' := drst_dst_tick_mono hst hinv.drst_inv h_dr hrel.2.2.2
    have hq : drst'.src2dstSync ⟨stages - 1, by omega⟩ = true := by
      cases h_dr with
      | dstTick dstRst' qS2D h_dst h_m2 =>
        have hqt : qS2D = true := by
          unfold BoolWire.sample BoolSample at h_m2
          rw [hpre.2, Option.getD_none, hinv.drst_inv.s2d_val, hrel.2.2.1] at h_m2
          exact boolSample_settled true qS2D h_m2
        have hdt_sync : dstRst'.srstN hst = true := hdt'
        change (if dstRst'.srstN hst = true then shiftStage qS2D s₁.drst.src2dstSync else fun _ => false)
            ⟨stages - 1, by omega⟩ = true
        rw [hdt_sync]
        simp only [↓reduceIte]
        rw [shiftStage_pos _ _ _ (by dsimp; omega)]
        exact (hinv.s2d_prefix_settled h_c ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail).1
    rcases hm1 with hvr | hmu
    · simp [hvr, hrel.2.2.2, htail, SnapshotState.dstValid, SnapshotState.dstUpdated,
        SnapshotState.dstRstBusy, h_c, mcpDstUpdate, hout.1, DualResetState.dstRstBusy, hdt', hq]
    · simp [hmu, hrel.2.2.2, htail, SnapshotState.dstValid, SnapshotState.dstUpdated,
        SnapshotState.dstRstBusy, h_c, mcpDstUpdate, hout.1, DualResetState.dstRstBusy, hdt', hq]
  | bothTickCoord drst' srcData qReq0 qAck0 h_c h_dr _ h_ack =>
    have hrel := hout.2.2 h_c
    have hnb : s₁.drst.dstRstBusy hst = false := by simpa [SnapshotState.dstRstBusy, h_c] using hout.2.1
    have hm1 : s₁.dstValidReg = true ∨ s₁.mcp.dstValid = true := by
      cases hvr : s₁.dstValidReg <;> cases hmu : s₁.mcp.dstValid <;>
        simp_all [SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy]
    have hdt' : drst'.dstSrstN hst = true := by
      cases h_dr with
      | bothTick _ dstRst' _ _ _ h_dst _ _ =>
        exact reset_step_src_mono hst hinv.drst_inv.dst_inv h_dst hrel.2.2.2
    have htail : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ = true := by
      unfold DualResetState.dstRstBusy at hnb
      cases h : s₁.drst.src2dstSync ⟨stages - 1, by omega⟩ <;> simp_all
    have hpre := hinv.s2d_prefix_settled h_c ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail
    have hq : drst'.src2dstSync ⟨stages - 1, by omega⟩ = true := by
      cases h_dr with
      | bothTick _ dstRst' _ qS2D _ _ _ h_m2 =>
        have hqt : qS2D = true := by
          unfold BoolWire.sample BoolSample at h_m2
          rw [hpre.2, Option.getD_none, hinv.drst_inv.s2d_val, hrel.2.2.1] at h_m2
          exact boolSample_settled true qS2D h_m2
        have hdt_sync : dstRst'.srstN hst = true := hdt'
        change (if dstRst'.srstN hst = true then shiftStage qS2D s₁.drst.src2dstSync else fun _ => false)
            ⟨stages - 1, by omega⟩ = true
        rw [hdt_sync]
        simp only [↓reduceIte]
        rw [shiftStage_pos _ _ _ (by dsimp; omega)]
        exact (hinv.s2d_prefix_settled h_c ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega) htail).1
    rcases hm1 with hvr | hmu
    · simp [hvr, hrel.2.2.1, hrel.2.2.2, htail, SnapshotState.dstValid, SnapshotState.dstUpdated,
        SnapshotState.dstRstBusy, h_c, mcpBothUpdate, hout.1, DualResetState.dstRstBusy, hdt', hq]
    · simp [hmu, hrel.2.2.1, hrel.2.2.2, htail, SnapshotState.dstValid, SnapshotState.dstUpdated,
        SnapshotState.dstRstBusy, h_c, mcpBothUpdate, hout.1, DualResetState.dstRstBusy, hdt', hq]
  | assertSrcRst _ initHold _ _ => exact absurd rfl (h_no_rst.1 initHold)
  | assertDstRst _ initHold _ _ => exact absurd rfl (h_no_rst.2.1 initHold)
  | deassertSrcRst drst' h_c h_dr =>
    have hrel := hout.2.2 h_c
    have hcomb : drst'.combArstN = true := by
      cases h_dr; simp [deassertResetOnly, hrel.2.1, DualResetState.combArstN]
    have heq_dr : drst'.dstSrstN hst = s₁.drst.dstSrstN hst := by
      cases h_dr; simp [deassertResetOnly, hrel.2.1, DualResetState.dstSrstN, ResetSyncState.srstN]
    have heq_s2d : drst'.src2dstSync = s₁.drst.src2dstSync := by
      cases h_dr; simp [deassertResetOnly, hrel.2.1]
    simp only [hcomb, ↓reduceIte, SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, h_c,
      DualResetState.dstRstBusy, heq_dr, heq_s2d] at hv ⊢
    exact hv
  | deassertDstRst drst' h_c h_dr =>
    have hrel := hout.2.2 h_c
    have hcomb : drst'.combArstN = true := by
      cases h_dr; simp [deassertResetOnly, hrel.1, DualResetState.combArstN]
    have heq_dr : drst'.dstSrstN hst = s₁.drst.dstSrstN hst := by
      cases h_dr; simp [deassertResetOnly, hrel.1, DualResetState.dstSrstN, ResetSyncState.srstN]
    have heq_s2d : drst'.src2dstSync = s₁.drst.src2dstSync := by
      cases h_dr; simp [deassertResetOnly, hrel.1]
    simp only [hcomb, ↓reduceIte, SnapshotState.dstValid, SnapshotState.dstUpdated, SnapshotState.dstRstBusy, h_c,
      DualResetState.dstRstBusy, heq_dr, heq_s2d] at hv ⊢
    exact hv
  | rstCoord initHold => exact absurd rfl (h_no_rst.2.2 initHold)

/-- Unilateral Coordinated Reset Safety Theorem (`COORD_RST = 1`):
    Asserting EITHER `.assertSrcRst` OR `.assertDstRst` immediately forces BOTH `intSrcRstN = false`,
    `intDstRstN = false`, `srcRstBusy = true`, `dstRstBusy = true`, `dstValid = false`, and
    `dstUpdated = false`, preserving `SnapshotInv` (plus multi-cycle release remains quiet until
    BOTH domains release and cross-confirm). -/
theorem snapshot_coord_reset_clears_both {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SnapshotState dw stages) (initHold : BitVec dw)
    (hstep : SnapshotStep hst s₁ (.assertSrcRst initHold) s₂ ∨
             SnapshotStep hst s₁ (.assertDstRst initHold) s₂) :
    SnapshotInv hst s₂ ∧
    s₂.mcp.srcRstN = false ∧ s₂.mcp.dstRstN = false ∧
    s₂.srcRstBusy hst = true ∧ s₂.dstRstBusy hst = true ∧
    s₂.dstValid hst = false ∧ s₂.dstUpdated hst = false ∧ s₂.mcp.srcCnt = 0 := by
  rcases hstep with ha | hb
  · cases ha with
    | assertSrcRst drst' _ h_c h_dr =>
      cases h_dr
      exact ⟨snapshot_inv_force_async dw stages hst initHold false s₁.drst.dstArstN (by simp),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hb with
    | assertDstRst drst' _ h_c h_dr =>
      cases h_dr
      exact ⟨snapshot_inv_force_async dw stages hst initHold s₁.drst.srcArstN false (by simp),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Busy Gating Theorem (`COORD_RST = 1`):
    Whenever `srcRstBusy = true`, `mcpSrcValid = false` (blocking new captures); whenever
    `dstRstBusy = true` (or `dstRstN = false`), `dstUpdated = false` and `dstValid = false`. -/
theorem snapshot_busy_gates_outputs {dw stages : Nat} (hst : stages ≥ 2)
    (s : SnapshotState dw stages) (hc : s.coordRst = true) :
    (s.srcRstBusy hst = true → s.mcpSrcValid hst = false) ∧
    (s.dstRstBusy hst = true → s.dstUpdated hst = false ∧ s.dstValid hst = false) := by
  refine ⟨fun hsb => by simp [SnapshotState.mcpSrcValid, hc, hsb],
          fun hdb => by simp [SnapshotState.dstUpdated, SnapshotState.dstValid, hc, hdb]⟩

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
    (zero bitwise tearing across clock boundaries). -/
theorem snapshot_no_bit_tearing {dw stages : Nat} (hst : stages ≥ 2)
    (s : SnapshotState dw stages) (hinv : SnapshotInv hst s)
    (hv : s.dstValid hst = true) :
    s.mcp.dstLog.getLast? = some s.dstData ∧
    s.dstData ∈ s.mcp.srcLog := by
  simp only [SnapshotState.dstValid, SnapshotState.dstUpdated, Bool.and_eq_true] at hv
  have hlast : s.mcp.dstLog.getLast? = some s.mcp.dstData := by
    cases hvr : s.dstValidReg with
    | true => exact hinv.reg_coherent hvr
    | false =>
      have hum : s.mcp.dstValid = true := by
        simp [hvr] at hv
        exact hv.1.1.1.1
      exact hinv.mcp_inv.valid_last hum
  refine ⟨hlast, ?_⟩
  rw [hinv.mcp_inv.stream_eq]
  exact List.mem_append_left _ (list_getLast?_mem s.mcp.dstLog s.mcp.dstData hlast)

end CDCForge
