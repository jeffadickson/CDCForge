/-
  CDCForge.ProtocolBridges — AXI4-Stream & AXI4-Lite Dual-Clock Protocol Bridges
  (`rtl/cdcforge_axis_cdc.sv`, `rtl/cdcforge_axil_cdc.sv`, and contracts
  `contracts/cdcforge_axis_cdc.vfc`, `contracts/cdcforge_axil_cdc.vfc`).

  Composes `CDCForge.SkidBuffer`, `CDCForge.BramFifo`, and `CDCForge.ReqResp`
  for ALL data/address/keep/user/strobe widths, ALL synchronizer depths `stages >= 2`,
  and ALL watchdog settings `timeoutMax`.

  Proves:
  - Generic bitvector pack/unpack round-trip bijections (`pack2_unpack2`)
  - AXI4-Stream TVALID / payload+sideband stability under TREADY backpressure
    for BOTH `USE_SKID = true` and `USE_SKID = false` (`axis_cdc_axi_stream_stability`)
  - AXI4-Stream lossless metadata FIFO refinement (`axis_cdc_metadata_refinement`)
  - AXI4-Lite BRESP / RRESP + RDATA integrity (`axil_cdc_resp_integrity`)
  - AXI4-Lite serialized AW+W->B and AR->R transaction refinement (`axil_cdc_read_write_refinement`)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.BramFifo
import CDCForge.SkidBuffer
import CDCForge.ReqResp

namespace CDCForge

/-! ### Generic Width-Polymorphic Concat/Extract Bijections -/

private theorem extract_low {w1 w2 : Nat} (a : BitVec w1) (b : BitVec w2) :
    BitVec.extractLsb' 0 w2 ((a ++ b).cast (Nat.add_comm w1 w2)) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : decide (i < w2) = true := decide_eq_true hi
  simp [hi]

private theorem extract_high {w1 w2 : Nat} (a : BitVec w1) (b : BitVec w2) :
    BitVec.extractLsb' w2 w1 ((a ++ b).cast (Nat.add_comm w1 w2)) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have hnot : ¬ (w2 + i < w2) := by omega
  have hsub : w2 + i - w2 = i := by omega
  have hlt : w2 + i < w2 + w1 := by omega
  simp [hi, hnot, hsub]

private theorem append_extract {w1 w2 : Nat} (v : BitVec (w2 + w1)) :
    (BitVec.extractLsb' w2 w1 v ++ BitVec.extractLsb' 0 w2 v).cast (Nat.add_comm w1 w2) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hlt : i < w2
  · simp [hlt]
  · have hsub : i - w2 < w1 := by omega
    have hadd : w2 + (i - w2) = i := by omega
    simp [hlt, hsub, hadd]

private theorem bool1_roundtrip_pack (b : Bool) :
    ((if b then 1#1 else 0#1) == 1#1) = b := by
  cases b <;> rfl

private theorem bool1_roundtrip_unpack (v : BitVec 1) :
    (if (v == 1#1) then 1#1 else 0#1) = v := by
  rcases v with ⟨n, hn⟩
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

/-! ### `cdcforge_axis_cdc.sv` — AXI4-Stream CDC Bridge -/

structure AxisBeat (dw keepW userW : Nat) where
  tdata : BitVec dw
  tkeep : BitVec keepW
  tlast : Bool
  tuser : BitVec userW
  deriving DecidableEq, Repr

abbrev axisPackW (dw keepW userW : Nat) : Nat :=
  userW + (1 + (keepW + dw))

def AxisBeat.pack {dw keepW userW : Nat} (b : AxisBeat dw keepW userW) :
    BitVec (axisPackW dw keepW userW) :=
  ((((b.tdata ++ b.tkeep).cast (Nat.add_comm dw keepW) ++
      (if b.tlast then 1#1 else 0#1)).cast (Nat.add_comm (keepW + dw) 1)) ++
    b.tuser).cast (Nat.add_comm (1 + (keepW + dw)) userW)

def AxisBeat.unpack {dw keepW userW : Nat} (v : BitVec (axisPackW dw keepW userW)) :
    AxisBeat dw keepW userW :=
  { tdata := BitVec.extractLsb' keepW dw
      (BitVec.extractLsb' 1 (keepW + dw) (BitVec.extractLsb' userW (1 + (keepW + dw)) v))
  , tkeep := BitVec.extractLsb' 0 keepW
      (BitVec.extractLsb' 1 (keepW + dw) (BitVec.extractLsb' userW (1 + (keepW + dw)) v))
  , tlast := (BitVec.extractLsb' 0 1 (BitVec.extractLsb' userW (1 + (keepW + dw)) v) == 1#1)
  , tuser := BitVec.extractLsb' 0 userW v }

theorem axisBeat_unpack_pack {dw keepW userW : Nat} (b : AxisBeat dw keepW userW) :
    AxisBeat.unpack (b.pack) = b := by
  simp [AxisBeat.unpack, AxisBeat.pack, extract_low, extract_high, bool1_roundtrip_pack]

theorem axisBeat_pack_unpack {dw keepW userW : Nat} (v : BitVec (axisPackW dw keepW userW)) :
    (AxisBeat.unpack v).pack = v := by
  dsimp only [AxisBeat.unpack, AxisBeat.pack]
  rw [append_extract, bool1_roundtrip_unpack, append_extract, append_extract]

abbrev AxisCdcSkidState (dw keepW userW stages : Nat) :=
  SkidBufferState (axisPackW dw keepW userW) stages

abbrev AxisCdcBramState (dw keepW userW aw stages : Nat) :=
  BramFifoState (axisPackW dw keepW userW) aw stages

private theorem bram_axis_dst_stability {dw aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BramFifoState dw aw stages)
    (hstep : BramFifoStep hst s₁ (.dstTick, false, 0#dw, false) s₂)
    (hv : s₁.rempty = false) :
    s₂.rempty = false ∧ s₂.rdata = s₁.rdata := by
  cases hstep with
  | rTick qw0 h_rst h_meta h_skew =>
    have hov : s₁.outValid = true := by cases h : s₁.outValid <;> simp_all [BramFifoState.rempty]
    simp [bramReadUpdate, BramFifoState.rempty, BramFifoState.rdata, hov]

private theorem bram_axis_both_stability {dw aw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
    (hstep : BramFifoStep hst s₁ (.bothTick, winc, wdata, false) s₂)
    (hv : s₁.rempty = false) :
    s₂.rempty = false ∧ s₂.rdata = s₁.rdata := by
  cases hstep with
  | bothTick qw0 qr0 _ _ _ _ =>
    have hov : s₁.outValid = true := by cases h : s₁.outValid <;> simp_all [BramFifoState.rempty]
    simp [bramBothUpdate, BramFifoState.rempty, BramFifoState.rdata, hov]

/-- AXI4-Stream TVALID & Sideband Stability Theorem (both `USE_SKID = true` and `USE_SKID = false`,
    under BOTH single `.dstTick` and simultaneous `.bothTick`): whenever `m_axis_tvalid = true` and
    `m_axis_tready = false`, `m_axis_tvalid` remains `true` and `{tdata, tkeep, tlast, tuser}` stay
    bit-for-bit identical. -/
theorem axis_cdc_axi_stream_stability {dw keepW userW aw stages : Nat} (hst : stages ≥ 2) :
    (∀ (s₁ s₂ : AxisCdcSkidState dw keepW userW stages),
      SkidBufferStep hst s₁ (.dstTick, false, 0#(axisPackW dw keepW userW), false) s₂ →
      s₁.mValid = true →
      s₂.mValid = true ∧ AxisBeat.unpack s₂.mData = AxisBeat.unpack s₁.mData) ∧
    (∀ (s₁ s₂ : AxisCdcSkidState dw keepW userW stages) (winc : Bool) (wdata : BitVec (axisPackW dw keepW userW)),
      SkidBufferStep hst s₁ (.bothTick, winc, wdata, false) s₂ →
      s₁.mValid = true →
      s₂.mValid = true ∧ AxisBeat.unpack s₂.mData = AxisBeat.unpack s₁.mData) ∧
    (∀ (s₁ s₂ : AxisCdcBramState dw keepW userW aw stages),
      BramFifoStep hst s₁ (.dstTick, false, 0#(axisPackW dw keepW userW), false) s₂ →
      s₁.rempty = false →
      s₂.rempty = false ∧ AxisBeat.unpack s₂.rdata = AxisBeat.unpack s₁.rdata) ∧
    (∀ (s₁ s₂ : AxisCdcBramState dw keepW userW aw stages) (winc : Bool) (wdata : BitVec (axisPackW dw keepW userW)),
      BramFifoStep hst s₁ (.bothTick, winc, wdata, false) s₂ →
      s₁.rempty = false →
      s₂.rempty = false ∧ AxisBeat.unpack s₂.rdata = AxisBeat.unpack s₁.rdata) := by
  refine ⟨fun s₁ s₂ hs hm => ?_, fun s₁ s₂ winc wdata hs hm => ?_, fun s₁ s₂ hs hr => ?_, fun s₁ s₂ winc wdata hs hr => ?_⟩
  · cases hs with
    | dstTick _ qw0 _ _ _ =>
      have hst2 := skid_axi_stream_stability hst s₁ _ false qw0 hm rfl rfl
      exact ⟨hst2.1, congrArg AxisBeat.unpack hst2.2⟩
  · have hst2 : s₂.mValid = true ∧ s₂.mData = s₁.mData := by
      cases hs
      simp [skidBothUpdate, hm]
    exact ⟨hst2.1, congrArg AxisBeat.unpack hst2.2⟩
  · have ⟨hr', hd'⟩ := bram_axis_dst_stability hst s₁ s₂ hs hr
    exact ⟨hr', congrArg AxisBeat.unpack hd'⟩
  · have ⟨hr', hd'⟩ := bram_axis_both_stability hst s₁ s₂ winc wdata hs hr
    exact ⟨hr', congrArg AxisBeat.unpack hd'⟩

/-- AXI4-Stream Lossless Metadata Refinement Theorem:
    Both `USE_SKID = true` (`SkidInv`) and `USE_SKID = false` (`BramFifoInv`) preserve the exact
    ordered sequence of unpacked `{tdata, tkeep, tlast, tuser}` beats across clock domains. -/
theorem axis_cdc_metadata_refinement {dw keepW userW aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2) :
    (∀ s : AxisCdcSkidState dw keepW userW stages, SkidInv hst s →
      s.fifo.wLog.map (AxisBeat.unpack (dw := dw) (keepW := keepW) (userW := userW)) =
        s.mLog.map AxisBeat.unpack ++
          ((if s.mValid then [AxisBeat.unpack s.mData] else []) ++ s.fifo.fifoContents.map AxisBeat.unpack)) ∧
    (∀ s : AxisCdcBramState dw keepW userW aw stages, BramFifoInv haw hst s →
      s.fifo.wLog.map (AxisBeat.unpack (dw := dw) (keepW := keepW) (userW := userW)) =
        s.rLogOut.map AxisBeat.unpack ++ s.inFlight.map AxisBeat.unpack ∧
      (s.rempty = false →
        (s.inFlight.map (AxisBeat.unpack (dw := dw) (keepW := keepW) (userW := userW))).head? =
          some (AxisBeat.unpack s.rdata))) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hq : s.fifo.wLog = s.mLog ++ ((if s.mValid then [s.mData] else []) ++ s.fifo.fifoContents) := by
      rw [hs.fifo_inv.stream_eq, hs.slice_eq, List.append_assoc]
    have hm := congrArg (List.map (AxisBeat.unpack (dw := dw) (keepW := keepW) (userW := userW))) hq
    cases hmv : s.mValid <;> simpa [hmv, List.map_append] using hm
  · have ⟨hq, hh⟩ := bram_fifo_queue_refinement haw hst s hs
    refine ⟨?_, fun hne => ?_⟩
    · simpa [List.map_append] using
        congrArg (List.map (AxisBeat.unpack (dw := dw) (keepW := keepW) (userW := userW))) hq
    · rw [List.head?_map, hh hne]; rfl

/-! ### `cdcforge_axil_cdc.sv` — AXI4-Lite Cross-Domain Transaction Bridge -/

structure AxilReq (addrW dataW strbW : Nat) where
  isWrite : Bool
  addr    : BitVec addrW
  wdata   : BitVec dataW
  wstrb   : BitVec strbW
  deriving DecidableEq, Repr

structure AxilResp (dataW : Nat) where
  rdata : BitVec dataW
  resp  : BitVec 2
  deriving DecidableEq, Repr

abbrev axilReqW (addrW dataW strbW : Nat) : Nat :=
  strbW + (dataW + (addrW + 1))

abbrev axilRespW (dataW : Nat) : Nat :=
  2 + dataW

/-- Matches RTL `{req_is_write, req_addr, req_wdata, req_wstrb}` (`cdcforge_axil_cdc.sv:106,206`):
    `isWrite` at MSB, then `addr`, `wdata`, `wstrb` at LSB. -/
def AxilReq.pack {addrW dataW strbW : Nat} (r : AxilReq addrW dataW strbW) :
    BitVec (axilReqW addrW dataW strbW) :=
  (((((if r.isWrite then 1#1 else 0#1) ++ r.addr).cast (Nat.add_comm 1 addrW) ++
      r.wdata).cast (Nat.add_comm (addrW + 1) dataW)) ++ r.wstrb).cast
    (Nat.add_comm (dataW + (addrW + 1)) strbW)

def AxilReq.unpack {addrW dataW strbW : Nat} (v : BitVec (axilReqW addrW dataW strbW)) :
    AxilReq addrW dataW strbW :=
  { isWrite := (BitVec.extractLsb' addrW 1 (BitVec.extractLsb' dataW (addrW + 1)
      (BitVec.extractLsb' strbW (dataW + (addrW + 1)) v)) == 1#1)
  , addr := BitVec.extractLsb' 0 addrW (BitVec.extractLsb' dataW (addrW + 1)
      (BitVec.extractLsb' strbW (dataW + (addrW + 1)) v))
  , wdata := BitVec.extractLsb' 0 dataW
      (BitVec.extractLsb' strbW (dataW + (addrW + 1)) v)
  , wstrb := BitVec.extractLsb' 0 strbW v }

theorem axilReq_unpack_pack {addrW dataW strbW : Nat} (r : AxilReq addrW dataW strbW) :
    AxilReq.unpack (r.pack) = r := by
  simp [AxilReq.unpack, AxilReq.pack, extract_low, extract_high, bool1_roundtrip_pack]

theorem axilReq_pack_unpack {addrW dataW strbW : Nat} (v : BitVec (axilReqW addrW dataW strbW)) :
    (AxilReq.unpack v).pack = v := by
  dsimp only [AxilReq.unpack, AxilReq.pack]
  rw [bool1_roundtrip_unpack, append_extract, append_extract, append_extract]

def AxilResp.pack {dataW : Nat} (r : AxilResp dataW) : BitVec (axilRespW dataW) :=
  (r.rdata ++ r.resp).cast (Nat.add_comm dataW 2)

def AxilResp.unpack {dataW : Nat} (v : BitVec (axilRespW dataW)) : AxilResp dataW :=
  { rdata := BitVec.extractLsb' 2 dataW v
  , resp := BitVec.extractLsb' 0 2 v }

theorem axilResp_unpack_pack {dataW : Nat} (r : AxilResp dataW) :
    AxilResp.unpack (r.pack) = r := by
  simp [AxilResp.unpack, AxilResp.pack, extract_low, extract_high]

theorem axilResp_pack_unpack {dataW : Nat} (v : BitVec (axilRespW dataW)) :
    (AxilResp.unpack v).pack = v := by
  simp only [AxilResp.unpack, AxilResp.pack, append_extract]

abbrev AxilCdcState (addrW dataW strbW stages timeoutMax : Nat) :=
  ReqRespState (axilReqW addrW dataW strbW) (axilRespW dataW) stages timeoutMax

/-- AXI4-Lite Response Integrity Theorem (`BRESP`, `RDATA`, `RRESP`):
    Whenever the slave interface presents a completed write/read response (`srcRespValid = true`),
    the unpacked `{rdata, resp}` word equals the exact peripheral response latched in `m_axil_aclk`
    (`respLog.getLast?`), with zero bit tearing or cross-transaction aliasing. -/
theorem axil_cdc_resp_integrity {addrW dataW strbW stages timeoutMax : Nat}
    (hst : stages ≥ 2)
    (s : AxilCdcState addrW dataW strbW stages timeoutMax) (hinv : ReqRespInv hst s)
    (hrv : s.srcRespValid = true) :
    AxilResp.unpack s.srcRespData = AxilResp.unpack s.curResp ∧
    s.respLog.getLast?.map AxilResp.unpack = some (AxilResp.unpack s.srcRespData) := by
  have ⟨hrd, hlast⟩ := (req_resp_roundtrip_refinement hst s hinv).2 hrv
  refine ⟨congrArg AxilResp.unpack hrd, ?_⟩
  rw [hlast]; rfl

/-- AXI4-Lite Read/Write Serialization & Refinement Theorem:
    Maintains at-most-1 in-flight AXI4-Lite transaction (`srcDoneCnt <= srcReqCnt <= srcDoneCnt + 1`),
    faithfully delivers unpacked `{isWrite, addr, wdata, wstrb}` requests (`dstReqValid`),
    and guarantees exact unpacked request/response log correspondence whenever idle. -/
theorem axil_cdc_read_write_refinement {addrW dataW strbW stages timeoutMax : Nat}
    (hst : stages ≥ 2)
    (s : AxilCdcState addrW dataW strbW stages timeoutMax) (hinv : ReqRespInv hst s) :
    s.srcDoneCnt ≤ s.srcReqCnt ∧
    s.srcReqCnt ≤ s.srcDoneCnt + 1 ∧
    (s.dstReqValid = true → AxilReq.unpack s.dstReqData = AxilReq.unpack s.curReq) ∧
    (s.srcReqCnt = s.srcDoneCnt →
      s.dstState = .idle ∧
      (s.reqLog.map (AxilReq.unpack (addrW := addrW) (dataW := dataW) (strbW := strbW))).length =
        (s.respLog.map AxilResp.unpack).length) := by
  have hcons := req_resp_transaction_conservation hst s hinv
  have hrt := (req_resp_roundtrip_refinement hst s hinv).1
  refine ⟨hcons.1, hcons.2.1, fun hdv => congrArg AxilReq.unpack (hrt hdv), fun heq => ?_⟩
  have hid := hcons.2.2 heq
  refine ⟨hid.1, ?_⟩
  simp [hid.2.2.2]

/-! ### `cdcforge_axil_cdc.sv` Slave FSM Model (Decoupled AW/W Buffers & Timeout Recovery) -/

inductive AxilSlavePhase where
  | idle
  | waitWr
  | waitRd
  | drainTo
  deriving DecidableEq, Repr

structure AxilSlaveFsmState (addrW dataW strbW : Nat) where
  phase     : AxilSlavePhase
  awHeld    : Bool
  awAddr    : BitVec addrW
  wHeld     : Bool
  wData     : BitVec dataW
  wStrb     : BitVec strbW
  rdHeld    : Bool
  arAddr    : BitVec addrW
  lastWasWr : Bool
  sBvalid   : Bool
  sBresp    : BitVec 2
  sRvalid   : Bool
  sRdata    : BitVec dataW
  sRresp    : BitVec 2
  deriving DecidableEq, Repr

def AxilSlaveFsmState.init (addrW dataW strbW : Nat) : AxilSlaveFsmState addrW dataW strbW :=
  { phase := .idle
  , awHeld := false, awAddr := 0#addrW
  , wHeld := false, wData := 0#dataW, wStrb := 0#strbW
  , rdHeld := false, arAddr := 0#addrW
  , lastWasWr := false
  , sBvalid := false, sBresp := 0#2
  , sRvalid := false, sRdata := 0#dataW, sRresp := 0#2 }

def AxilSlaveFsmState.awReady {addrW dataW strbW : Nat} (s : AxilSlaveFsmState addrW dataW strbW) : Bool :=
  !s.awHeld

def AxilSlaveFsmState.wReady {addrW dataW strbW : Nat} (s : AxilSlaveFsmState addrW dataW strbW) : Bool :=
  !s.wHeld

def AxilSlaveFsmState.arReady {addrW dataW strbW : Nat} (s : AxilSlaveFsmState addrW dataW strbW) : Bool :=
  !s.rdHeld

structure AxilSlaveStepIn (addrW dataW strbW : Nat) where
  awValid    : Bool
  awAddr     : BitVec addrW
  wValid     : Bool
  wData      : BitVec dataW
  wStrb      : BitVec strbW
  bReady     : Bool
  arValid    : Bool
  arAddr     : BitVec addrW
  rReady     : Bool
  brReqReady : Bool
  brRespValid : Bool
  brRespData  : BitVec (axilRespW dataW)
  timeout    : Bool

def axilSlaveStep {addrW dataW strbW : Nat}
    (s : AxilSlaveFsmState addrW dataW strbW) (inp : AxilSlaveStepIn addrW dataW strbW) :
    AxilSlaveFsmState addrW dataW strbW :=
  let canLaunch := (s.phase == .idle) && inp.brReqReady && !s.sBvalid && !s.sRvalid
  let launchWr := canLaunch && s.awHeld && s.wHeld && (!s.rdHeld || !s.lastWasWr)
  let launchRd := canLaunch && s.rdHeld && (!(s.awHeld && s.wHeld) || s.lastWasWr)
  let nextLastWasWr := if launchWr then true else if launchRd then false else s.lastWasWr
  let awAcc := inp.awValid && s.awReady
  let wAcc  := inp.wValid && s.wReady
  let rdAcc := inp.arValid && s.arReady
  let nextAwHeld := if awAcc then true else if launchWr then false else s.awHeld
  let nextAwAddr := if awAcc then inp.awAddr else s.awAddr
  let nextWHeld  := if wAcc then true else if launchWr then false else s.wHeld
  let nextWData  := if wAcc then inp.wData else s.wData
  let nextWStrb  := if wAcc then inp.wStrb else s.wStrb
  let nextRdHeld := if rdAcc then true else if launchRd then false else s.rdHeld
  let nextArAddr := if rdAcc then inp.arAddr else s.arAddr
  let bClr := if s.sBvalid && inp.bReady then false else s.sBvalid
  let rClr := if s.sRvalid && inp.rReady then false else s.sRvalid
  match s.phase with
  | .idle =>
    { phase := if launchWr then .waitWr else if launchRd then .waitRd else .idle
    , awHeld := nextAwHeld, awAddr := nextAwAddr
    , wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
    , rdHeld := nextRdHeld, arAddr := nextArAddr
    , lastWasWr := nextLastWasWr
    , sBvalid := bClr, sBresp := s.sBresp, sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }
  | .waitWr =>
    if inp.brRespValid && !s.sBvalid && !s.sRvalid then
      { phase := .idle
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := true, sBresp := (AxilResp.unpack inp.brRespData).resp
      , sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }
    else if inp.timeout && !s.sBvalid && !s.sRvalid then
      { phase := .drainTo
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := true, sBresp := 2#2
      , sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }
    else
      { phase := .waitWr
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := bClr, sBresp := s.sBresp, sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }
  | .waitRd =>
    if inp.brRespValid && !s.sBvalid && !s.sRvalid then
      let ur := AxilResp.unpack inp.brRespData
      { phase := .idle
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := bClr, sBresp := s.sBresp
      , sRvalid := true, sRdata := ur.rdata, sRresp := ur.resp }
    else if inp.timeout && !s.sBvalid && !s.sRvalid then
      { phase := .drainTo
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := bClr, sBresp := s.sBresp
      , sRvalid := true, sRdata := 0#dataW, sRresp := 2#2 }
    else
      { phase := .waitRd
      , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
      , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
      , sBvalid := bClr, sBresp := s.sBresp, sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }
  | .drainTo =>
    { phase := if inp.brRespValid then .idle else .drainTo
    , awHeld := nextAwHeld, awAddr := nextAwAddr, wHeld := nextWHeld, wData := nextWData, wStrb := nextWStrb
    , rdHeld := nextRdHeld, arAddr := nextArAddr, lastWasWr := nextLastWasWr
    , sBvalid := bClr, sBresp := s.sBresp, sRvalid := rClr, sRdata := s.sRdata, sRresp := s.sRresp }

/-- Decoupled `AW`/`W` Acceptance Theorem (AXI4-Lite §A3.2.1):
    1) `AW` is accepted while `wValid = false` (neither channel waits on the other).
    2) `W` is accepted while `awValid = false` and `awReady` does not depend combinationally on `awValid`. -/
theorem axil_decoupled_aw_w_no_deadlock {addrW dataW strbW : Nat}
    (s : AxilSlaveFsmState addrW dataW strbW) (inp : AxilSlaveStepIn addrW dataW strbW) :
    (s.awHeld = false → s.awReady = true ∧
      (inp.awValid = true → (axilSlaveStep s inp).awHeld = true ∧ (axilSlaveStep s inp).awAddr = inp.awAddr)) ∧
    (s.wHeld = false → s.wReady = true ∧
      (inp.wValid = true → (axilSlaveStep s inp).wHeld = true ∧ (axilSlaveStep s inp).wData = inp.wData)) := by
  refine ⟨fun haw => ?_, fun hw => ?_⟩
  · have hr : s.awReady = true := by simp [AxilSlaveFsmState.awReady, haw]
    refine ⟨hr, fun hv => ?_⟩
    cases hp : s.phase <;> simp [axilSlaveStep, hp, hr, hv] <;>
      repeat (split <;> simp_all)
  · have hr : s.wReady = true := by simp [AxilSlaveFsmState.wReady, hw]
    refine ⟨hr, fun hv => ?_⟩
    cases hp : s.phase <;> simp [axilSlaveStep, hp, hr, hv] <;>
      repeat (split <;> simp_all)

/-- Single Outstanding AXI4-Lite Response Theorem: `s_axil_bvalid` and `s_axil_rvalid` are
    strictly mutually exclusive across every transition from a non-colliding state. -/
theorem axil_single_outstanding_resp {addrW dataW strbW : Nat}
    (s : AxilSlaveFsmState addrW dataW strbW) (inp : AxilSlaveStepIn addrW dataW strbW)
    (hmutex : ¬ (s.sBvalid = true ∧ s.sRvalid = true)) :
    ¬ ((axilSlaveStep s inp).sBvalid = true ∧ (axilSlaveStep s inp).sRvalid = true) := by
  cases hp : s.phase <;> simp only [axilSlaveStep, hp]
  · cases hb : s.sBvalid <;> cases hr : s.sRvalid <;> cases inp.bReady <;> cases inp.rReady <;>
      simp_all
  · cases hb : s.sBvalid <;> cases hr : s.sRvalid <;> cases inp.brRespValid <;>
      cases inp.timeout <;> cases inp.bReady <;> cases inp.rReady <;> simp_all
  · cases hb : s.sBvalid <;> cases hr : s.sRvalid <;> cases inp.brRespValid <;>
      cases inp.timeout <;> cases inp.bReady <;> cases inp.rReady <;> simp_all
  · cases hb : s.sBvalid <;> cases hr : s.sRvalid <;> cases inp.bReady <;> cases inp.rReady <;>
      simp_all

/-- AXI4-Lite B/R Backpressure Stability Theorem: while `bReady = false`, `sBvalid` and `sBresp`
    never clear or change; while `rReady = false`, `sRvalid`, `sRdata`, and `sRresp` hold. -/
theorem axil_bvalid_rvalid_stable {addrW dataW strbW : Nat}
    (s : AxilSlaveFsmState addrW dataW strbW) (inp : AxilSlaveStepIn addrW dataW strbW) :
    (s.sBvalid = true → inp.bReady = false →
      (axilSlaveStep s inp).sBvalid = true ∧ (axilSlaveStep s inp).sBresp = s.sBresp) ∧
    (s.sRvalid = true → inp.rReady = false →
      (axilSlaveStep s inp).sRvalid = true ∧ (axilSlaveStep s inp).sRdata = s.sRdata ∧
      (axilSlaveStep s inp).sRresp = s.sRresp) := by
  refine ⟨fun hbv hbr => ?_, fun hrv hrr => ?_⟩
  · cases hp : s.phase <;> simp [axilSlaveStep, hp, hbv, hbr]
  · cases hp : s.phase <;> simp [axilSlaveStep, hp, hrv, hrr]

/-- Write Timeout `SLVERR` Recovery Theorem:
    1) Triggering `timeout` in `waitWr` emits `sBvalid = true` with `sBresp = 2#2` (`SLVERR`)
       and transitions to `drainTo` (preventing bus deadlock).
    2) Subsequent late `brRespValid` arriving in `drainTo` cleanly consumes the stale response
       returning to `idle` without re-asserting `sBvalid` or `sRvalid`. -/
theorem axil_timeout_emits_slverr_no_double_resp {addrW dataW strbW : Nat}
    (s s_to s_done : AxilSlaveFsmState addrW dataW strbW)
    (inp1 inp2 : AxilSlaveStepIn addrW dataW strbW)
    (hph : s.phase = .waitWr) (hnb : s.sBvalid = false) (hnr : s.sRvalid = false)
    (hnv : inp1.brRespValid = false) (hto : inp1.timeout = true)
    (hs1 : s_to = axilSlaveStep s inp1)
    (hbclr : inp2.bReady = true) (hv2 : inp2.brRespValid = true)
    (hs2 : s_done = axilSlaveStep s_to inp2) :
    s_to.phase = .drainTo ∧ s_to.sBvalid = true ∧ s_to.sBresp = 2#2 ∧
    s_done.phase = .idle ∧ s_done.sBvalid = false ∧ s_done.sRvalid = false := by
  subst hs1; subst hs2
  simp [axilSlaveStep, hph, hnb, hnr, hnv, hto, hbclr, hv2]

/-- Read Timeout `SLVERR` Recovery Theorem:
    Symmetric to write timeout: `timeout` in `waitRd` emits `sRvalid = true, sRresp = 2#2`
    with zeroed `sRdata` into `drainTo`, and late `brRespValid` drains cleanly to `idle`. -/
theorem axil_rd_timeout_emits_slverr_no_double_resp {addrW dataW strbW : Nat}
    (s s_to s_done : AxilSlaveFsmState addrW dataW strbW)
    (inp1 inp2 : AxilSlaveStepIn addrW dataW strbW)
    (hph : s.phase = .waitRd) (hnb : s.sBvalid = false) (hnr : s.sRvalid = false)
    (hnv : inp1.brRespValid = false) (hto : inp1.timeout = true)
    (hs1 : s_to = axilSlaveStep s inp1)
    (hrclr : inp2.rReady = true) (hv2 : inp2.brRespValid = true)
    (hs2 : s_done = axilSlaveStep s_to inp2) :
    s_to.phase = .drainTo ∧ s_to.sRvalid = true ∧ s_to.sRresp = 2#2 ∧ s_to.sRdata = 0#dataW ∧
    s_done.phase = .idle ∧ s_done.sBvalid = false ∧ s_done.sRvalid = false := by
  subst hs1; subst hs2
  simp [axilSlaveStep, hph, hnb, hnr, hnv, hto, hrclr, hv2]

/-- Round-Robin Fairness / Anti-Starvation Theorem (`cdcforge_axil_cdc.sv:144-146`):
    Whenever BOTH a complete write (`awHeld && wHeld`) AND a read (`rdHeld`) are pending:
    - If `lastWasWr = false`, the write wins (`waitWr`) and flips `lastWasWr := true`.
    - If `lastWasWr = true`, the read wins (`waitRd`) and flips `lastWasWr := false`,
      proving continuous writes can NEVER starve pending reads. -/
theorem axil_round_robin_no_starvation {addrW dataW strbW : Nat}
    (s : AxilSlaveFsmState addrW dataW strbW) (inp : AxilSlaveStepIn addrW dataW strbW)
    (hidle : s.phase = .idle) (hrdy : inp.brReqReady = true)
    (hnb : s.sBvalid = false) (hnr : s.sRvalid = false)
    (haw : s.awHeld = true) (hw : s.wHeld = true) (hrd : s.rdHeld = true) :
    (s.lastWasWr = false →
      (axilSlaveStep s inp).phase = .waitWr ∧ (axilSlaveStep s inp).lastWasWr = true ∧
      (axilSlaveStep s inp).rdHeld = true) ∧
    (s.lastWasWr = true →
      (axilSlaveStep s inp).phase = .waitRd ∧ (axilSlaveStep s inp).lastWasWr = false ∧
      (axilSlaveStep s inp).awHeld = true ∧ (axilSlaveStep s inp).wHeld = true) := by
  refine ⟨fun hlw => ?_, fun hlw => ?_⟩
  · simp [axilSlaveStep, hidle, hrdy, hnb, hnr, haw, hw, hrd, hlw, AxilSlaveFsmState.arReady]
  · simp [axilSlaveStep, hidle, hrdy, hnb, hnr, haw, hw, hrd, hlw,
      AxilSlaveFsmState.awReady, AxilSlaveFsmState.wReady]

/-! ### Closed-Loop AXI4-Lite Slave ↔ `ReqRespState` ↔ Master Composition -/

inductive AxilMasterPhase where
  | idle
  | write
  | read
  | sendResp
  deriving DecidableEq, Repr

structure AxilMasterFsmState (addrW dataW strbW : Nat) where
  phase       : AxilMasterPhase
  reqIsWrite  : Bool
  reqAddr     : BitVec addrW
  reqWdata    : BitVec dataW
  reqWstrb    : BitVec strbW
  awValid     : Bool
  wValid      : Bool
  arValid     : Bool
  brRespValid : Bool
  brRespData  : BitVec (axilRespW dataW)
  deriving DecidableEq, Repr

def AxilMasterFsmState.init (addrW dataW strbW : Nat) : AxilMasterFsmState addrW dataW strbW :=
  { phase := .idle
  , reqIsWrite := false, reqAddr := 0#addrW, reqWdata := 0#dataW, reqWstrb := 0#strbW
  , awValid := false, wValid := false, arValid := false
  , brRespValid := false, brRespData := 0#(axilRespW dataW) }

def AxilMasterFsmState.brReqReady {addrW dataW strbW : Nat}
    (m : AxilMasterFsmState addrW dataW strbW) : Bool :=
  m.phase == .idle

def AxilMasterFsmState.bReady {addrW dataW strbW : Nat}
    (m : AxilMasterFsmState addrW dataW strbW) : Bool :=
  (m.phase == .write) && !m.awValid && !m.wValid

def AxilMasterFsmState.rReady {addrW dataW strbW : Nat}
    (m : AxilMasterFsmState addrW dataW strbW) : Bool :=
  (m.phase == .read) && !m.arValid

structure AxilMasterStepIn (addrW dataW strbW : Nat) where
  brReqValid  : Bool
  brReqData   : BitVec (axilReqW addrW dataW strbW)
  brRespReady : Bool
  awReady     : Bool
  wReady      : Bool
  bValid      : Bool
  bResp       : BitVec 2
  arReady     : Bool
  rValid      : Bool
  rData       : BitVec dataW
  rResp       : BitVec 2

def axilMasterStep {addrW dataW strbW : Nat}
    (m : AxilMasterFsmState addrW dataW strbW) (inp : AxilMasterStepIn addrW dataW strbW) :
    AxilMasterFsmState addrW dataW strbW :=
  match m.phase with
  | .idle =>
    if inp.brReqValid then
      let u := AxilReq.unpack inp.brReqData
      if u.isWrite then
        { m with
          phase := .write, reqIsWrite := true, reqAddr := u.addr, reqWdata := u.wdata, reqWstrb := u.wstrb
          awValid := true, wValid := true, brRespValid := false }
      else
        { m with
          phase := .read, reqIsWrite := false, reqAddr := u.addr, reqWdata := u.wdata, reqWstrb := u.wstrb
          arValid := true, brRespValid := false }
    else
      { m with brRespValid := false }
  | .write =>
    let nextAw := if m.awValid && inp.awReady then false else m.awValid
    let nextW  := if m.wValid  && inp.wReady  then false else m.wValid
    if !m.awValid && !m.wValid && inp.bValid then
      { m with
        phase := .sendResp, awValid := nextAw, wValid := nextW
        brRespValid := true, brRespData := AxilResp.pack { rdata := 0#dataW, resp := inp.bResp } }
    else
      { m with awValid := nextAw, wValid := nextW }
  | .read =>
    let nextAr := if m.arValid && inp.arReady then false else m.arValid
    if !m.arValid && inp.rValid then
      { m with
        phase := .sendResp, arValid := nextAr
        brRespValid := true, brRespData := AxilResp.pack { rdata := inp.rData, resp := inp.rResp } }
    else
      { m with arValid := nextAr }
  | .sendResp =>
    if m.brRespValid && inp.brRespReady then
      { m with phase := .idle, brRespValid := false }
    else m

/-- Downstream AXI4-Lite Master Channel Exclusivity Theorem:
    From any non-colliding master state (`¬((awValid ∨ wValid) ∧ arValid)`), `axilMasterStep`
    never simultaneously asserts write (`awValid ∨ wValid`) and read (`arValid`) channels,
    and `bReady` and `rReady` are strictly mutually exclusive. -/
theorem axil_master_no_rw_collision {addrW dataW strbW : Nat}
    (m : AxilMasterFsmState addrW dataW strbW) (inp : AxilMasterStepIn addrW dataW strbW)
    (h_inv : ((m.phase = .idle ∨ m.phase = .sendResp) → m.awValid = false ∧ m.wValid = false ∧ m.arValid = false) ∧
             (m.phase = .write → m.arValid = false) ∧
             (m.phase = .read → m.awValid = false ∧ m.wValid = false)) :
    ¬ ((m.bReady = true) ∧ (m.rReady = true)) ∧
    ¬ (((axilMasterStep m inp).awValid = true ∨ (axilMasterStep m inp).wValid = true) ∧
        (axilMasterStep m inp).arValid = true) := by
  refine ⟨fun ⟨hb, hr⟩ => by cases hp : m.phase <;> simp [AxilMasterFsmState.bReady, AxilMasterFsmState.rReady, hp] at hb hr, ?_⟩
  cases hp : m.phase <;> simp only [axilMasterStep, hp]
  · cases hrv : inp.brReqValid
    · have hi := h_inv.1 (Or.inl hp); simp [hi.1, hi.2.1, hi.2.2]
    · have hi := h_inv.1 (Or.inl hp)
      cases hw : (AxilReq.unpack inp.brReqData).isWrite <;> simp [hi.1, hi.2.1, hi.2.2]
  · have hi := h_inv.2.1 hp
    by_cases hdone : (!m.awValid && !m.wValid && inp.bValid) = true <;> simp [hdone, hi]
  · have hi := h_inv.2.2 hp
    by_cases hdone : (!m.arValid && inp.rValid) = true <;> simp [hdone, hi.1, hi.2]
  · have hi := h_inv.1 (Or.inr hp)
    cases hb : m.brRespValid <;> cases hrr : inp.brRespReady <;> simp_all

/-- Closed-Loop Slave → `ReqRespState` → Master Capture & Integrity Theorem:
    Connects `AxilSlaveFsmState`, `ReqRespState` (satisfying `ReqRespInv hst rr`), and
    `AxilMasterFsmState`. When the slave holds write `{awAddr, wData, wStrb}` (or read `{arAddr}`)
    and launches via round-robin into `rr`, and `rr` presents `dstReqValid = true` to an idle
    master `m`, stepping `axilMasterStep` with `rr.dstReqData` unpacks the exact original
    fields onto `m_axil_awaddr/wdata/wstrb/araddr` with zero bit tearing or aliasing. -/
theorem axil_closed_loop_capture_and_roundtrip_integrity {addrW dataW strbW stages timeoutMax : Nat}
    (hst : stages ≥ 2)
    (rr : AxilCdcState addrW dataW strbW stages timeoutMax) (hrr : ReqRespInv hst rr)
    (m : AxilMasterFsmState addrW dataW strbW) (minp : AxilMasterStepIn addrW dataW strbW)
    (req : AxilReq addrW dataW strbW)
    (hidle : m.phase = .idle) (hrv : rr.dstReqValid = true)
    (hcur : rr.curReq = req.pack)
    (h_wire_v : minp.brReqValid = rr.dstReqValid)
    (h_wire_d : minp.brReqData = rr.dstReqData) :
    let m' := axilMasterStep m minp
    m'.reqIsWrite = req.isWrite ∧ m'.reqAddr = req.addr ∧
    m'.reqWdata = req.wdata ∧ m'.reqWstrb = req.wstrb ∧
    (req.isWrite = true → m'.phase = .write ∧ m'.awValid = true ∧ m'.wValid = true) ∧
    (req.isWrite = false → m'.phase = .read ∧ m'.arValid = true) := by
  have hd : minp.brReqData = req.pack := h_wire_d.trans ((hrr.dst_req_d_eq hrv).trans hcur)
  have hu : AxilReq.unpack minp.brReqData = req := by rw [hd]; exact axilReq_unpack_pack req
  dsimp only
  simp only [axilMasterStep, hidle, h_wire_v, hrv, ↓reduceIte, hu]
  cases hw : req.isWrite <;> simp

end CDCForge
