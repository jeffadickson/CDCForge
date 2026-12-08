/-
  CDCForge.ReqResp — Bidirectional Request/Response CSR CDC Bridge
  (`rtl/cdcforge_req_resp.sv` and `contracts/cdcforge_req_resp.vfc`).

  Covers ALL request widths `reqW`, response widths `respW`, synchronizer depths
  `stages >= 2`, and watchdog thresholds `timeoutMax : Nat` under arbitrary async
  dual-clock interleavings (`srcTick`, `dstTick`, `bothTick`, `rstBoth`).

  Proves:
  - Inductive 4-phase roundtrip invariant preservation (`req_resp_inv_preserved`)
  - Forward quiescence (`req_hold_quiescent_at_dst`): `reqHold` cannot mutate while
    destination is holding/processing a request (`dstState ≠ idle`)
  - Return quiescence (`resp_hold_quiescent_at_src`): `respHold` cannot mutate while
    source captures the returning response (`srcWaitAck ∧ tog == ackSync`)
  - At-most-1 in-flight transaction conservation & FIFO roundtrip refinement
  - Watchdog alarm preservation (`req_resp_timeout_preserves_inv`)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.McpReg
import CDCForge.DualResetSync

namespace CDCForge

inductive ReqRespDstState where
  | idle
  | waitReq
  | waitResp
  deriving DecidableEq, Repr

structure ReqRespState (reqW respW stages timeoutMax : Nat) where
  srcRstN      : Bool
  dstRstN      : Bool
  reqHold      : BitVec reqW
  respHold     : BitVec respW
  srcReqTog    : Bool
  reqWire      : BoolWire
  reqSync      : Fin stages → Bool
  srcWaitAck   : Bool
  srcRespValid : Bool
  srcRespData  : BitVec respW
  srcTimeout   : Bool
  toCnt        : Nat
  dstState     : ReqRespDstState
  dstReqValid  : Bool
  dstReqData   : BitVec reqW
  dstAckTog    : Bool
  ackWire      : BoolWire
  ackSync      : Fin stages → Bool
  -- Unwrapped monotonic phase ghost counters & roundtrip logs
  srcReqCnt    : Nat
  reqSyncCnt   : Fin stages → Nat
  dstReqCnt    : Nat
  dstAckCnt    : Nat
  ackSyncCnt   : Fin stages → Nat
  srcRespCnt   : Nat
  srcDoneCnt   : Nat
  curReq       : BitVec reqW
  curResp      : BitVec respW
  reqLog       : List (BitVec reqW)
  dstReqLog    : List (BitVec reqW)
  respLog      : List (BitVec respW)

def ReqRespState.srcReqReady {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  s.srcRstN && !s.srcWaitAck && !s.srcRespValid &&
    !(s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩)

def ReqRespState.dstReqSync {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  s.reqSync ⟨stages - 1, by omega⟩

def ReqRespState.dstReqPending {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  s.dstReqSync hst != s.dstAckTog

def ReqRespState.dstRespReady {reqW respW stages timeoutMax : Nat}
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  (s.dstState == .waitResp) && s.dstRstN

def ReqRespState.init (reqW respW stages timeoutMax : Nat)
    (initReq : BitVec reqW := 0#reqW) (initResp : BitVec respW := 0#respW)
    (srcRst dstRst : Bool := true) : ReqRespState reqW respW stages timeoutMax :=
  { srcRstN := srcRst
  , dstRstN := dstRst
  , reqHold := initReq
  , respHold := initResp
  , srcReqTog := false
  , reqWire := BoolWire.init false
  , reqSync := fun _ => false
  , srcWaitAck := false
  , srcRespValid := false
  , srcRespData := 0#respW
  , srcTimeout := false
  , toCnt := 0
  , dstState := .idle
  , dstReqValid := false
  , dstReqData := 0#reqW
  , dstAckTog := false
  , ackWire := BoolWire.init false
  , ackSync := fun _ => false
  , srcReqCnt := 0
  , reqSyncCnt := fun _ => 0
  , dstReqCnt := 0
  , dstAckCnt := 0
  , ackSyncCnt := fun _ => 0
  , srcRespCnt := 0
  , srcDoneCnt := 0
  , curReq := initReq
  , curResp := initResp
  , reqLog := []
  , dstReqLog := []
  , respLog := [] }

structure ReqRespSrcIn (reqW : Nat) where
  reqValid  : Bool
  reqData   : BitVec reqW
  respReady : Bool
  deriving DecidableEq, Repr

structure ReqRespDstIn (respW : Nat) where
  reqReady  : Bool
  respValid : Bool
  respData  : BitVec respW
  deriving DecidableEq, Repr

def rrAckEq {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  !(s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩)

def rrAcc {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespSrcIn reqW) : Bool :=
  inp.reqValid && s.srcReqReady hst

def rrCap {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespSrcIn reqW) : Bool :=
  !(rrAcc hst s inp) && s.srcWaitAck && rrAckEq hst s

def rrRet {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespSrcIn reqW) : Bool :=
  !(rrAcc hst s inp) && !(rrCap hst s inp) && s.srcRespValid && inp.respReady

def rrStart {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Bool :=
  (s.dstState == .idle) && s.dstReqPending hst

def rrAccDst {reqW respW stages timeoutMax : Nat}
    (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespDstIn respW) : Bool :=
  (s.dstState == .waitReq) && s.dstReqValid && inp.reqReady

def rrSend {reqW respW stages timeoutMax : Nat}
    (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespDstIn respW) : Bool :=
  (s.dstState == .waitResp) && inp.respValid

def reqRespSrcUpdate {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax)
    (inp : ReqRespSrcIn reqW) (qAck0 : Bool) : ReqRespState reqW respW stages timeoutMax :=
  let accReq := rrAcc hst s inp
  let capResp := rrCap hst s inp
  let retResp := rrRet hst s inp
  let nextTog := if accReq then !s.srcReqTog else s.srcReqTog
  let nextHold := if accReq then inp.reqData else s.reqHold
  let nextWait := if accReq then true else if capResp then false else s.srcWaitAck
  let nextRValid := if accReq then s.srcRespValid else if capResp then true else if retResp then false else s.srcRespValid
  let nextRData := if capResp then s.respHold else s.srcRespData
  let nextToCnt :=
    if timeoutMax == 0 then 0
    else if accReq then 0
    else if s.srcWaitAck && (s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩) then
      if s.toCnt = timeoutMax then s.toCnt else s.toCnt + 1
    else 0
  let nextTimeout :=
    if timeoutMax == 0 then false
    else if accReq then false
    else if s.srcWaitAck && (s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩) && (s.toCnt == timeoutMax) then true
    else s.srcTimeout
  let nextAck0 := resolveStage0Cnt s.ackWire s.dstAckCnt qAck0
  { s with
    reqHold := nextHold
    srcReqTog := nextTog
    reqWire := s.reqWire.launch nextTog
    srcWaitAck := nextWait
    srcRespValid := nextRValid
    srcRespData := nextRData
    srcTimeout := nextTimeout
    toCnt := nextToCnt
    ackWire := s.ackWire.settle
    ackSync := shiftStage qAck0 s.ackSync
    srcReqCnt := if accReq then s.srcReqCnt + 1 else s.srcReqCnt
    ackSyncCnt := shiftStage nextAck0 s.ackSyncCnt
    srcRespCnt := if capResp then s.srcRespCnt + 1 else s.srcRespCnt
    srcDoneCnt := if retResp then s.srcDoneCnt + 1 else s.srcDoneCnt
    curReq := if accReq then inp.reqData else s.curReq
    reqLog := if accReq then s.reqLog ++ [inp.reqData] else s.reqLog }

def reqRespDstUpdate {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax)
    (inp : ReqRespDstIn respW) (qReq0 : Bool) : ReqRespState reqW respW stages timeoutMax :=
  let startReq := rrStart hst s
  let accReq := rrAccDst s inp
  let sendResp := rrSend s inp
  let nextReq0 := resolveStage0Cnt s.reqWire s.srcReqCnt qReq0
  let nextState : ReqRespDstState :=
    if startReq then .waitReq
    else if accReq then .waitResp
    else if sendResp then .idle
    else s.dstState
  let nextDstReqV :=
    if startReq then true
    else if accReq then false
    else s.dstReqValid
  let nextDstReqD := if startReq then s.reqHold else s.dstReqData
  let nextRespH := if sendResp then inp.respData else s.respHold
  let nextAckTog := if sendResp then s.dstReqSync hst else s.dstAckTog
  { s with
    reqWire := s.reqWire.settle
    reqSync := shiftStage qReq0 s.reqSync
    respHold := nextRespH
    dstState := nextState
    dstReqValid := nextDstReqV
    dstReqData := nextDstReqD
    dstAckTog := nextAckTog
    ackWire := s.ackWire.launch nextAckTog
    reqSyncCnt := shiftStage nextReq0 s.reqSyncCnt
    dstReqCnt := if startReq then s.dstReqCnt + 1 else s.dstReqCnt
    dstAckCnt := if sendResp then s.dstAckCnt + 1 else s.dstAckCnt
    curResp := if sendResp then inp.respData else s.curResp
    dstReqLog := if startReq then s.dstReqLog ++ [s.reqHold] else s.dstReqLog
    respLog := if sendResp then s.respLog ++ [inp.respData] else s.respLog }

def reqRespBothUpdate {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax)
    (sinp : ReqRespSrcIn reqW) (dinp : ReqRespDstIn respW)
    (qReq0 qAck0 : Bool) : ReqRespState reqW respW stages timeoutMax :=
  let s' := reqRespSrcUpdate hst s sinp qAck0
  let d' := reqRespDstUpdate hst s dinp qReq0
  { d' with
    reqHold := s'.reqHold
    srcReqTog := s'.srcReqTog
    reqWire := (s.reqWire.settle).launch s'.srcReqTog
    srcWaitAck := s'.srcWaitAck
    srcRespValid := s'.srcRespValid
    srcRespData := s'.srcRespData
    srcTimeout := s'.srcTimeout
    toCnt := s'.toCnt
    ackWire := (s.ackWire.settle).launch d'.dstAckTog
    ackSync := s'.ackSync
    srcReqCnt := s'.srcReqCnt
    ackSyncCnt := s'.ackSyncCnt
    srcRespCnt := s'.srcRespCnt
    srcDoneCnt := s'.srcDoneCnt
    curReq := s'.curReq
    reqLog := s'.reqLog }

inductive ReqRespEvent (reqW respW : Nat) where
  | srcTick (inp : ReqRespSrcIn reqW)
  | dstTick (inp : ReqRespDstIn respW)
  | bothTick (sinp : ReqRespSrcIn reqW) (dinp : ReqRespDstIn respW)
  | rstBoth (initReq : BitVec reqW) (initResp : BitVec respW)
  deriving DecidableEq, Repr

inductive ReqRespStep {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2) :
    ReqRespState reqW respW stages timeoutMax → ReqRespEvent reqW respW →
    ReqRespState reqW respW stages timeoutMax → Prop where
  | srcTick (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespSrcIn reqW)
      (qAck0 : Bool) (h_rst : s.srcRstN = true) (h_ack : s.ackWire.sample qAck0) :
      ReqRespStep hst s (.srcTick inp) (reqRespSrcUpdate hst s inp qAck0)
  | dstTick (s : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespDstIn respW)
      (qReq0 : Bool) (h_rst : s.dstRstN = true) (h_req : s.reqWire.sample qReq0) :
      ReqRespStep hst s (.dstTick inp) (reqRespDstUpdate hst s inp qReq0)
  | bothTick (s : ReqRespState reqW respW stages timeoutMax)
      (sinp : ReqRespSrcIn reqW) (dinp : ReqRespDstIn respW) (qReq0 qAck0 : Bool)
      (h_srst : s.srcRstN = true) (h_drst : s.dstRstN = true)
      (h_req : s.reqWire.sample qReq0) (h_ack : s.ackWire.sample qAck0) :
      ReqRespStep hst s (.bothTick sinp dinp) (reqRespBothUpdate hst s sinp dinp qReq0 qAck0)
  | rstBoth (s : ReqRespState reqW respW stages timeoutMax)
      (initReq : BitVec reqW) (initResp : BitVec respW) :
      ReqRespStep hst s (.rstBoth initReq initResp)
        (ReqRespState.init reqW respW stages timeoutMax initReq initResp true true)

structure ReqRespInv {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) : Prop where
  stog : s.srcReqTog = parityBit s.srcReqCnt
  rs   : ∀ i : Fin stages, s.reqSync i = parityBit (s.reqSyncCnt i)
  dtog : s.dstAckTog = parityBit s.dstAckCnt
  as_eq : ∀ i : Fin stages, s.ackSync i = parityBit (s.ackSyncCnt i)
  rwv : s.reqWire.val = s.srcReqTog
  rwp : ∀ old, s.reqWire.pendingOld = some old →
    0 < s.srcReqCnt ∧ old = parityBit (s.srcReqCnt - 1) ∧ s.reqSyncCnt ⟨0, by omega⟩ ≤ s.srcReqCnt - 1
  awv : s.ackWire.val = s.dstAckTog
  awp : ∀ old, s.ackWire.pendingOld = some old →
    0 < s.dstAckCnt ∧ old = parityBit (s.dstAckCnt - 1) ∧ s.ackSyncCnt ⟨0, by omega⟩ ≤ s.dstAckCnt - 1
  rmono : ∀ i j : Fin stages, i.val ≤ j.val → s.reqSyncCnt j ≤ s.reqSyncCnt i
  amono : ∀ i j : Fin stages, i.val ≤ j.val → s.ackSyncCnt j ≤ s.ackSyncCnt i
  done_le_resp  : s.srcDoneCnt ≤ s.srcRespCnt
  resp_le_ackS  : s.srcRespCnt ≤ s.ackSyncCnt ⟨stages - 1, by omega⟩
  ackS0_le_dack : s.ackSyncCnt ⟨0, by omega⟩ ≤ s.dstAckCnt
  dack_le_dreq  : s.dstAckCnt ≤ s.dstReqCnt
  dreq_le_reqS  : s.dstReqCnt ≤ s.reqSyncCnt ⟨stages - 1, by omega⟩
  reqS0_le_sreq : s.reqSyncCnt ⟨0, by omega⟩ ≤ s.srcReqCnt
  sreq_le_succ  : s.srcReqCnt ≤ s.srcDoneCnt + 1
  wait_ack_iff : s.srcWaitAck = true ↔ s.srcRespCnt < s.srcReqCnt
  resp_v_iff   : s.srcRespValid = true ↔ s.srcDoneCnt < s.srcRespCnt
  dst_idle_iff : s.dstState = .idle ↔ s.dstAckCnt = s.dstReqCnt
  dst_req_lt   : s.dstState ≠ .idle → s.dstAckCnt + 1 = s.dstReqCnt
  dst_req_v_eq : s.dstReqValid = true ↔ s.dstState = .waitReq
  dst_req_d_eq : s.dstReqValid = true → s.dstReqData = s.curReq
  req_hold_eq  : s.dstAckCnt < s.srcReqCnt → s.reqHold = s.curReq
  resp_hold_eq : s.srcRespCnt < s.dstAckCnt → s.respHold = s.curResp
  src_rdata_eq : s.srcRespValid = true → s.srcRespData = s.curResp
  req_log_eq      : s.reqLog.length = s.srcReqCnt
  dst_req_log_eq  : s.dstReqLog.length = s.dstReqCnt
  dst_req_last_ok : s.dstReqCnt = s.srcReqCnt → 0 < s.dstReqCnt → s.dstReqLog.getLast? = some s.curReq
  resp_log_eq     : s.respLog.length = s.dstAckCnt
  resp_last_ok    : 0 < s.dstAckCnt → s.respLog.getLast? = some s.curResp
  to_cnt_le       : s.toCnt ≤ timeoutMax
  zero_to_quiet   : timeoutMax = 0 → s.srcTimeout = false

theorem req_resp_inv_init (reqW respW stages timeoutMax : Nat) (hst : stages ≥ 2)
    (initReq : BitVec reqW := 0#reqW) (initResp : BitVec respW := 0#respW)
    (srcRst dstRst : Bool := true) :
    ReqRespInv hst (ReqRespState.init reqW respW stages timeoutMax initReq initResp srcRst dstRst) :=
  { stog := rfl
  , rs := fun _ => rfl
  , dtog := rfl
  , as_eq := fun _ => rfl
  , rwv := rfl
  , rwp := fun _ h => by simp [ReqRespState.init, BoolWire.init] at h
  , awv := rfl
  , awp := fun _ h => by simp [ReqRespState.init, BoolWire.init] at h
  , rmono := fun _ _ _ => Nat.le_refl _
  , amono := fun _ _ _ => Nat.le_refl _
  , done_le_resp := Nat.le_refl _
  , resp_le_ackS := Nat.le_refl _
  , ackS0_le_dack := Nat.le_refl _
  , dack_le_dreq := Nat.le_refl _
  , dreq_le_reqS := Nat.le_refl _
  , reqS0_le_sreq := Nat.le_refl _
  , sreq_le_succ := by simp [ReqRespState.init]
  , wait_ack_iff := by simp [ReqRespState.init]
  , resp_v_iff := by simp [ReqRespState.init]
  , dst_idle_iff := by simp [ReqRespState.init]
  , dst_req_lt := fun h => absurd rfl h
  , dst_req_v_eq := by simp [ReqRespState.init]
  , dst_req_d_eq := fun h => by simp [ReqRespState.init] at h
  , req_hold_eq := fun h => by simp [ReqRespState.init] at h
  , resp_hold_eq := fun h => by simp [ReqRespState.init] at h
  , src_rdata_eq := fun h => by simp [ReqRespState.init] at h
  , req_log_eq := rfl
  , dst_req_log_eq := rfl
  , dst_req_last_ok := fun _ h => by simp [ReqRespState.init] at h
  , resp_log_eq := rfl
  , resp_last_ok := fun h => by simp [ReqRespState.init] at h
  , to_cnt_le := Nat.zero_le _
  , zero_to_quiet := fun _ => rfl }

private theorem getLast?_append_rr {α : Type} {xs : List α} {x : α} :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => simp
  | cons _ ys ih =>
    cases ys with
    | nil => simp
    | cons _ _ => simpa [List.cons_append] using ih

private theorem shift_parity_rr {stages : Nat} (q0 : Bool) (sync : Fin stages → Bool)
    (n0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = parityBit n0) (hs : ∀ i : Fin stages, sync i = parityBit (cnt i)) :
    ∀ i : Fin stages, shiftStage q0 sync i = parityBit (shiftStage n0 cnt i) := by
  intro i
  by_cases hi0 : i.val = 0
  · simp [hi0, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

private theorem shift_mono_rr {stages : Nat} (n0 : Nat) (cnt : Fin stages → Nat)
    (hmono : ∀ i j : Fin stages, i.val ≤ j.val → cnt j ≤ cnt i)
    (hhead : ∀ j : Fin stages, cnt j ≤ n0) :
    ∀ i j : Fin stages, i.val ≤ j.val → shiftStage n0 cnt j ≤ shiftStage n0 cnt i := by
  intro i j hij
  by_cases hi0 : i.val = 0
  · rw [shiftStage_zero _ _ _ hi0]
    by_cases hj0 : j.val = 0
    · rw [shiftStage_zero _ _ _ hj0]; exact Nat.le_refl _
    · rw [shiftStage_pos _ _ _ (by omega)]; exact hhead ⟨j.val - 1, by omega⟩
  · have hj0 : j.val ≠ 0 := by omega
    rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)

private theorem ackS_le_sreq {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    s.ackSyncCnt ⟨stages - 1, by omega⟩ ≤ s.srcReqCnt := by
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.ackS0_le_dack; have := hinv.dack_le_dreq
  have := hinv.dreq_le_reqS; have := hinv.reqS0_le_sreq
  omega

private theorem reqS_le_dack1 {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    s.reqSyncCnt ⟨stages - 1, by omega⟩ ≤ s.dstAckCnt + 1 := by
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.ackS0_le_dack
  have := hinv.reqS0_le_sreq; have := hinv.sreq_le_succ
  omega

private theorem rr_ack_eq_iff {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    rrAckEq hst s = true ↔ s.srcReqCnt = s.ackSyncCnt ⟨stages - 1, by omega⟩ := by
  unfold rrAckEq
  rw [hinv.stog, hinv.as_eq ⟨stages - 1, by omega⟩]
  have hle := ackS_le_sreq hst s hinv
  have hup : s.srcReqCnt ≤ s.ackSyncCnt ⟨stages - 1, by omega⟩ + 1 := by
    have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.sreq_le_succ; omega
  have hp := parityBit_eq_of_le_succ hle hup
  cases hb1 : parityBit s.srcReqCnt <;> cases hb2 : parityBit (s.ackSyncCnt ⟨stages - 1, by omega⟩) <;>
    simp_all <;> omega

private theorem rr_dst_pend_iff {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    s.dstReqPending hst = true ↔ s.reqSyncCnt ⟨stages - 1, by omega⟩ = s.dstAckCnt + 1 := by
  unfold ReqRespState.dstReqPending ReqRespState.dstReqSync
  rw [hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog]
  have hle : s.dstAckCnt ≤ s.reqSyncCnt ⟨stages - 1, by omega⟩ := by
    have := hinv.dack_le_dreq; have := hinv.dreq_le_reqS; omega
  have hup := reqS_le_dack1 hst s hinv
  have hp := parityBit_eq_of_le_succ hle hup
  cases hb1 : parityBit (s.reqSyncCnt ⟨stages - 1, by omega⟩) <;>
  cases hb2 : parityBit s.dstAckCnt <;>
    simp_all <;> omega

private theorem rr_launch_toggle_ok (w : BoolWire) (stog : Bool) (n c0 : Nat)
    (hwv : w.val = stog) (hwtog : stog = parityBit n)
    (hwp : ∀ old, w.pendingOld = some old → 0 < n ∧ old = parityBit (n - 1) ∧ c0 ≤ n - 1)
    (hc0 : c0 ≤ n) (acc : Bool) (hnone : acc = true → w.pendingOld = none) :
    let nextTog := if acc then !stog else stog
    let nextN := if acc then n + 1 else n
    nextTog = parityBit nextN ∧
    (w.launch nextTog).val = nextTog ∧
    (∀ old, (w.launch nextTog).pendingOld = some old →
      0 < nextN ∧ old = parityBit (nextN - 1) ∧ c0 ≤ nextN - 1) := by
  cases acc with
  | false =>
    refine ⟨hwtog, by simp, ?_⟩
    intro old hold
    dsimp at hold ⊢
    unfold BoolWire.launch at hold
    rw [hwv] at hold
    simp only [beq_self_eq_true, ↓reduceIte] at hold
    exact hwp old hold
  | true =>
    refine ⟨by simp [hwtog, parityBit_succ], by simp, ?_⟩
    intro old hold
    have hp0 := hnone rfl
    dsimp at hold ⊢
    unfold BoolWire.launch at hold
    rw [hp0, hwv] at hold
    cases stog <;> simp at hold <;> rw [hold, ← hwtog] <;> exact ⟨by omega, rfl, by omega⟩

private theorem rr_settle_launch_ok (w : BoolWire) (stog : Bool) (n c0' : Nat)
    (hwv : w.val = stog) (hwtog : stog = parityBit n)
    (acc : Bool) (hc0_next : c0' ≤ n) :
    let nextTog := if acc then !stog else stog
    let nextN := if acc then n + 1 else n
    nextTog = parityBit nextN ∧
    ((w.settle).launch nextTog).val = nextTog ∧
    (∀ old, ((w.settle).launch nextTog).pendingOld = some old →
      0 < nextN ∧ old = parityBit (nextN - 1) ∧ c0' ≤ nextN - 1) := by
  cases acc with
  | false =>
    refine ⟨hwtog, by simp, ?_⟩
    intro old hold
    dsimp at hold ⊢
    unfold BoolWire.launch at hold
    rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hwv] at hold
    simp only [beq_self_eq_true, ↓reduceIte] at hold
    cases hold
  | true =>
    refine ⟨by simp [hwtog, parityBit_succ], by simp, ?_⟩
    intro old hold
    dsimp at hold ⊢
    unfold BoolWire.launch at hold
    rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hwv] at hold
    cases stog <;> simp at hold <;> rw [hold, ← hwtog] <;> exact ⟨by omega, rfl, by omega⟩

private theorem src_acc_phase {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s)
    (hready : s.srcReqReady hst = true) :
    s.srcWaitAck = false ∧ s.srcRespValid = false ∧
    s.srcReqCnt = s.srcDoneCnt ∧
    s.srcReqCnt = s.srcRespCnt ∧
    s.srcReqCnt = s.ackSyncCnt ⟨stages - 1, by omega⟩ ∧
    s.srcReqCnt = s.dstAckCnt ∧
    s.srcReqCnt = s.dstReqCnt ∧
    s.dstState = .idle := by
  unfold ReqRespState.srcReqReady at hready
  have hnw : s.srcWaitAck = false := by cases h : s.srcWaitAck <;> simp_all
  have hnr : s.srcRespValid = false := by cases h : s.srcRespValid <;> simp_all
  have haeq : rrAckEq hst s = true := by
    unfold rrAckEq
    cases h : s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩ <;> simp_all
  have h_req_ackS := (rr_ack_eq_iff hst s hinv).mp haeq
  have h1 : ¬ (s.srcRespCnt < s.srcReqCnt) := fun h => by
    have := hinv.wait_ack_iff.mpr h; rw [this] at hnw; cases hnw
  have h2 : ¬ (s.srcDoneCnt < s.srcRespCnt) := fun h => by
    have := hinv.resp_v_iff.mpr h; rw [this] at hnr; cases hnr
  have h_am := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_rm := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.ackS0_le_dack
  have := hinv.dack_le_dreq; have := hinv.dreq_le_reqS; have := hinv.reqS0_le_sreq
  have h_dack_dreq : s.dstAckCnt = s.dstReqCnt := by omega
  exact ⟨hnw, hnr, by omega, by omega, h_req_ackS, by omega, by omega,
    hinv.dst_idle_iff.mpr h_dack_dreq⟩

private theorem src_cap_phase {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s)
    (hw : s.srcWaitAck = true) (haeq : rrAckEq hst s = true) :
    s.srcRespCnt + 1 = s.srcReqCnt ∧
    s.srcDoneCnt = s.srcRespCnt ∧
    s.srcRespValid = false ∧
    s.dstAckCnt = s.srcReqCnt ∧
    s.dstReqCnt = s.srcReqCnt ∧
    s.dstState = .idle ∧
    s.srcReqCnt = s.ackSyncCnt ⟨stages - 1, by omega⟩ := by
  have hlt := hinv.wait_ack_iff.mp hw
  have heq := (rr_ack_eq_iff hst s hinv).mp haeq
  have h_am := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_rm := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.ackS0_le_dack
  have := hinv.dack_le_dreq; have := hinv.dreq_le_reqS; have := hinv.reqS0_le_sreq
  have := hinv.sreq_le_succ
  have h_dr : s.srcDoneCnt = s.srcRespCnt := by omega
  have h_rvf : s.srcRespValid = false := by
    cases hv : s.srcRespValid with
    | false => rfl
    | true => have := hinv.resp_v_iff.mp hv; omega
  have h_dd : s.dstAckCnt = s.dstReqCnt := by omega
  exact ⟨by omega, h_dr, h_rvf, by omega, by omega, hinv.dst_idle_iff.mpr h_dd, heq⟩

private theorem src_ret_phase {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s)
    (hrv : s.srcRespValid = true) :
    s.srcDoneCnt + 1 = s.srcRespCnt ∧
    s.srcRespCnt = s.srcReqCnt ∧
    s.srcWaitAck = false ∧
    s.dstAckCnt = s.srcReqCnt ∧
    s.dstReqCnt = s.srcReqCnt ∧
    s.dstState = .idle := by
  have hlt := hinv.resp_v_iff.mp hrv
  have h_am := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_rm := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.ackS0_le_dack
  have := hinv.dack_le_dreq; have := hinv.dreq_le_reqS; have := hinv.reqS0_le_sreq
  have := hinv.sreq_le_succ
  have hwf : s.srcWaitAck = false := by
    cases hw : s.srcWaitAck with
    | false => rfl
    | true => have := hinv.wait_ack_iff.mp hw; omega
  have hdd : s.dstAckCnt = s.dstReqCnt := by omega
  exact ⟨by omega, by omega, hwf, by omega, by omega, hinv.dst_idle_iff.mpr hdd⟩

private theorem rrAcc_ready {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (ha : rrAcc hst s inp = true) : s.srcReqReady hst = true := by
  unfold rrAcc at ha
  cases h : s.srcReqReady hst <;> simp_all

private theorem rrCap_parts {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (hc : rrCap hst s inp = true) : s.srcWaitAck = true ∧ rrAckEq hst s = true := by
  unfold rrCap at hc
  cases hw : s.srcWaitAck <;> cases ha : rrAckEq hst s <;> simp_all

private theorem rrRet_valid {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (hr : rrRet hst s inp = true) : s.srcRespValid = true := by
  unfold rrRet at hr
  cases hv : s.srcRespValid <;> simp_all

private theorem rrStart_parts {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax}
    (hs : rrStart hst s = true) : s.dstState = .idle ∧ s.dstReqPending hst = true := by
  unfold rrStart at hs
  cases hd : s.dstState <;> cases hp : s.dstReqPending hst <;> simp_all

private theorem rrAccDst_parts {reqW respW stages timeoutMax : Nat}
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespDstIn respW}
    (ha : rrAccDst s inp = true) : s.dstState = .waitReq := by
  unfold rrAccDst at ha
  cases hd : s.dstState <;> simp_all

private theorem rrSend_parts {reqW respW stages timeoutMax : Nat}
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespDstIn respW}
    (hs : rrSend s inp = true) : s.dstState = .waitResp := by
  unfold rrSend at hs
  cases hd : s.dstState <;> simp_all

private theorem rrSend_false_of_ne {reqW respW stages timeoutMax : Nat}
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespDstIn respW}
    (h : s.dstState ≠ .waitResp) : rrSend s inp = false := by
  unfold rrSend
  cases hd : s.dstState <;> simp_all

private theorem rrCap_false_of_acc {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (h : rrAcc hst s inp = true) : rrCap hst s inp = false := by
  simp [rrCap, h]

private theorem rrRet_false_of_acc {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (h : rrAcc hst s inp = true) : rrRet hst s inp = false := by
  simp [rrRet, h]

private theorem rrRet_false_of_cap {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {s : ReqRespState reqW respW stages timeoutMax} {inp : ReqRespSrcIn reqW}
    (h : rrCap hst s inp = true) : rrRet hst s inp = false := by
  simp [rrRet, h]

theorem req_resp_inv_preserved {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespState reqW respW stages timeoutMax) (ev : ReqRespEvent reqW respW)
    (hinv : ReqRespInv hst s₁) (hstep : ReqRespStep hst s₁ ev s₂) :
    ReqRespInv hst s₂ := by
  have h_am := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_rm := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_done := hinv.done_le_resp
  have h_resp := hinv.resp_le_ackS
  have h_ack0 := hinv.ackS0_le_dack
  have h_dack := hinv.dack_le_dreq
  have h_dreq := hinv.dreq_le_reqS
  have h_req0 := hinv.reqS0_le_sreq
  have h_succ := hinv.sreq_le_succ
  cases hstep with
  | rstBoth initReq initResp =>
    exact req_resp_inv_init reqW respW stages timeoutMax hst initReq initResp true true
  | srcTick inp qAck0 h_rst h_ack =>
    have hack := resolveStage0Cnt_eq s₁.ackWire s₁.dstAckCnt (s₁.ackSyncCnt ⟨0, by omega⟩) qAck0
      (hinv.awv.trans hinv.dtog) hinv.awp (fun _ => h_ack0) h_ack
    have h_as' := shift_parity_rr qAck0 s₁.ackSync _ s₁.ackSyncCnt hack.1 hinv.as_eq
    have h_am' := shift_mono_rr _ s₁.ackSyncCnt hinv.amono (fun j =>
      Nat.le_trans (hinv.amono ⟨0, by omega⟩ j (by dsimp; omega)) hack.2.1)
    have h_ack_last' : shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstAckCnt qAck0) s₁.ackSyncCnt
        ⟨stages - 1, by omega⟩ = s₁.ackSyncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]; rfl
    have h_ack_last_ge : s₁.ackSyncCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackSyncCnt ⟨stages - 2, by omega⟩ :=
      hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_ack_last_le : s₁.ackSyncCnt ⟨stages - 2, by omega⟩ ≤ s₁.dstAckCnt :=
      Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) h_ack0
    have h_sreq_eq_done : rrAcc hst s₁ inp = true → s₁.srcReqCnt = s₁.srcDoneCnt := fun ha =>
      (src_acc_phase hst s₁ hinv (rrAcc_ready hst ha)).2.2.1
    have h_cap_ok : rrCap hst s₁ inp = true → s₁.srcRespCnt + 1 = s₁.srcReqCnt ∧
        s₁.srcDoneCnt = s₁.srcRespCnt ∧ s₁.srcRespValid = false ∧
        s₁.dstAckCnt = s₁.srcReqCnt ∧ s₁.srcReqCnt = s₁.ackSyncCnt ⟨stages - 1, by omega⟩ := fun hc => by
      have ⟨hw, hae⟩ := rrCap_parts hst hc
      have hp := src_cap_phase hst s₁ hinv hw hae
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2⟩
    have h_ret_ok : rrRet hst s₁ inp = true → s₁.srcDoneCnt + 1 = s₁.srcRespCnt ∧
        s₁.srcRespCnt = s₁.srcReqCnt ∧ s₁.srcWaitAck = false := fun hr => by
      have hp := src_ret_phase hst s₁ hinv (rrRet_valid hst hr)
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hw_req := rr_launch_toggle_ok s₁.reqWire s₁.srcReqTog s₁.srcReqCnt (s₁.reqSyncCnt ⟨0, by omega⟩)
      hinv.rwv hinv.stog hinv.rwp h_req0 (rrAcc hst s₁ inp) (fun ha => by
        cases hp : s₁.reqWire.pendingOld with
        | none => rfl
        | some old =>
          exfalso; have := hinv.rwp old hp; have := h_sreq_eq_done ha; omega)
    refine
      { stog := hw_req.1
      , rs := hinv.rs
      , dtog := hinv.dtog
      , as_eq := h_as'
      , rwv := hw_req.2.1
      , rwp := hw_req.2.2
      , awv := by simp [reqRespSrcUpdate, hinv.awv]
      , awp := fun _ hold => by simp [reqRespSrcUpdate] at hold
      , rmono := hinv.rmono
      , amono := h_am'
      , done_le_resp := by
          dsimp only [reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            simp only [rrCap_false_of_acc hst hacc, rrRet_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            exact h_done
          | false =>
            cases hcap : rrCap hst s₁ inp with
            | true =>
              simp only [rrRet_false_of_cap hst hcap, Bool.false_eq_true, ↓reduceIte]
              omega
            | false =>
              cases hret : rrRet hst s₁ inp with
              | true => rcases h_ret_ok hret with ⟨h_r1, _⟩; simp; omega
              | false => simp; exact h_done
      , resp_le_ackS := by
          dsimp only [reqRespSrcUpdate]; rw [h_ack_last']
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, _, _, h_a4, h_a5, _⟩
            simp only [rrCap_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            omega
          | false =>
            cases hcap : rrCap hst s₁ inp with
            | true =>
              rcases h_cap_ok hcap with ⟨h_c1, _, _, _, h_c5⟩
              simp; omega
            | false => simp; omega
      , ackS0_le_dack := by
          dsimp only [reqRespSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack.2.2
      , dack_le_dreq := h_dack
      , dreq_le_reqS := h_dreq
      , reqS0_le_sreq := by
          dsimp only [reqRespSrcUpdate]; cases rrAcc hst s₁ inp <;> simp <;> omega
      , sreq_le_succ := by
          dsimp only [reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            have := h_sreq_eq_done hacc
            simp only [↓reduceIte, rrRet_false_of_acc hst hacc, Bool.false_eq_true]
            omega
          | false =>
            cases hret : rrRet hst s₁ inp with
            | true =>
              rcases h_ret_ok hret with ⟨h_r1, h_r2, _⟩
              simp; omega
            | false => simp; exact h_succ
      , wait_ack_iff := by
          dsimp only [reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, _, h_a3, h_a4, _⟩
            simp [rrCap_false_of_acc hst hacc]; omega
          | false =>
            cases hcap : rrCap hst s₁ inp with
            | true => rcases h_cap_ok hcap with ⟨h_c1, _⟩; simp; omega
            | false => simp; exact hinv.wait_ack_iff
      , resp_v_iff := by
          dsimp only [reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, h_a2, h_a3, h_a4, _⟩
            have hnd : ¬ (s₁.srcDoneCnt < s₁.srcRespCnt) := fun h => by
              have := hinv.resp_v_iff.mpr h; rw [h_a2] at this; cases this
            simp [h_a2, rrCap_false_of_acc hst hacc, rrRet_false_of_acc hst hacc, hnd]
          | false =>
            cases hcap : rrCap hst s₁ inp with
            | true =>
              rcases h_cap_ok hcap with ⟨_, h_c2, _⟩
              simp [rrRet_false_of_cap hst hcap]; omega
            | false =>
              cases hret : rrRet hst s₁ inp with
              | true => rcases h_ret_ok hret with ⟨h_r1, _⟩; simp; omega
              | false => simp; exact hinv.resp_v_iff
      , dst_idle_iff := hinv.dst_idle_iff
      , dst_req_lt := hinv.dst_req_lt
      , dst_req_v_eq := hinv.dst_req_v_eq
      , dst_req_d_eq := by
          dsimp only [reqRespSrcUpdate]; intro hv
          rw [hinv.dst_req_d_eq hv]
          cases hacc : rrAcc hst s₁ inp with
          | false => simp
          | true =>
            exfalso
            have hpa := src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc)
            have hww := hinv.dst_req_v_eq.mp hv
            rw [hpa.2.2.2.2.2.2.2] at hww
            exact absurd hww (by decide)
      , req_hold_eq := by
          dsimp only [reqRespSrcUpdate]
          cases rrAcc hst s₁ inp with
          | true => simp
          | false => simp; exact hinv.req_hold_eq
      , resp_hold_eq := by
          dsimp only [reqRespSrcUpdate]
          cases hcap : rrCap hst s₁ inp with
          | false => simp; exact hinv.resp_hold_eq
          | true =>
            have := h_cap_ok hcap
            intro hlt
            simp at hlt
            omega
      , src_rdata_eq := by
          dsimp only [reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ inp with
          | true =>
            have hpa := src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc)
            simp only [rrCap_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            intro hrv; rw [hpa.2.1] at hrv; exact absurd hrv (by decide)
          | false =>
            cases hcap : rrCap hst s₁ inp with
            | true =>
              have := h_cap_ok hcap
              simp only [↓reduceIte]
              intro _; apply hinv.resp_hold_eq; omega
            | false =>
              cases rrRet hst s₁ inp with
              | true => simp
              | false => simp; exact hinv.src_rdata_eq
      , req_log_eq := by
          dsimp only [reqRespSrcUpdate]; cases rrAcc hst s₁ inp <;> simp [hinv.req_log_eq]
      , dst_req_log_eq := hinv.dst_req_log_eq
      , dst_req_last_ok := by
          dsimp only [reqRespSrcUpdate]
          cases ha : rrAcc hst s₁ inp with
          | true =>
            have h0 := h_sreq_eq_done ha
            intro hne; simp only [↓reduceIte] at hne; exfalso; omega
          | false => simpa using hinv.dst_req_last_ok
      , resp_log_eq := hinv.resp_log_eq
      , resp_last_ok := hinv.resp_last_ok
      , to_cnt_le := by
          dsimp only [reqRespSrcUpdate]
          split
          · exact Nat.zero_le _
          · split
            · exact Nat.zero_le _
            · split
              · split
                · exact hinv.to_cnt_le
                · have := hinv.to_cnt_le; omega
              · exact Nat.zero_le _
      , zero_to_quiet := fun hz => by
          dsimp only [reqRespSrcUpdate]
          simp [hz] }
  | dstTick inp qReq0 h_rst h_req =>
    have hreq := resolveStage0Cnt_eq s₁.reqWire s₁.srcReqCnt (s₁.reqSyncCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => h_req0) h_req
    have h_rs' := shift_parity_rr qReq0 s₁.reqSync _ s₁.reqSyncCnt hreq.1 hinv.rs
    have h_rm' := shift_mono_rr _ s₁.reqSyncCnt hinv.rmono (fun j =>
      Nat.le_trans (hinv.rmono ⟨0, by omega⟩ j (by dsimp; omega)) hreq.2.1)
    have h_req_last' : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcReqCnt qReq0) s₁.reqSyncCnt
        ⟨stages - 1, by omega⟩ = s₁.reqSyncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]; rfl
    have h_req_last_ge : s₁.reqSyncCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqSyncCnt ⟨stages - 2, by omega⟩ :=
      hinv.rmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_req_last_le : s₁.reqSyncCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcReqCnt :=
      Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) h_req0
    have h_start_ok : rrStart hst s₁ = true →
        s₁.dstState = .idle ∧ s₁.dstAckCnt = s₁.dstReqCnt ∧
        s₁.reqSyncCnt ⟨stages - 1, by omega⟩ = s₁.dstAckCnt + 1 := fun hs => by
      have ⟨hid, hp⟩ := rrStart_parts hst hs
      exact ⟨hid, hinv.dst_idle_iff.mp hid, (rr_dst_pend_iff hst s₁ hinv).mp hp⟩
    have h_acc_ok : rrAccDst s₁ inp = true →
        s₁.dstState = .waitReq ∧ s₁.dstReqValid = true ∧ s₁.dstAckCnt + 1 = s₁.dstReqCnt := fun ha => by
      have hw := rrAccDst_parts ha
      exact ⟨hw, hinv.dst_req_v_eq.mpr hw, hinv.dst_req_lt (by rw [hw]; decide)⟩
    have h_send_ok : rrSend s₁ inp = true →
        s₁.dstState = .waitResp ∧ s₁.dstAckCnt + 1 = s₁.dstReqCnt ∧
        s₁.dstReqSync hst = parityBit (s₁.dstAckCnt + 1) := fun hs => by
      have hw := rrSend_parts hs
      have hlt := hinv.dst_req_lt (by rw [hw]; decide)
      have hsync : s₁.dstReqSync hst = parityBit (s₁.dstAckCnt + 1) := by
        unfold ReqRespState.dstReqSync; rw [hinv.rs ⟨stages - 1, by omega⟩]
        have heq1 : s₁.reqSyncCnt ⟨stages - 1, by omega⟩ = s₁.dstAckCnt + 1 := by omega
        rw [heq1]
      exact ⟨hw, hlt, hsync⟩
    have h_dtog' : (if rrSend s₁ inp then s₁.dstReqSync hst else s₁.dstAckTog) =
        parityBit (if rrSend s₁ inp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) := by
      cases hs : rrSend s₁ inp with
      | true => simp [(h_send_ok hs).2.2]
      | false => simp [hinv.dtog]
    have hw_ack := rr_launch_toggle_ok s₁.ackWire s₁.dstAckTog s₁.dstAckCnt (s₁.ackSyncCnt ⟨0, by omega⟩)
      hinv.awv hinv.dtog hinv.awp h_ack0 (rrSend s₁ inp) (fun hs => by
        cases hp : s₁.ackWire.pendingOld with
        | none => rfl
        | some old => exfalso; have := hinv.awp old hp; have := (h_send_ok hs).2.1; omega)
    have h_aw_eq_pend : ∀ old,
        (s₁.ackWire.launch (if rrSend s₁ inp then s₁.dstReqSync hst else s₁.dstAckTog)).pendingOld = some old →
        0 < (if rrSend s₁ inp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) ∧
        old = parityBit ((if rrSend s₁ inp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) - 1) ∧
        s₁.ackSyncCnt ⟨0, by omega⟩ ≤ (if rrSend s₁ inp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) - 1 := by
      intro old hold
      cases hs : rrSend s₁ inp with
      | true =>
        have hso := h_send_ok hs
        have heq_t : s₁.dstReqSync hst = !s₁.dstAckTog := by rw [hso.2.2, hinv.dtog, parityBit_succ]
        simp only [hs, ↓reduceIte] at hold ⊢; rw [heq_t] at hold
        have h1 := hw_ack.2.2 old
        simp only [hs, ↓reduceIte] at h1
        exact h1 hold
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hold ⊢
        have h1 := hw_ack.2.2 old
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1
        exact h1 hold
    refine
      { stog := hinv.stog
      , rs := h_rs'
      , dtog := h_dtog'
      , as_eq := hinv.as_eq
      , rwv := by simp [reqRespDstUpdate, hinv.rwv]
      , rwp := fun _ hold => by simp [reqRespDstUpdate] at hold
      , awv := by simp [reqRespDstUpdate]
      , awp := h_aw_eq_pend
      , rmono := h_rm'
      , amono := hinv.amono
      , done_le_resp := h_done
      , resp_le_ackS := h_resp
      , ackS0_le_dack := by
          dsimp only [reqRespDstUpdate]; cases rrSend s₁ inp <;> simp <;> omega
      , dack_le_dreq := by
          dsimp only [reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := inp) (by rw [hs1.1]; decide)
            simp [hsf]; omega
          | false =>
            cases hs2 : rrSend s₁ inp with
            | true => have := h_send_ok hs2; simp; omega
            | false => simp; exact h_dack
      , dreq_le_reqS := by
          dsimp only [reqRespDstUpdate]; rw [h_req_last']
          cases hst1 : rrStart hst s₁ with
          | true => have := h_start_ok hst1; simp; omega
          | false => simp; omega
      , reqS0_le_sreq := by
          dsimp only [reqRespDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq.2.2
      , sreq_le_succ := h_succ
      , wait_ack_iff := hinv.wait_ack_iff
      , resp_v_iff := hinv.resp_v_iff
      , dst_idle_iff := by
          dsimp only [reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := inp) (by rw [hs1.1]; decide)
            simp [hsf]
            intro h; omega
          | false =>
            cases hac : rrAccDst s₁ inp with
            | true =>
              have ha1 := h_acc_ok hac
              have hsf := rrSend_false_of_ne (s := s₁) (inp := inp) (by rw [ha1.1]; decide)
              simp [hsf]
              intro h; omega
            | false =>
              cases hse : rrSend s₁ inp with
              | true => have := h_send_ok hse; simp; omega
              | false => simp; exact hinv.dst_idle_iff
      , dst_req_lt := by
          dsimp only [reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := inp) (by rw [hs1.1]; decide)
            simp [hsf]; omega
          | false =>
            cases hac : rrAccDst s₁ inp with
            | true =>
              have ha1 := h_acc_ok hac
              have hsf := rrSend_false_of_ne (s := s₁) (inp := inp) (by rw [ha1.1]; decide)
              simp [hsf]; omega
            | false =>
              cases rrSend s₁ inp with
              | true => simp
              | false => simp; exact hinv.dst_req_lt
      , dst_req_v_eq := by
          dsimp only [reqRespDstUpdate]
          cases rrStart hst s₁ with
          | true => simp
          | false =>
            cases rrAccDst s₁ inp with
            | true => simp
            | false =>
              cases hse : rrSend s₁ inp with
              | true =>
                have hs2 := h_send_ok hse
                have hvf : s₁.dstReqValid = false := by
                  cases hv : s₁.dstReqValid with
                  | false => rfl
                  | true => have hww := hinv.dst_req_v_eq.mp hv; rw [hs2.1] at hww; cases hww
                simp [hvf]
              | false => simp; exact hinv.dst_req_v_eq
      , dst_req_d_eq := by
          dsimp only [reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1; simp
            apply hinv.req_hold_eq; omega
          | false =>
            cases rrAccDst s₁ inp with
            | true => simp
            | false =>
              cases hse : rrSend s₁ inp with
              | true =>
                have hs2 := h_send_ok hse; simp; intro hv
                have hww := hinv.dst_req_v_eq.mp hv; rw [hs2.1] at hww; exact absurd hww (by decide)
              | false => simp; exact hinv.dst_req_d_eq
      , req_hold_eq := by
          dsimp only [reqRespDstUpdate]
          cases hse : rrSend s₁ inp with
          | false => simp; exact hinv.req_hold_eq
          | true =>
            have hs2 := h_send_ok hse
            simp; intro hlt; apply hinv.req_hold_eq; omega
      , resp_hold_eq := by
          dsimp only [reqRespDstUpdate]
          cases rrSend s₁ inp with
          | true => simp
          | false => simp; exact hinv.resp_hold_eq
      , src_rdata_eq := by
          dsimp only [reqRespDstUpdate]
          cases hse : rrSend s₁ inp with
          | true =>
            have hs2 := h_send_ok hse; simp; intro hrv
            exfalso; have := hinv.resp_v_iff.mp hrv; omega
          | false => simp; exact hinv.src_rdata_eq
      , req_log_eq := hinv.req_log_eq
      , dst_req_log_eq := by
          dsimp only [reqRespDstUpdate]; cases rrStart hst s₁ <;> simp [hinv.dst_req_log_eq]
      , dst_req_last_ok := by
          dsimp only [reqRespDstUpdate]
          cases hs1 : rrStart hst s₁ with
          | true =>
            have hok := h_start_ok hs1
            intro _ _; simp only [↓reduceIte, getLast?_append_rr]
            congr 1; apply hinv.req_hold_eq; omega
          | false => simpa using hinv.dst_req_last_ok
      , resp_log_eq := by
          dsimp only [reqRespDstUpdate]; cases rrSend s₁ inp <;> simp [hinv.resp_log_eq]
      , resp_last_ok := by
          dsimp only [reqRespDstUpdate]
          cases rrSend s₁ inp with
          | true => simp
          | false => simp; exact hinv.resp_last_ok
      , to_cnt_le := hinv.to_cnt_le
      , zero_to_quiet := hinv.zero_to_quiet }
  | bothTick sinp dinp qReq0 qAck0 h_srst h_drst h_req h_ack =>
    have hreq := resolveStage0Cnt_eq s₁.reqWire s₁.srcReqCnt (s₁.reqSyncCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => h_req0) h_req
    have hack := resolveStage0Cnt_eq s₁.ackWire s₁.dstAckCnt (s₁.ackSyncCnt ⟨0, by omega⟩) qAck0
      (hinv.awv.trans hinv.dtog) hinv.awp (fun _ => h_ack0) h_ack
    have h_rs' := shift_parity_rr qReq0 s₁.reqSync _ s₁.reqSyncCnt hreq.1 hinv.rs
    have h_as' := shift_parity_rr qAck0 s₁.ackSync _ s₁.ackSyncCnt hack.1 hinv.as_eq
    have h_rm' := shift_mono_rr _ s₁.reqSyncCnt hinv.rmono (fun j =>
      Nat.le_trans (hinv.rmono ⟨0, by omega⟩ j (by dsimp; omega)) hreq.2.1)
    have h_am' := shift_mono_rr _ s₁.ackSyncCnt hinv.amono (fun j =>
      Nat.le_trans (hinv.amono ⟨0, by omega⟩ j (by dsimp; omega)) hack.2.1)
    have h_req_last' : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcReqCnt qReq0) s₁.reqSyncCnt
        ⟨stages - 1, by omega⟩ = s₁.reqSyncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]; rfl
    have h_ack_last' : shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstAckCnt qAck0) s₁.ackSyncCnt
        ⟨stages - 1, by omega⟩ = s₁.ackSyncCnt ⟨stages - 2, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]; rfl
    have h_req_last_ge : s₁.reqSyncCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqSyncCnt ⟨stages - 2, by omega⟩ :=
      hinv.rmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_ack_last_ge : s₁.ackSyncCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackSyncCnt ⟨stages - 2, by omega⟩ :=
      hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_req_last_le : s₁.reqSyncCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcReqCnt :=
      Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) h_req0
    have h_ack_last_le : s₁.ackSyncCnt ⟨stages - 2, by omega⟩ ≤ s₁.dstAckCnt :=
      Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) h_ack0
    have h_sreq_eq_done : rrAcc hst s₁ sinp = true → s₁.srcReqCnt = s₁.srcDoneCnt := fun ha =>
      (src_acc_phase hst s₁ hinv (rrAcc_ready hst ha)).2.2.1
    have h_cap_ok : rrCap hst s₁ sinp = true → s₁.srcRespCnt + 1 = s₁.srcReqCnt ∧
        s₁.srcDoneCnt = s₁.srcRespCnt ∧ s₁.srcRespValid = false ∧
        s₁.dstAckCnt = s₁.srcReqCnt ∧ s₁.srcReqCnt = s₁.ackSyncCnt ⟨stages - 1, by omega⟩ := fun hc => by
      have ⟨hw, hae⟩ := rrCap_parts hst hc
      have hp := src_cap_phase hst s₁ hinv hw hae
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2⟩
    have h_ret_ok : rrRet hst s₁ sinp = true → s₁.srcDoneCnt + 1 = s₁.srcRespCnt ∧
        s₁.srcRespCnt = s₁.srcReqCnt ∧ s₁.srcWaitAck = false := fun hr => by
      have hp := src_ret_phase hst s₁ hinv (rrRet_valid hst hr)
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have h_start_ok : rrStart hst s₁ = true →
        s₁.dstState = .idle ∧ s₁.dstAckCnt = s₁.dstReqCnt ∧
        s₁.reqSyncCnt ⟨stages - 1, by omega⟩ = s₁.dstAckCnt + 1 := fun hs => by
      have ⟨hid, hp⟩ := rrStart_parts hst hs
      exact ⟨hid, hinv.dst_idle_iff.mp hid, (rr_dst_pend_iff hst s₁ hinv).mp hp⟩
    have h_dacc_ok : rrAccDst s₁ dinp = true →
        s₁.dstState = .waitReq ∧ s₁.dstReqValid = true ∧ s₁.dstAckCnt + 1 = s₁.dstReqCnt := fun ha => by
      have hw := rrAccDst_parts ha
      exact ⟨hw, hinv.dst_req_v_eq.mpr hw, hinv.dst_req_lt (by rw [hw]; decide)⟩
    have h_send_ok : rrSend s₁ dinp = true →
        s₁.dstState = .waitResp ∧ s₁.dstAckCnt + 1 = s₁.dstReqCnt ∧
        s₁.dstReqSync hst = parityBit (s₁.dstAckCnt + 1) := fun hs => by
      have hw := rrSend_parts hs
      have hlt := hinv.dst_req_lt (by rw [hw]; decide)
      have hsync : s₁.dstReqSync hst = parityBit (s₁.dstAckCnt + 1) := by
        unfold ReqRespState.dstReqSync; rw [hinv.rs ⟨stages - 1, by omega⟩]
        have : s₁.reqSyncCnt ⟨stages - 1, by omega⟩ = s₁.dstAckCnt + 1 := by omega
        rw [this]
      exact ⟨hw, hlt, hsync⟩
    have h_no_acc_start : ¬ (rrAcc hst s₁ sinp = true ∧ rrStart hst s₁ = true) := by
      rintro ⟨ha, hs⟩
      have := h_sreq_eq_done ha; have := (h_start_ok hs).2.2; omega
    have h_no_cap_send : ¬ (rrCap hst s₁ sinp = true ∧ rrSend s₁ dinp = true) := by
      rintro ⟨hc, hs⟩
      have := (h_cap_ok hc).2.2.2.1; have := (h_send_ok hs).2.1; omega
    have hw_req := rr_settle_launch_ok s₁.reqWire s₁.srcReqTog s₁.srcReqCnt
      (shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcReqCnt qReq0) s₁.reqSyncCnt ⟨0, by omega⟩)
      hinv.rwv hinv.stog (rrAcc hst s₁ sinp)
      (by rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq.2.2)
    have h_dtog' : (if rrSend s₁ dinp then s₁.dstReqSync hst else s₁.dstAckTog) =
        parityBit (if rrSend s₁ dinp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) := by
      cases hs : rrSend s₁ dinp with
      | true => simp [(h_send_ok hs).2.2]
      | false => simp [hinv.dtog]
    have hw_ack := rr_settle_launch_ok s₁.ackWire s₁.dstAckTog s₁.dstAckCnt
      (shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstAckCnt qAck0) s₁.ackSyncCnt ⟨0, by omega⟩)
      hinv.awv hinv.dtog (rrSend s₁ dinp)
      (by rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack.2.2)
    have h_aw_eq_pend : ∀ old,
        ((s₁.ackWire.settle).launch (if rrSend s₁ dinp then s₁.dstReqSync hst else s₁.dstAckTog)).pendingOld = some old →
        0 < (if rrSend s₁ dinp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) ∧
        old = parityBit ((if rrSend s₁ dinp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) - 1) ∧
        shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstAckCnt qAck0) s₁.ackSyncCnt ⟨0, by omega⟩ ≤
          (if rrSend s₁ dinp then s₁.dstAckCnt + 1 else s₁.dstAckCnt) - 1 := by
      intro old hold
      cases hs : rrSend s₁ dinp with
      | true =>
        have hso := h_send_ok hs
        have heq_t : s₁.dstReqSync hst = !s₁.dstAckTog := by rw [hso.2.2, hinv.dtog, parityBit_succ]
        simp only [hs, ↓reduceIte] at hold ⊢; rw [heq_t] at hold
        have h1 := hw_ack.2.2 old
        simp only [hs, ↓reduceIte] at h1
        exact h1 hold
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hold ⊢
        have h1 := hw_ack.2.2 old
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1
        exact h1 hold
    refine
      { stog := by dsimp only [reqRespBothUpdate, reqRespSrcUpdate]; exact hw_req.1
      , rs := h_rs'
      , dtog := by dsimp only [reqRespBothUpdate, reqRespDstUpdate]; exact h_dtog'
      , as_eq := h_as'
      , rwv := by dsimp only [reqRespBothUpdate, reqRespSrcUpdate]; exact hw_req.2.1
      , rwp := by dsimp only [reqRespBothUpdate, reqRespSrcUpdate]; exact hw_req.2.2
      , awv := by dsimp only [reqRespBothUpdate, reqRespDstUpdate]; simp
      , awp := by dsimp only [reqRespBothUpdate, reqRespDstUpdate]; exact h_aw_eq_pend
      , rmono := h_rm'
      , amono := h_am'
      , done_le_resp := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            simp only [rrCap_false_of_acc hst hacc, rrRet_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            exact h_done
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | true =>
              simp only [rrRet_false_of_cap hst hcap, Bool.false_eq_true, ↓reduceIte]
              omega
            | false =>
              cases hret : rrRet hst s₁ sinp with
              | true => rcases h_ret_ok hret with ⟨h_r1, _⟩; simp; omega
              | false => simp; exact h_done
      , resp_le_ackS := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]; rw [h_ack_last']
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, _, _, h_a4, h_a5, _⟩
            simp only [rrCap_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            omega
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | true =>
              rcases h_cap_ok hcap with ⟨h_c1, _, _, _, h_c5⟩
              simp; omega
            | false => simp; omega
      , ackS0_le_dack := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          rw [shiftStage_zero _ _ _ (by dsimp)]
          cases rrSend s₁ dinp <;> simp <;> omega
      , dack_le_dreq := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := dinp) (by rw [hs1.1]; decide)
            simp [hsf]; omega
          | false =>
            cases hs2 : rrSend s₁ dinp with
            | true => have := h_send_ok hs2; simp; omega
            | false => simp; exact h_dack
      , dreq_le_reqS := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]; rw [h_req_last']
          cases hst1 : rrStart hst s₁ with
          | true => have := h_start_ok hst1; simp; omega
          | false => simp; omega
      , reqS0_le_sreq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          rw [shiftStage_zero _ _ _ (by dsimp)]
          cases rrAcc hst s₁ sinp <;> simp <;> omega
      , sreq_le_succ := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            have := h_sreq_eq_done hacc
            simp only [↓reduceIte, rrRet_false_of_acc hst hacc, Bool.false_eq_true]
            omega
          | false =>
            cases hret : rrRet hst s₁ sinp with
            | true =>
              rcases h_ret_ok hret with ⟨h_r1, h_r2, _⟩
              simp; omega
            | false => simp; exact h_succ
      , wait_ack_iff := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, _, h_a3, h_a4, _⟩
            simp [rrCap_false_of_acc hst hacc]; omega
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | true => rcases h_cap_ok hcap with ⟨h_c1, _⟩; simp; omega
            | false => simp; exact hinv.wait_ack_iff
      , resp_v_iff := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            rcases src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc) with ⟨_, h_a2, h_a3, h_a4, _⟩
            have hnd : ¬ (s₁.srcDoneCnt < s₁.srcRespCnt) := fun h => by
              have := hinv.resp_v_iff.mpr h; rw [h_a2] at this; cases this
            simp [h_a2, rrCap_false_of_acc hst hacc, rrRet_false_of_acc hst hacc, hnd]
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | true =>
              rcases h_cap_ok hcap with ⟨_, h_c2, _⟩
              simp [rrRet_false_of_cap hst hcap]; omega
            | false =>
              cases hret : rrRet hst s₁ sinp with
              | true => rcases h_ret_ok hret with ⟨h_r1, _⟩; simp; omega
              | false => simp; exact hinv.resp_v_iff
      , dst_idle_iff := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := dinp) (by rw [hs1.1]; decide)
            simp [hsf]
            intro h; omega
          | false =>
            cases hac : rrAccDst s₁ dinp with
            | true =>
              have ha1 := h_dacc_ok hac
              have hsf := rrSend_false_of_ne (s := s₁) (inp := dinp) (by rw [ha1.1]; decide)
              simp [hsf]
              intro h; omega
            | false =>
              cases hse : rrSend s₁ dinp with
              | true => have := h_send_ok hse; simp; omega
              | false => simp; exact hinv.dst_idle_iff
      , dst_req_lt := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have hsf := rrSend_false_of_ne (s := s₁) (inp := dinp) (by rw [hs1.1]; decide)
            simp [hsf]; omega
          | false =>
            cases hac : rrAccDst s₁ dinp with
            | true =>
              have ha1 := h_dacc_ok hac
              have hsf := rrSend_false_of_ne (s := s₁) (inp := dinp) (by rw [ha1.1]; decide)
              simp [hsf]; omega
            | false =>
              cases rrSend s₁ dinp with
              | true => simp
              | false => simp; exact hinv.dst_req_lt
      , dst_req_v_eq := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases rrStart hst s₁ with
          | true => simp
          | false =>
            cases rrAccDst s₁ dinp with
            | true => simp
            | false =>
              cases hse : rrSend s₁ dinp with
              | true =>
                have hs2 := h_send_ok hse
                have hvf : s₁.dstReqValid = false := by
                  cases hv : s₁.dstReqValid with
                  | false => rfl
                  | true => have hww := hinv.dst_req_v_eq.mp hv; rw [hs2.1] at hww; cases hww
                simp [hvf]
              | false => simp; exact hinv.dst_req_v_eq
      , dst_req_d_eq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          cases hst1 : rrStart hst s₁ with
          | true =>
            have hs1 := h_start_ok hst1
            have haf : rrAcc hst s₁ sinp = false :=
              Bool.eq_false_iff.mpr (fun ha => h_no_acc_start ⟨ha, hst1⟩)
            simp [haf]
            apply hinv.req_hold_eq; omega
          | false =>
            cases rrAccDst s₁ dinp with
            | true => simp
            | false =>
              cases hse : rrSend s₁ dinp with
              | true =>
                have hs2 := h_send_ok hse; simp; intro hv
                have hww := hinv.dst_req_v_eq.mp hv; rw [hs2.1] at hww; exact absurd hww (by decide)
              | false =>
                simp; intro hv
                have haf : rrAcc hst s₁ sinp = false := by
                  by_cases ha : rrAcc hst s₁ sinp = true
                  · exfalso
                    have hpa := src_acc_phase hst s₁ hinv (rrAcc_ready hst ha)
                    have hww := hinv.dst_req_v_eq.mp hv
                    rw [hpa.2.2.2.2.2.2.2] at hww; cases hww
                  · exact Bool.eq_false_iff.mpr ha
                simp [haf]; exact hinv.dst_req_d_eq hv
      , req_hold_eq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          cases rrAcc hst s₁ sinp with
          | true => simp
          | false =>
            cases hse : rrSend s₁ dinp with
            | false => simp; exact hinv.req_hold_eq
            | true =>
              have hs2 := h_send_ok hse
              simp; intro hlt; apply hinv.req_hold_eq; omega
      , resp_hold_eq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          cases hse : rrSend s₁ dinp with
          | true => simp
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | false => simp; exact hinv.resp_hold_eq
            | true =>
              have := h_cap_ok hcap
              intro hlt; simp at hlt; omega
      , src_rdata_eq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          cases hacc : rrAcc hst s₁ sinp with
          | true =>
            have hpa := src_acc_phase hst s₁ hinv (rrAcc_ready hst hacc)
            simp only [rrCap_false_of_acc hst hacc, Bool.false_eq_true, ↓reduceIte]
            intro hrv; rw [hpa.2.1] at hrv; exact absurd hrv (by decide)
          | false =>
            cases hcap : rrCap hst s₁ sinp with
            | true =>
              have := h_cap_ok hcap
              have hsef : rrSend s₁ dinp = false :=
                Bool.eq_false_iff.mpr (fun hs => h_no_cap_send ⟨hcap, hs⟩)
              simp only [hsef, Bool.false_eq_true, ↓reduceIte]
              intro _; apply hinv.resp_hold_eq; omega
            | false =>
              cases rrRet hst s₁ sinp with
              | true => simp
              | false =>
                cases hse : rrSend s₁ dinp with
                | true =>
                  have hs2 := h_send_ok hse; simp; intro hrv
                  exfalso; have := hinv.resp_v_iff.mp hrv; omega
                | false => simp; exact hinv.src_rdata_eq
      , req_log_eq := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          cases rrAcc hst s₁ sinp <;> simp [hinv.req_log_eq]
      , dst_req_log_eq := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases rrStart hst s₁ <;> simp [hinv.dst_req_log_eq]
      , dst_req_last_ok := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate, reqRespDstUpdate]
          cases ha : rrAcc hst s₁ sinp with
          | true =>
            have h0 := h_sreq_eq_done ha
            have hsf : rrStart hst s₁ = false := Bool.eq_false_iff.mpr (fun hs => h_no_acc_start ⟨ha, hs⟩)
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
            intro heq; exfalso; omega
          | false =>
            cases hs1 : rrStart hst s₁ with
            | true =>
              have hok := h_start_ok hs1
              intro _ _; simp only [↓reduceIte, getLast?_append_rr]
              congr 1; apply hinv.req_hold_eq; omega
            | false => simpa using hinv.dst_req_last_ok
      , resp_log_eq := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases rrSend s₁ dinp <;> simp [hinv.resp_log_eq]
      , resp_last_ok := by
          dsimp only [reqRespBothUpdate, reqRespDstUpdate]
          cases rrSend s₁ dinp with
          | true => simp
          | false => simp; exact hinv.resp_last_ok
      , to_cnt_le := by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          split
          · exact Nat.zero_le _
          · split
            · exact Nat.zero_le _
            · split
              · split
                · exact hinv.to_cnt_le
                · have := hinv.to_cnt_le; omega
              · exact Nat.zero_le _
      , zero_to_quiet := fun hz => by
          dsimp only [reqRespBothUpdate, reqRespSrcUpdate]
          simp [hz] }

/-- Flagship Forward Quiescence Theorem: whenever destination is non-idle (`dstState ≠ .idle`),
    `srcReqReady = false`, `reqHold` equals `curReq`, and `reqHold` cannot mutate on `srcTick`. -/
theorem req_hold_quiescent_at_dst {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s₁)
    (hbusy : s₁.dstState ≠ .idle) :
    s₁.srcReqReady hst = false ∧
    s₁.reqHold = s₁.curReq ∧
    ∀ inp, ReqRespStep hst s₁ (.srcTick inp) s₂ → s₂.reqHold = s₁.reqHold := by
  have hlt := hinv.dst_req_lt hbusy
  have h_am := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_rm := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have := hinv.done_le_resp; have := hinv.resp_le_ackS; have := hinv.ackS0_le_dack
  have := hinv.dreq_le_reqS; have := hinv.reqS0_le_sreq; have := hinv.sreq_le_succ
  have hnr : s₁.srcReqReady hst = false := by
    cases h : s₁.srcReqReady hst with
    | false => rfl
    | true => exact absurd (src_acc_phase hst s₁ hinv h).2.2.2.2.2.2.2 hbusy
  refine ⟨hnr, hinv.req_hold_eq (by omega), fun inp hstep => ?_⟩
  cases hstep
  simp [reqRespSrcUpdate, rrAcc, hnr]

/-- Flagship Return Quiescence Theorem: whenever source is ready to capture a returning
    response (`srcWaitAck = true` and `srcReqTog = ackSync`), `dstState = .idle`,
    `respHold = curResp`, and `respHold` cannot mutate on `dstTick`. -/
theorem resp_hold_quiescent_at_src {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s₁)
    (hw : s₁.srcWaitAck = true) (haeq : rrAckEq hst s₁ = true) :
    s₁.dstState = .idle ∧
    s₁.respHold = s₁.curResp ∧
    ∀ inp, ReqRespStep hst s₁ (.dstTick inp) s₂ → s₂.respHold = s₁.respHold := by
  have hcp := src_cap_phase hst s₁ hinv hw haeq
  have hsf : ∀ inp : ReqRespDstIn respW, rrSend s₁ inp = false :=
    fun inp => rrSend_false_of_ne (by rw [hcp.2.2.2.2.2.1]; decide)
  refine ⟨hcp.2.2.2.2.2.1, hinv.resp_hold_eq (by omega), fun inp hstep => ?_⟩
  cases hstep
  simp [reqRespDstUpdate, hsf inp]

/-- Transaction Conservation Theorem: at most ONE transaction is ever in flight across both
    domains (`srcDoneCnt ≤ srcReqCnt ≤ srcDoneCnt + 1`), and when idle (`srcReqCnt = srcDoneCnt`),
    destination is idle and logs have equal length. -/
theorem req_resp_transaction_conservation {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    s.srcDoneCnt ≤ s.srcReqCnt ∧
    s.srcReqCnt ≤ s.srcDoneCnt + 1 ∧
    (s.srcReqCnt = s.srcDoneCnt →
      s.dstState = .idle ∧ s.srcWaitAck = false ∧ s.srcRespValid = false ∧
      s.reqLog.length = s.respLog.length) := by
  have h1 := hinv.done_le_resp; have h2 := hinv.resp_le_ackS
  have h3 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h4 := hinv.ackS0_le_dack; have h5 := hinv.dack_le_dreq
  have h6 := hinv.dreq_le_reqS
  have h7 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h8 := hinv.reqS0_le_sreq
  refine ⟨by omega, hinv.sreq_le_succ, fun heq => ?_⟩
  have hdd : s.dstAckCnt = s.dstReqCnt := by omega
  have hwf : s.srcWaitAck = false := by
    cases hw : s.srcWaitAck with
    | false => rfl
    | true => have := hinv.wait_ack_iff.mp hw; omega
  have hrf : s.srcRespValid = false := by
    cases hr : s.srcRespValid with
    | false => rfl
    | true => have := hinv.resp_v_iff.mp hr; omega
  refine ⟨hinv.dst_idle_iff.mpr hdd, hwf, hrf, by rw [hinv.req_log_eq, hinv.resp_log_eq]; omega⟩

/-- Roundtrip Data Refinement Theorem: whenever destination presents a valid request
    (`dstReqValid = true`), `dstReqData = curReq`; whenever source presents a valid
    response (`srcRespValid = true`), `srcRespData = curResp` and `respLog.getLast? = some srcRespData`. -/
theorem req_resp_roundtrip_refinement {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s) :
    (s.dstReqValid = true → s.dstReqData = s.curReq) ∧
    (s.srcRespValid = true →
      s.srcRespData = s.curResp ∧ s.respLog.getLast? = some s.srcRespData) := by
  refine ⟨hinv.dst_req_d_eq, fun hrv => ?_⟩
  have hda : 0 < s.dstAckCnt := by
    have := hinv.resp_v_iff.mp hrv
    have := hinv.resp_le_ackS
    have := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have := hinv.ackS0_le_dack
    omega
  have hrd := hinv.src_rdata_eq hrv
  exact ⟨hrd, hrd ▸ hinv.resp_last_ok hda⟩

/-- Watchdog Timeout Preservation Theorem: asserting `srcTimeout` when `toCnt = timeoutMax`
    while `srcWaitAck = true` and awaiting ack preserves `ReqRespInv` without corrupting
    counters or holding registers. -/
theorem req_resp_timeout_preserves_inv {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespSrcIn reqW) (qAck0 : Bool)
    (hinv : ReqRespInv hst s₁) (hpos : 0 < timeoutMax)
    (h_rst : s₁.srcRstN = true) (h_ack : s₁.ackWire.sample qAck0)
    (h_wait : s₁.srcWaitAck = true) (h_to : s₁.toCnt = timeoutMax)
    (h_neq : (s₁.srcReqTog != s₁.ackSync ⟨stages - 1, by omega⟩) = true) :
    let s₂ := reqRespSrcUpdate hst s₁ inp qAck0
    ReqRespInv hst s₂ ∧ s₂.srcTimeout = true := by
  have hinv2 := req_resp_inv_preserved hst s₁ _ (.srcTick inp) hinv
    (ReqRespStep.srcTick s₁ inp qAck0 h_rst h_ack)
  have hready_f : s₁.srcReqReady hst = false := by
    simp [ReqRespState.srcReqReady, h_wait]
  have hacc_f : rrAcc hst s₁ inp = false := by
    simp [rrAcc, hready_f]
  have hnz : (timeoutMax == 0) = false := beq_false_of_ne (by omega)
  refine ⟨hinv2, ?_⟩
  dsimp [reqRespSrcUpdate]
  simp [hnz, hacc_f, h_wait, h_to, h_neq]

/-- When `TIMEOUT_W = 0` (`timeoutMax = 0`), `srcTimeout` is always `false`. -/
theorem req_resp_zero_timeout_always_false {reqW respW stages : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages 0) (hinv : ReqRespInv hst s) :
    s.srcTimeout = false :=
  hinv.zero_to_quiet rfl

/-- Destination Request Integrity Theorem: whenever destination presents `dstReqValid = true`,
    `dstReqData` matches the exact word recorded in `dstReqLog.getLast?` and `dstReqLog.length = s.dstReqCnt`. -/
theorem req_resp_dst_req_integrity {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespState reqW respW stages timeoutMax) (hinv : ReqRespInv hst s)
    (hdv : s.dstReqValid = true) :
    s.dstReqData = s.curReq ∧ s.dstReqLog.getLast? = some s.dstReqData ∧
    s.dstReqLog.length = s.srcReqCnt := by
  have hst_w := hinv.dst_req_v_eq.mp hdv
  have hlt := hinv.dst_req_lt (by rw [hst_w]; decide)
  have h1 := hinv.dreq_le_reqS
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h3 := hinv.reqS0_le_sreq
  have h4 := hinv.done_le_resp; have h5 := hinv.resp_le_ackS
  have h6 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h7 := hinv.ackS0_le_dack; have h8 := hinv.sreq_le_succ
  have heq : s.dstReqCnt = s.srcReqCnt := by omega
  have hrd := hinv.dst_req_d_eq hdv
  exact ⟨hrd, hrd ▸ hinv.dst_req_last_ok heq (by omega), by rw [hinv.dst_req_log_eq, heq]⟩

/-- Destination Capture Progress Theorem (Liveness): when `dstState = .idle` and
    `dstReqPending = true`, a `.dstTick` launches `dstReqValid = true` with `dstReqData = s₁.curReq`,
    sets `dstState = .waitReq`, and preserves `ReqRespInv`. -/
theorem req_resp_dst_capture_progress {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespState reqW respW stages timeoutMax) (inp : ReqRespDstIn respW)
    (hinv : ReqRespInv hst s₁) (hstep : ReqRespStep hst s₁ (.dstTick inp) s₂)
    (hidle : s₁.dstState = .idle) (hpend : s₁.dstReqPending hst = true) :
    ReqRespInv hst s₂ ∧ s₂.dstReqValid = true ∧ s₂.dstState = .waitReq ∧ s₂.dstReqData = s₁.curReq := by
  have hinv2 := req_resp_inv_preserved hst s₁ s₂ (.dstTick inp) hinv hstep
  have hst1 : rrStart hst s₁ = true := by simp [rrStart, hidle, hpend]
  have hdak := hinv.dst_idle_iff.mp hidle
  have hpend_c : s₁.reqSyncCnt ⟨stages - 1, by omega⟩ = s₁.dstAckCnt + 1 :=
    (rr_dst_pend_iff hst s₁ hinv).mp hpend
  have h1 := hinv.dreq_le_reqS
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h3 := hinv.reqS0_le_sreq
  have hreq : s₁.reqHold = s₁.curReq := hinv.req_hold_eq (by omega)
  cases hstep
  refine ⟨hinv2, by simp [reqRespDstUpdate, hst1], by simp [reqRespDstUpdate, hst1],
    by simp [reqRespDstUpdate, hst1, hreq]⟩

/-! ### `COORD_RST = 1` Coordinated-Reset Extension (`cdcforge_req_resp.sv`) -/

structure ReqRespCoordState (reqW respW stages timeoutMax : Nat) where
  coordRst : Bool
  drst     : DualResetState stages
  rr       : ReqRespState reqW respW stages timeoutMax

def ReqRespCoordState.initCoordAsserted (reqW respW stages timeoutMax : Nat)
    (initReq : BitVec reqW := 0#reqW) (initResp : BitVec respW := 0#respW)
    (coordRst : Bool := true) : ReqRespCoordState reqW respW stages timeoutMax :=
  { coordRst := coordRst
  , drst := DualResetState.initAsserted stages
  , rr := ReqRespState.init reqW respW stages timeoutMax initReq initResp false false }

def ReqRespCoordState.srcRstBusy {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Bool :=
  if s.coordRst then s.drst.srcRstBusy hst else false

def ReqRespCoordState.dstRstBusy {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Bool :=
  if s.coordRst then s.drst.dstRstBusy hst else false

def ReqRespCoordState.srcReqReady {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Bool :=
  !s.srcRstBusy hst && s.rr.srcReqReady hst

def ReqRespCoordState.dstReqValid {reqW respW stages timeoutMax : Nat}
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Bool :=
  s.rr.dstReqValid

def ReqRespCoordState.srcRespValid {reqW respW stages timeoutMax : Nat}
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Bool :=
  s.rr.srcRespValid

private def rrQuiet {reqW respW stages timeoutMax : Nat}
    (m : ReqRespState reqW respW stages timeoutMax) : Prop :=
  m.srcReqTog = false ∧ m.srcWaitAck = false ∧ m.srcRespValid = false ∧ m.srcRespData = 0#respW ∧
  m.srcTimeout = false ∧ m.toCnt = 0 ∧
  m.dstState = .idle ∧ m.dstReqValid = false ∧ m.dstReqData = 0#reqW ∧ m.dstAckTog = false ∧
  m.reqWire.val = false ∧ m.reqWire.pendingOld = none ∧
  m.ackWire.val = false ∧ m.ackWire.pendingOld = none ∧
  (∀ k : Fin stages, m.reqSync k = false ∧ m.reqSyncCnt k = 0 ∧ m.ackSync k = false ∧ m.ackSyncCnt k = 0) ∧
  m.srcReqCnt = 0 ∧ m.dstReqCnt = 0 ∧ m.dstAckCnt = 0 ∧ m.srcRespCnt = 0 ∧ m.srcDoneCnt = 0 ∧
  m.reqLog = [] ∧ m.dstReqLog = [] ∧ m.respLog = []

private def resetRrKeepHolds {reqW respW stages timeoutMax : Nat}
    (initReq : BitVec reqW) (initResp : BitVec respW) (sr dr : Bool := false) :
    ReqRespState reqW respW stages timeoutMax :=
  ReqRespState.init reqW respW stages timeoutMax initReq initResp sr dr

private theorem rrQuiet_init (reqW respW stages timeoutMax : Nat)
    (initReq : BitVec reqW) (initResp : BitVec respW) (sr dr : Bool) :
    rrQuiet (ReqRespState.init reqW respW stages timeoutMax initReq initResp sr dr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rrQuiet_inv {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {m : ReqRespState reqW respW stages timeoutMax} (hq : rrQuiet m) (sr dr : Bool) :
    @ReqRespInv reqW respW stages timeoutMax hst { m with srcRstN := sr, dstRstN := dr } := by
  rcases hq with ⟨hstog, hswa, hsrv, hsrd, hsto, htoc, hdst, hdrv, hdrd, hdat,
    hrwv, hrwp, hawv, hawp, hchains, hsrc, hdreq, hdack, hsrsp, hsdn, hrl, hdrl, hrspl⟩
  refine
    { stog := by simp [hstog, hsrc, parityBit]
    , rs := fun i => by simp [(hchains i).1, (hchains i).2.1, parityBit]
    , dtog := by simp [hdat, hdack, parityBit]
    , as_eq := fun i => by simp [(hchains i).2.2.1, (hchains i).2.2.2, parityBit]
    , rwv := by simp [hrwv, hstog]
    , rwp := fun _ h => by simp [hrwp] at h
    , awv := by simp [hawv, hdat]
    , awp := fun _ h => by simp [hawp] at h
    , rmono := fun i j _ => by simp [(hchains i).2.1, (hchains j).2.1]
    , amono := fun i j _ => by simp [(hchains i).2.2.2, (hchains j).2.2.2]
    , done_le_resp := by simp [hsdn, hsrsp]
    , resp_le_ackS := by simp [hsrsp, (hchains ⟨stages - 1, by omega⟩).2.2.2]
    , ackS0_le_dack := by simp [(hchains ⟨0, by omega⟩).2.2.2, hdack]
    , dack_le_dreq := by simp [hdack, hdreq]
    , dreq_le_reqS := by simp [hdreq, (hchains ⟨stages - 1, by omega⟩).2.1]
    , reqS0_le_sreq := by simp [(hchains ⟨0, by omega⟩).2.1, hsrc]
    , sreq_le_succ := by simp [hsrc, hsdn]
    , wait_ack_iff := by simp [hswa, hsrsp, hsrc]
    , resp_v_iff := by simp [hsrv, hsdn, hsrsp]
    , dst_idle_iff := by simp [hdst, hdack, hdreq]
    , dst_req_lt := fun h => absurd hdst h
    , dst_req_v_eq := by simp [hdrv, hdst]
    , dst_req_d_eq := fun h => by simp [hdrv] at h
    , req_hold_eq := fun h => by simp [hdack, hsrc] at h
    , resp_hold_eq := fun h => by simp [hsrsp, hdack] at h
    , src_rdata_eq := fun h => by simp [hsrv] at h
    , req_log_eq := by simp [hrl, hsrc]
    , dst_req_log_eq := by simp [hdrl, hdreq]
    , dst_req_last_ok := fun _ h => by simp [hdreq] at h
    , resp_log_eq := by simp [hrspl, hdack]
    , resp_last_ok := fun h => by simp [hdack] at h
    , to_cnt_le := by simp [htoc]
    , zero_to_quiet := fun _ => hsto }

private theorem rrQuiet_src_quiet {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {m : ReqRespState reqW respW stages timeoutMax} (hq : rrQuiet m)
    (inp : ReqRespSrcIn reqW) (h_no_acc : (inp.reqValid && m.srcReqReady hst) = false)
    {qAck0 : Bool} (ha : m.ackWire.sample qAck0) :
    rrQuiet (reqRespSrcUpdate hst m inp qAck0) := by
  rcases hq with ⟨hstog, hswa, hsrv, hsrd, hsto, htoc, hdst, hdrv, hdrd, hdat,
    hrwv, hrwp, hawv, hawp, hchains, hsrc, hdreq, hdack, hsrsp, hsdn, hrl, hdrl, hrspl⟩
  have hqa0 : qAck0 = false := by
    cases hqa : qAck0
    · rfl
    · simp_all [BoolWire.sample, BoolSample]
  subst hqa0
  have hacc : rrAcc hst m inp = false := by simp [rrAcc, h_no_acc]
  have hcap : rrCap hst m inp = false := by simp [rrCap, hswa]
  have hret : rrRet hst m inp = false := by simp [rrRet, hsrv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdst, hdrv, hdrd, hdat, ?_, ?_,
    by simp [reqRespSrcUpdate, hawv], by simp [reqRespSrcUpdate], fun i => ?_,
    ?_, hdreq, hdack, ?_, ?_, ?_, hdrl, hrspl⟩
  · simp [reqRespSrcUpdate, hacc, hstog]
  · simp [reqRespSrcUpdate, hacc, hcap, hswa]
  · simp [reqRespSrcUpdate, hacc, hcap, hret, hsrv]
  · simp [reqRespSrcUpdate, hcap, hsrd]
  · dsimp [reqRespSrcUpdate]
    by_cases ht0 : timeoutMax == 0
    · simp [ht0]
    · simp [ht0, hacc, hswa, hsto]
  · dsimp [reqRespSrcUpdate]
    by_cases ht0 : timeoutMax == 0
    · simp [ht0]
    · simp [ht0, hacc, hswa]
  · simp [reqRespSrcUpdate, hacc, hstog, hrwv, BoolWire.launch]
  · dsimp [reqRespSrcUpdate]; unfold BoolWire.launch
    simp [hacc, hstog, hrwv, hrwp]
  · by_cases hi0 : i.val = 0
    · simp [reqRespSrcUpdate, shiftStage, hi0, resolveStage0Cnt, hawv, hdat, hdack,
        (hchains i).1, (hchains i).2.1]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [reqRespSrcUpdate, hchains]
      · simp [reqRespSrcUpdate, hchains]
      · simp [reqRespSrcUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.2.1]
      · simp [reqRespSrcUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.2.2]
  · simp [reqRespSrcUpdate, hacc, hsrc]
  · simp [reqRespSrcUpdate, hcap, hsrsp]
  · simp [reqRespSrcUpdate, hret, hsdn]
  · simp [reqRespSrcUpdate, hacc, hrl]

private theorem rrQuiet_dst_quiet {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    {m : ReqRespState reqW respW stages timeoutMax} (hq : rrQuiet m)
    (inp : ReqRespDstIn respW) {qReq0 : Bool} (hr : m.reqWire.sample qReq0) :
    rrQuiet (reqRespDstUpdate hst m inp qReq0) := by
  rcases hq with ⟨hstog, hswa, hsrv, hsrd, hsto, htoc, hdst, hdrv, hdrd, hdat,
    hrwv, hrwp, hawv, hawp, hchains, hsrc, hdreq, hdack, hsrsp, hsdn, hrl, hdrl, hrspl⟩
  have hqr0 : qReq0 = false := by
    cases hqr : qReq0
    · rfl
    · simp_all [BoolWire.sample, BoolSample]
  subst hqr0
  have hst1 : rrStart hst m = false := by
    simp [rrStart, ReqRespState.dstReqPending, ReqRespState.dstReqSync,
      (hchains ⟨stages - 1, by omega⟩).1, hdat]
  have hda1 : rrAccDst m inp = false := by simp [rrAccDst, hdst]
  have hsd1 : rrSend m inp = false := by simp [rrSend, hdst]
  refine ⟨hstog, hswa, hsrv, hsrd, hsto, htoc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_,
    hsrc, ?_, ?_, hsrsp, hsdn, hrl, ?_, ?_⟩
  · simp [reqRespDstUpdate, hst1, hda1, hsd1, hdst]
  · simp [reqRespDstUpdate, hst1, hda1, hdrv]
  · simp [reqRespDstUpdate, hst1, hdrd]
  · simp [reqRespDstUpdate, hsd1, hdat]
  · simp [reqRespDstUpdate, hrwv]
  · simp [reqRespDstUpdate]
  · simp [reqRespDstUpdate, hsd1, hawv, hdat, BoolWire.launch]
  · dsimp [reqRespDstUpdate]; unfold BoolWire.launch
    simp [hsd1, hawv, hawp, hdat]
  · by_cases hi0 : i.val = 0
    · simp [reqRespDstUpdate, shiftStage, hi0, resolveStage0Cnt, hrwv, hstog, hsrc,
        (hchains i).2.2.1, (hchains i).2.2.2]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [reqRespDstUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).1]
      · simp [reqRespDstUpdate, shiftStage, hi0, (hchains ⟨i.val - 1, by omega⟩).2.1]
      · simp [reqRespDstUpdate, hchains]
      · simp [reqRespDstUpdate, hchains]
  · simp [reqRespDstUpdate, hst1, hdreq]
  · simp [reqRespDstUpdate, hsd1, hdack]
  · simp [reqRespDstUpdate, hst1, hdrl]
  · simp [reqRespDstUpdate, hsd1, hrspl]

inductive ReqRespCoordEvent (reqW respW : Nat) where
  | srcTick (inp : ReqRespSrcIn reqW)
  | dstTick (inp : ReqRespDstIn respW)
  | bothTick (sinp : ReqRespSrcIn reqW) (dinp : ReqRespDstIn respW)
  | assertSrcRst (initReq : BitVec reqW) (initResp : BitVec respW)
  | assertDstRst (initReq : BitVec reqW) (initResp : BitVec respW)
  | deassertSrcRst
  | deassertDstRst
  | rstDirect (initReq : BitVec reqW) (initResp : BitVec respW)
  deriving DecidableEq, Repr

inductive ReqRespCoordStep {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2) :
    ReqRespCoordState reqW respW stages timeoutMax → ReqRespCoordEvent reqW respW →
    ReqRespCoordState reqW respW stages timeoutMax → Prop where
  | srcTick (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (inp : ReqRespSrcIn reqW) (qAck0 : Bool)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .srcTick drst')
      (h_ack : s.rr.ackWire.sample qAck0) :
      ReqRespCoordStep hst s (.srcTick inp)
        (if s.drst.srcSrstN hst then
          { s with drst := drst', rr := reqRespSrcUpdate hst s.rr { inp with reqValid := inp.reqValid && !(s.drst.srcRstBusy hst) } qAck0 }
         else
          { s with drst := drst', rr := { s.rr with srcRstN := drst'.srcSrstN hst } })
  | dstTick (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (inp : ReqRespDstIn respW) (qReq0 : Bool)
      (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .dstTick drst')
      (h_req : s.rr.reqWire.sample qReq0) :
      ReqRespCoordStep hst s (.dstTick inp)
        (if s.drst.dstSrstN hst then
          { s with drst := drst', rr := reqRespDstUpdate hst s.rr inp qReq0 }
         else
          { s with drst := drst', rr := { s.rr with dstRstN := drst'.dstSrstN hst } })
  | bothTick (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (sinp : ReqRespSrcIn reqW) (dinp : ReqRespDstIn respW)
      (qReq0 qAck0 : Bool) (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .bothTick drst')
      (h_req : s.rr.reqWire.sample qReq0) (h_ack : s.rr.ackWire.sample qAck0) :
      ReqRespCoordStep hst s (.bothTick sinp dinp)
        (if (s.drst.srcSrstN hst && s.drst.dstSrstN hst) then
          { s with drst := drst', rr := reqRespBothUpdate hst s.rr { sinp with reqValid := sinp.reqValid && !(s.drst.srcRstBusy hst) } dinp qReq0 qAck0 }
         else
          { s with
            drst := drst'
            rr := { s.rr with srcRstN := drst'.srcSrstN hst, dstRstN := drst'.dstSrstN hst } })
  | assertSrcRst (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (initReq : BitVec reqW) (initResp : BitVec respW)
      (h_c : s.coordRst = true) (h_dr : DualResetStep hst s.drst .assertSrc drst') :
      ReqRespCoordStep hst s (.assertSrcRst initReq initResp)
        { coordRst := true
        , drst := drst'
        , rr := resetRrKeepHolds initReq initResp false false }
  | assertDstRst (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (initReq : BitVec reqW) (initResp : BitVec respW)
      (h_c : s.coordRst = true) (h_dr : DualResetStep hst s.drst .assertDst drst') :
      ReqRespCoordStep hst s (.assertDstRst initReq initResp)
        { coordRst := true
        , drst := drst'
        , rr := resetRrKeepHolds initReq initResp false false }
  | deassertSrcRst (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .deassertSrc drst') :
      ReqRespCoordStep hst s .deassertSrcRst
        (if drst'.combArstN then { s with drst := drst' }
         else { coordRst := true, drst := drst', rr := resetRrKeepHolds (0#reqW) (0#respW) false false })
  | deassertDstRst (s : ReqRespCoordState reqW respW stages timeoutMax)
      (drst' : DualResetState stages) (h_c : s.coordRst = true)
      (h_dr : DualResetStep hst s.drst .deassertDst drst') :
      ReqRespCoordStep hst s .deassertDstRst
        (if drst'.combArstN then { s with drst := drst' }
         else { coordRst := true, drst := drst', rr := resetRrKeepHolds (0#reqW) (0#respW) false false })
  | rstDirect (s : ReqRespCoordState reqW respW stages timeoutMax)
      (initReq : BitVec reqW) (initResp : BitVec respW) :
      ReqRespCoordStep hst s (.rstDirect initReq initResp)
        { coordRst := false
        , drst := DualResetState.initAsserted stages
        , rr := ReqRespState.init reqW respW stages timeoutMax initReq initResp true true }

structure ReqRespCoordInv {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s : ReqRespCoordState reqW respW stages timeoutMax) : Prop where
  rr_inv : ReqRespInv hst s.rr
  drst_inv : DualResetInv hst s.drst
  coord_src_eq : s.coordRst = true → s.rr.srcRstN = s.drst.srcSrstN hst
  coord_dst_eq : s.coordRst = true → s.rr.dstRstN = s.drst.dstSrstN hst
  coord_busy_quiet : s.coordRst = true →
    (s.drst.srcSrstN hst = false ∨ s.drst.dstSrstN hst = false) → rrQuiet s.rr

theorem req_resp_coord_inv_init (reqW respW stages timeoutMax : Nat) (hst : stages ≥ 2)
    (initReq : BitVec reqW := 0#reqW) (initResp : BitVec respW := 0#respW)
    (coordRst : Bool := true) :
    ReqRespCoordInv hst
      (ReqRespCoordState.initCoordAsserted reqW respW stages timeoutMax initReq initResp coordRst) :=
  { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst initReq initResp false false
  , drst_inv := dual_reset_inv_init stages hst
  , coord_src_eq := (fun _ => rfl)
  , coord_dst_eq := (fun _ => rfl)
  , coord_busy_quiet := (fun _ _ => rrQuiet_init reqW respW stages timeoutMax initReq initResp false false) }

private theorem drst_src_tick_mono_rr {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .srcTick d') (ht : d.srcSrstN hst = true) :
    d'.srcSrstN hst = true := by
  cases hdr with
  | srcTick srcRst' _ h_src _ =>
    have har : d.srcRst.arstN = true := by
      cases h : d.srcRst.arstN with
      | false =>
        have hf := async_assert_immediate hst d.srcRst hi.src_inv h
        change d.srcSrstN hst = false at hf
        rw [ht] at hf; cases hf
      | true => rfl
    exact (monotonic_glitch_free_release hst d.srcRst srcRst' hi.src_inv ht har h_src).2

private theorem drst_dst_tick_mono_rr {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .dstTick d') (ht : d.dstSrstN hst = true) :
    d'.dstSrstN hst = true := by
  cases hdr with
  | dstTick dstRst' _ h_dst _ =>
    have har : d.dstRst.arstN = true := by
      cases h : d.dstRst.arstN with
      | false =>
        have hf := async_assert_immediate hst d.dstRst hi.dst_inv h
        change d.dstSrstN hst = false at hf
        rw [ht] at hf; cases hf
      | true => rfl
    exact (monotonic_glitch_free_release hst d.dstRst dstRst' hi.dst_inv ht har h_dst).2

private theorem drst_both_tick_mono_rr {stages : Nat} (hst : stages ≥ 2)
    {d d' : DualResetState stages} (hi : DualResetInv hst d)
    (hdr : DualResetStep hst d .bothTick d') :
    (d.srcSrstN hst = true → d'.srcSrstN hst = true) ∧
    (d.dstSrstN hst = true → d'.dstSrstN hst = true) := by
  cases hdr with
  | bothTick srcRst' dstRst' _ _ h_src h_dst _ _ =>
    refine ⟨?_, ?_⟩
    · intro ht
      have har : d.srcRst.arstN = true := by
        cases h : d.srcRst.arstN with
        | false =>
          have hf := async_assert_immediate hst d.srcRst hi.src_inv h
          change d.srcSrstN hst = false at hf
          rw [ht] at hf; cases hf
        | true => rfl
      exact (monotonic_glitch_free_release hst d.srcRst srcRst' hi.src_inv ht har h_src).2
    · intro ht
      have har : d.dstRst.arstN = true := by
        cases h : d.dstRst.arstN with
        | false =>
          have hf := async_assert_immediate hst d.dstRst hi.dst_inv h
          change d.dstSrstN hst = false at hf
          rw [ht] at hf; cases hf
        | true => rfl
      exact (monotonic_glitch_free_release hst d.dstRst dstRst' hi.dst_inv ht har h_dst).2

theorem req_resp_coord_inv_preserved {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespCoordState reqW respW stages timeoutMax) (ev : ReqRespCoordEvent reqW respW)
    (hinv : ReqRespCoordInv hst s₁) (hstep : ReqRespCoordStep hst s₁ ev s₂) :
    ReqRespCoordInv hst s₂ := by
  cases hstep with
  | srcTick drst' inp qAck0 h_c h_dr h_ack =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .srcTick hinv.drst_inv h_dr
    have h_deq : drst'.dstSrstN hst = s₁.drst.dstSrstN hst := by cases h_dr; rfl
    cases hsn : s₁.drst.srcSrstN hst with
    | true =>
      have hsr : s₁.rr.srcRstN = true := (hinv.coord_src_eq h_c).trans hsn
      have hsr' := drst_src_tick_mono_rr hst hinv.drst_inv h_dr hsn
      simp only [↓reduceIte]
      have hm := req_resp_inv_preserved hst s₁.rr _ (.srcTick { inp with reqValid := inp.reqValid && !(s₁.drst.srcRstBusy hst) })
        hinv.rr_inv (ReqRespStep.srcTick s₁.rr _ qAck0 hsr h_ack)
      exact
        { rr_inv := hm
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => by simp [reqRespSrcUpdate, hsr, hsr'])
        , coord_dst_eq := (fun _ => by simp [reqRespSrcUpdate, h_deq, hinv.coord_dst_eq h_c])
        , coord_busy_quiet := (fun _ hor => by
            have hdf : s₁.drst.dstSrstN hst = false := by
              rcases hor with h | h
              · rw [hsr'] at h; cases h
              · exact h_deq ▸ h
            have hq1 := hinv.coord_busy_quiet h_c (Or.inr hdf)
            have hsb : s₁.drst.srcRstBusy hst = true := by
              cases hb : s₁.drst.srcRstBusy hst with
              | true => rfl
              | false => have := (src_not_busy_implies_both_released hst s₁.drst hinv.drst_inv hb).2; rw [hdf] at this; cases this
            exact rrQuiet_src_quiet hst hq1 _ (by simp [hsb]) h_ack) }
    | false =>
      have hq1 := hinv.coord_busy_quiet h_c (Or.inl hsn)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { rr_inv := rrQuiet_inv hst hq1 (drst'.srcSrstN hst) s₁.rr.dstRstN
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => by simp [h_deq, hinv.coord_dst_eq h_c])
        , coord_busy_quiet := (fun _ _ => hq1) }
  | dstTick drst' inp qReq0 h_c h_dr h_req =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .dstTick hinv.drst_inv h_dr
    have h_seq : drst'.srcSrstN hst = s₁.drst.srcSrstN hst := by cases h_dr; rfl
    cases hdn : s₁.drst.dstSrstN hst with
    | true =>
      have hdr : s₁.rr.dstRstN = true := (hinv.coord_dst_eq h_c).trans hdn
      have hdr' := drst_dst_tick_mono_rr hst hinv.drst_inv h_dr hdn
      simp only [↓reduceIte]
      have hm := req_resp_inv_preserved hst s₁.rr _ (.dstTick inp)
        hinv.rr_inv (ReqRespStep.dstTick s₁.rr inp qReq0 hdr h_req)
      exact
        { rr_inv := hm
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => by simp [reqRespDstUpdate, h_seq, hinv.coord_src_eq h_c])
        , coord_dst_eq := (fun _ => by simp [reqRespDstUpdate, hdr, hdr'])
        , coord_busy_quiet := (fun _ hor => by
            have hsf : s₁.drst.srcSrstN hst = false := by
              rcases hor with h | h
              · exact h_seq ▸ h
              · rw [hdr'] at h; cases h
            exact rrQuiet_dst_quiet hst (hinv.coord_busy_quiet h_c (Or.inl hsf)) inp h_req) }
    | false =>
      have hq1 := hinv.coord_busy_quiet h_c (Or.inr hdn)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { rr_inv := rrQuiet_inv hst hq1 s₁.rr.srcRstN (drst'.dstSrstN hst)
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => by simp [h_seq, hinv.coord_src_eq h_c])
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => hq1) }
  | bothTick drst' sinp dinp qReq0 qAck0 h_c h_dr h_req h_ack =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .bothTick hinv.drst_inv h_dr
    have hmono := drst_both_tick_mono_rr hst hinv.drst_inv h_dr
    cases hbd : (s₁.drst.srcSrstN hst && s₁.drst.dstSrstN hst) with
    | true =>
      have hsn : s₁.drst.srcSrstN hst = true := by cases h : s₁.drst.srcSrstN hst <;> simp_all
      have hdn : s₁.drst.dstSrstN hst = true := by cases h : s₁.drst.dstSrstN hst <;> simp_all
      have hsr : s₁.rr.srcRstN = true := (hinv.coord_src_eq h_c).trans hsn
      have hdr : s₁.rr.dstRstN = true := (hinv.coord_dst_eq h_c).trans hdn
      have hsr' := hmono.1 hsn
      have hdr' := hmono.2 hdn
      simp only [↓reduceIte]
      have hm := req_resp_inv_preserved hst s₁.rr _
        (.bothTick { sinp with reqValid := sinp.reqValid && !(s₁.drst.srcRstBusy hst) } dinp)
        hinv.rr_inv (ReqRespStep.bothTick s₁.rr _ dinp qReq0 qAck0 hsr hdr h_req h_ack)
      exact
        { rr_inv := hm
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => by simp [reqRespBothUpdate, reqRespDstUpdate, hsr, hsr'])
        , coord_dst_eq := (fun _ => by simp [reqRespBothUpdate, reqRespDstUpdate, hdr, hdr'])
        , coord_busy_quiet := (fun _ hor => by rcases hor with h | h <;> first | (rw [hsr'] at h; cases h) | (rw [hdr'] at h; cases h)) }
    | false =>
      have hor : s₁.drst.srcSrstN hst = false ∨ s₁.drst.dstSrstN hst = false := by
        cases hs : s₁.drst.srcSrstN hst <;> cases hd : s₁.drst.dstSrstN hst <;> simp_all
      have hq1 := hinv.coord_busy_quiet h_c hor
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact
        { rr_inv := rrQuiet_inv hst hq1 (drst'.srcSrstN hst) (drst'.dstSrstN hst)
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => hq1) }
  | assertSrcRst drst' initReq initResp _ h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .assertSrc hinv.drst_inv h_dr
    cases h_dr
    exact
      { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst initReq initResp false false
      , drst_inv := hdr_inv'
      , coord_src_eq := (fun _ => rfl)
      , coord_dst_eq := (fun _ => rfl)
      , coord_busy_quiet := (fun _ _ => rrQuiet_init reqW respW stages timeoutMax initReq initResp false false) }
  | assertDstRst drst' initReq initResp _ h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .assertDst hinv.drst_inv h_dr
    cases h_dr
    exact
      { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst initReq initResp false false
      , drst_inv := hdr_inv'
      , coord_src_eq := (fun _ => rfl)
      , coord_dst_eq := (fun _ => rfl)
      , coord_busy_quiet := (fun _ _ => rrQuiet_init reqW respW stages timeoutMax initReq initResp false false) }
  | deassertSrcRst drst' h_c h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .deassertSrc hinv.drst_inv h_dr
    cases h_dr
    cases hd : s₁.drst.dstArstN with
    | false =>
      simp only [deassertResetOnly, Bool.false_eq_true, ↓reduceIte, DualResetState.combArstN, forceAsyncReset, Bool.and_false]
      exact
        { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst (0#reqW) (0#respW) false false
        , drst_inv := by simpa [deassertResetOnly, hd, forceAsyncReset] using hdr_inv'
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => rrQuiet_init reqW respW stages timeoutMax (0#reqW) (0#respW) false false) }
    | true =>
      simp only [deassertResetOnly, hd, ↓reduceIte, DualResetState.combArstN, Bool.and_self] at hdr_inv' ⊢
      exact
        { rr_inv := hinv.rr_inv
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun hc => by
            cases ha : s₁.drst.srcRst.arstN <;>
              simpa [DualResetState.srcSrstN, ResetSyncState.srstN] using hinv.coord_src_eq hc)
        , coord_dst_eq := (fun hc => by
            cases ha : s₁.drst.dstRst.arstN <;>
              simpa [DualResetState.dstSrstN, ResetSyncState.srstN] using hinv.coord_dst_eq hc)
        , coord_busy_quiet := (fun hc hor => by
            apply hinv.coord_busy_quiet hc
            cases ha1 : s₁.drst.srcRst.arstN <;> cases ha2 : s₁.drst.dstRst.arstN <;>
              simp_all [DualResetState.srcSrstN, DualResetState.dstSrstN, ResetSyncState.srstN]) }
  | deassertDstRst drst' h_c h_dr =>
    have hdr_inv' := dual_reset_inv_preserved hst s₁.drst drst' .deassertDst hinv.drst_inv h_dr
    cases h_dr
    cases hs : s₁.drst.srcArstN with
    | false =>
      simp only [deassertResetOnly, Bool.false_eq_true, ↓reduceIte, DualResetState.combArstN, forceAsyncReset, Bool.false_and]
      exact
        { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst (0#reqW) (0#respW) false false
        , drst_inv := by simpa [deassertResetOnly, hs, forceAsyncReset] using hdr_inv'
        , coord_src_eq := (fun _ => rfl)
        , coord_dst_eq := (fun _ => rfl)
        , coord_busy_quiet := (fun _ _ => rrQuiet_init reqW respW stages timeoutMax (0#reqW) (0#respW) false false) }
    | true =>
      simp only [deassertResetOnly, hs, Bool.and_self, ↓reduceIte, DualResetState.combArstN] at hdr_inv' ⊢
      exact
        { rr_inv := hinv.rr_inv
        , drst_inv := hdr_inv'
        , coord_src_eq := (fun hc => by
            cases ha : s₁.drst.srcRst.arstN <;>
              simpa [DualResetState.srcSrstN, ResetSyncState.srstN] using hinv.coord_src_eq hc)
        , coord_dst_eq := (fun hc => by
            cases ha : s₁.drst.dstRst.arstN <;>
              simpa [DualResetState.dstSrstN, ResetSyncState.srstN] using hinv.coord_dst_eq hc)
        , coord_busy_quiet := (fun hc hor => by
            apply hinv.coord_busy_quiet hc
            cases ha1 : s₁.drst.srcRst.arstN <;> cases ha2 : s₁.drst.dstRst.arstN <;>
              simp_all [DualResetState.srcSrstN, DualResetState.dstSrstN, ResetSyncState.srstN]) }
  | rstDirect initReq initResp =>
    exact
      { rr_inv := req_resp_inv_init reqW respW stages timeoutMax hst initReq initResp true true
      , drst_inv := dual_reset_inv_init stages hst
      , coord_src_eq := (fun h => by cases h)
      , coord_dst_eq := (fun h => by cases h)
      , coord_busy_quiet := (fun h _ => by cases h) }

/-- Unilateral Coordinated Reset Safety Theorem (`COORD_RST = 1`):
    Asserting EITHER `.assertSrcRst` OR `.assertDstRst` immediately forces BOTH `srcRstN = false`,
    `dstRstN = false`, `srcRstBusy = true`, `dstRstBusy = true`, `srcReqReady = false`,
    `dstReqValid = false`, `srcRespValid = false`, and `srcReqCnt = 0`, preserving `ReqRespCoordInv`. -/
theorem req_resp_coord_reset_safe {reqW respW stages timeoutMax : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : ReqRespCoordState reqW respW stages timeoutMax)
    (initReq : BitVec reqW) (initResp : BitVec respW)
    (hinv : ReqRespCoordInv hst s₁)
    (hstep : ReqRespCoordStep hst s₁ (.assertSrcRst initReq initResp) s₂ ∨
             ReqRespCoordStep hst s₁ (.assertDstRst initReq initResp) s₂) :
    ReqRespCoordInv hst s₂ ∧
    s₂.rr.srcRstN = false ∧ s₂.rr.dstRstN = false ∧
    s₂.srcRstBusy hst = true ∧ s₂.dstRstBusy hst = true ∧
    s₂.srcReqReady hst = false ∧ s₂.dstReqValid = false ∧
    s₂.srcRespValid = false ∧ s₂.rr.srcReqCnt = 0 := by
  rcases hstep with ha | hb
  · have hinv2 := req_resp_coord_inv_preserved hst s₁ s₂ _ hinv ha
    cases ha with
    | assertSrcRst _ _ _ _ h_dr =>
      cases h_dr
      exact ⟨hinv2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hinv2 := req_resp_coord_inv_preserved hst s₁ s₂ _ hinv hb
    cases hb with
    | assertDstRst _ _ _ _ h_dr =>
      cases h_dr
      exact ⟨hinv2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CDCForge
