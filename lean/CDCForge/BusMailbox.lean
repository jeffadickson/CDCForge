/-
  CDCForge.BusMailbox — Backpressured Ready/Valid CDC Bus Mailbox (`cdcforge_bus_mailbox.sv`)
  Proved for ALL `dw : Nat` and `stages >= 2` under arbitrary dual-clock interleavings,
  metastable toggle sampling (Fix C1), msg_reg quiescence throughout flight + stall,
  `dst_valid -> dst_data = msg_reg`, AXI-Stream valid/ready stability under backpressure,
  1-slot channel refinement, asymmetric reset release safety (Fix S4), and liveness.

  Zero Mathlib, zero `sorry`.
-/
import CDCForge.PulseSync

namespace CDCForge

structure BusMailboxState (dw stages : Nat) where
  srcRstN : Bool
  dstRstN : Bool
  msgReg : BitVec dw
  srcReqTog : Bool
  reqWire : BoolWire
  reqSync : Fin stages → Bool
  dstValid : Bool
  dstData : BitVec dw
  dstAckTog : Bool
  ackWire : BoolWire
  ackSync : Fin stages → Bool
  -- Unwrapped ghost counts & stream logs
  srcCnt : Nat
  reqCnt : Fin stages → Nat
  dstCnt : Nat
  ackCnt : Fin stages → Nat
  srcLog : List (BitVec dw)
  dstLog : List (BitVec dw)

def BusMailboxState.srcReady {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages) : Bool :=
  s.srcRstN && !(s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩)

def BusMailboxState.dstReqSync {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages) : Bool :=
  s.reqSync ⟨stages - 1, by omega⟩

def BusMailboxState.dstPending {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages) : Bool :=
  s.dstReqSync hst != s.dstAckTog

def BusMailboxState.init (dw stages : Nat) (initMsg : BitVec dw := 0#dw)
    (srcRst dstRst : Bool := true) : BusMailboxState dw stages :=
  { srcRstN := srcRst
  , dstRstN := dstRst
  , msgReg := initMsg
  , srcReqTog := false
  , reqWire := BoolWire.init false
  , reqSync := fun _ => false
  , dstValid := false
  , dstData := 0#dw
  , dstAckTog := false
  , ackWire := BoolWire.init false
  , ackSync := fun _ => false
  , srcCnt := 0
  , reqCnt := fun _ => 0
  , dstCnt := 0
  , ackCnt := fun _ => 0
  , srcLog := []
  , dstLog := [] }

def mailboxSrcUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages)
    (srcValid : Bool) (srcData : BitVec dw) (qAck0 : Bool) : BusMailboxState dw stages :=
  let accept := srcValid && s.srcReady hst
  let nextTog := if accept then !s.srcReqTog else s.srcReqTog
  let nextMsg := if accept then srcData else s.msgReg
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let nextSrcLog := if accept then s.srcLog ++ [srcData] else s.srcLog
  let nextAck0 := resolveStage0Cnt s.ackWire s.dstCnt qAck0
  { s with
    msgReg := nextMsg
    srcReqTog := nextTog
    reqWire := s.reqWire.launch nextTog
    ackWire := s.ackWire.settle
    ackSync := shiftStage qAck0 s.ackSync
    srcCnt := nextSrcCnt
    ackCnt := shiftStage nextAck0 s.ackCnt
    srcLog := nextSrcLog }

/-- Exact RTL destination FSM (`cdcforge_bus_mailbox.sv` lines 94–102):
    - `!dstValid && dstPending`: latch `msgReg` into `dstData`, raise `dstValid`
    - `dstValid && dstReady`: drop `dstValid`, update `dstAckTog <= dstReqSync`, retire `dstData`
    - otherwise: hold `dstValid`, `dstData`, `dstAckTog` strictly stable. -/
def mailboxDstUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages)
    (dstReady qReq0 : Bool) : BusMailboxState dw stages :=
  let reqS := s.dstReqSync hst
  let pend := s.dstPending hst
  let capture := !s.dstValid && pend
  let retire := s.dstValid && dstReady
  let nextValid := if !s.dstValid then pend else !dstReady
  let nextData := if capture then s.msgReg else s.dstData
  let nextAckTog := if retire then reqS else s.dstAckTog
  let nextDstCnt := if retire then s.reqCnt ⟨stages - 1, by omega⟩ else s.dstCnt
  let nextDstLog := if retire then s.dstLog ++ [s.dstData] else s.dstLog
  let nextReq0 := resolveStage0Cnt s.reqWire s.srcCnt qReq0
  { s with
    reqWire := s.reqWire.settle
    reqSync := shiftStage qReq0 s.reqSync
    dstValid := nextValid
    dstData := nextData
    dstAckTog := nextAckTog
    ackWire := s.ackWire.launch nextAckTog
    reqCnt := shiftStage nextReq0 s.reqCnt
    dstCnt := nextDstCnt
    dstLog := nextDstLog }

def mailboxBothUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages)
    (srcValid : Bool) (srcData : BitVec dw) (dstReady qReq0 qAck0 : Bool) : BusMailboxState dw stages :=
  let accept := srcValid && s.srcReady hst
  let nextTog := if accept then !s.srcReqTog else s.srcReqTog
  let nextMsg := if accept then srcData else s.msgReg
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let nextSrcLog := if accept then s.srcLog ++ [srcData] else s.srcLog
  let reqS := s.dstReqSync hst
  let pend := s.dstPending hst
  let capture := !s.dstValid && pend
  let retire := s.dstValid && dstReady
  let nextValid := if !s.dstValid then pend else !dstReady
  let nextData := if capture then s.msgReg else s.dstData
  let nextAckTog := if retire then reqS else s.dstAckTog
  let nextDstCnt := if retire then s.reqCnt ⟨stages - 1, by omega⟩ else s.dstCnt
  let nextDstLog := if retire then s.dstLog ++ [s.dstData] else s.dstLog
  let nextAck0 := resolveStage0Cnt s.ackWire s.dstCnt qAck0
  let nextReq0 := resolveStage0Cnt s.reqWire s.srcCnt qReq0
  { s with
    msgReg := nextMsg
    srcReqTog := nextTog
    reqWire := (s.reqWire.settle).launch nextTog
    reqSync := shiftStage qReq0 s.reqSync
    dstValid := nextValid
    dstData := nextData
    dstAckTog := nextAckTog
    ackWire := (s.ackWire.settle).launch nextAckTog
    ackSync := shiftStage qAck0 s.ackSync
    srcCnt := nextSrcCnt
    reqCnt := shiftStage nextReq0 s.reqCnt
    dstCnt := nextDstCnt
    ackCnt := shiftStage nextAck0 s.ackCnt
    srcLog := nextSrcLog
    dstLog := nextDstLog }

inductive BusMailboxStep {dw stages : Nat} (hst : stages ≥ 2) :
    BusMailboxState dw stages → (ClockEvent × Bool × BitVec dw × Bool) → BusMailboxState dw stages → Prop where
  | srcTick (s : BusMailboxState dw stages) (srcValid : Bool) (srcData : BitVec dw) (qAck0 : Bool)
      (h_rst : s.srcRstN = true) (h_ack : s.ackWire.sample qAck0) :
      BusMailboxStep hst s (.srcTick, srcValid, srcData, false) (mailboxSrcUpdate hst s srcValid srcData qAck0)
  | dstTick (s : BusMailboxState dw stages) (dstReady qReq0 : Bool)
      (h_rst : s.dstRstN = true) (h_req : s.reqWire.sample qReq0) :
      BusMailboxStep hst s (.dstTick, false, 0#dw, dstReady) (mailboxDstUpdate hst s dstReady qReq0)
  | bothTick (s : BusMailboxState dw stages) (srcValid : Bool) (srcData : BitVec dw)
      (dstReady qReq0 qAck0 : Bool)
      (h_srst : s.srcRstN = true) (h_drst : s.dstRstN = true)
      (h_req : s.reqWire.sample qReq0) (h_ack : s.ackWire.sample qAck0) :
      BusMailboxStep hst s (.bothTick, srcValid, srcData, dstReady)
        (mailboxBothUpdate hst s srcValid srcData dstReady qReq0 qAck0)
  | releaseSrcRst (s : BusMailboxState dw stages) (h : s.srcRstN = false) :
      BusMailboxStep hst s (.asyncResetSrc, false, 0#dw, false) { s with srcRstN := true }
  | releaseDstRst (s : BusMailboxState dw stages) (h : s.dstRstN = false) :
      BusMailboxStep hst s (.asyncResetDst, false, 0#dw, false) { s with dstRstN := true }

structure BusMailboxInv {dw stages : Nat} (hst : stages ≥ 2) (s : BusMailboxState dw stages) : Prop where
  stog : s.srcReqTog = parityBit s.srcCnt
  rs : ∀ i : Fin stages, s.reqSync i = parityBit (s.reqCnt i)
  dtog : s.dstAckTog = parityBit s.dstCnt
  as_eq : ∀ i : Fin stages, s.ackSync i = parityBit (s.ackCnt i)
  rwv : s.reqWire.val = s.srcReqTog
  rwp : ∀ old, s.reqWire.pendingOld = some old →
    0 < s.srcCnt ∧ old = parityBit (s.srcCnt - 1) ∧ s.reqCnt ⟨0, by omega⟩ ≤ s.srcCnt - 1
  awv : s.ackWire.val = s.dstAckTog
  awp : ∀ old, s.ackWire.pendingOld = some old →
    0 < s.dstCnt ∧ old = parityBit (s.dstCnt - 1) ∧ s.ackCnt ⟨0, by omega⟩ ≤ s.dstCnt - 1
  amono : ∀ i j : Fin stages, i.val ≤ j.val → s.ackCnt j ≤ s.ackCnt i
  ad_le : s.ackCnt ⟨0, by omega⟩ ≤ s.dstCnt
  dr_le : s.dstCnt ≤ s.reqCnt ⟨stages - 1, by omega⟩
  rmono : ∀ i j : Fin stages, i.val ≤ j.val → s.reqCnt j ≤ s.reqCnt i
  rs_le : s.reqCnt ⟨0, by omega⟩ ≤ s.srcCnt
  sa_le : s.srcCnt ≤ s.ackCnt ⟨stages - 1, by omega⟩ + 1
  -- Key BusMailbox invariant: while `dstValid = true`, the request is NOT yet acknowledged (`dstCnt + 1 = reqCnt_last = srcCnt`) AND `dstData = msgReg`!
  valid_holds : s.dstValid = true →
    s.reqCnt ⟨stages - 1, by omega⟩ = s.dstCnt + 1 ∧ s.dstData = s.msgReg
  -- Stream refinement (1-entry FIFO channel)
  stream_eq : s.srcLog = s.dstLog ++ (if s.dstCnt < s.srcCnt then [s.msgReg] else [])
  dst_len : s.dstLog.length = s.dstCnt
  srst : s.srcRstN = false → s.srcCnt = 0 ∧ s.ackCnt ⟨stages - 1, by omega⟩ = 0
  drst : s.dstRstN = false → s.reqCnt ⟨stages - 1, by omega⟩ = 0 ∧ s.dstCnt = 0 ∧ s.dstValid = false

theorem bus_mailbox_inv_init (dw stages : Nat) (hst : stages ≥ 2)
    (initMsg : BitVec dw) (srcRst dstRst : Bool) :
    BusMailboxInv hst (BusMailboxState.init dw stages initMsg srcRst dstRst) :=
  { stog := rfl
  , rs := fun _ => rfl
  , dtog := rfl
  , as_eq := fun _ => rfl
  , rwv := rfl
  , rwp := fun _ h => by simp [BusMailboxState.init, BoolWire.init] at h
  , awv := rfl
  , awp := fun _ h => by simp [BusMailboxState.init, BoolWire.init] at h
  , amono := fun _ _ _ => Nat.le_refl _
  , ad_le := Nat.le_refl _
  , dr_le := Nat.le_refl _
  , rmono := fun _ _ _ => Nat.le_refl _
  , rs_le := Nat.le_refl _
  , sa_le := by simp [BusMailboxState.init]
  , valid_holds := fun h => by simp [BusMailboxState.init] at h
  , stream_eq := by simp [BusMailboxState.init]
  , dst_len := rfl
  , srst := fun _ => ⟨rfl, rfl⟩
  , drst := fun _ => ⟨rfl, rfl, rfl⟩ }

private theorem shift_parity_mb {stages : Nat} (q0 : Bool) (sync : Fin stages → Bool)
    (n0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = parityBit n0) (hs : ∀ i : Fin stages, sync i = parityBit (cnt i)) :
    ∀ i : Fin stages, shiftStage q0 sync i = parityBit (shiftStage n0 cnt i) := by
  intro i
  by_cases hi0 : i.val = 0
  · simp [hi0, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

private theorem mb_ready_iff {dw stages : Nat} (hst : stages ≥ 2)
    (s : BusMailboxState dw stages) (hinv : BusMailboxInv hst s) (hrst : s.srcRstN = true) :
    s.srcReady hst = false ↔ s.srcCnt = s.ackCnt ⟨stages - 1, by omega⟩ + 1 := by
  unfold BusMailboxState.srcReady
  rw [hrst, hinv.stog, hinv.as_eq ⟨stages - 1, by omega⟩]
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hle : s.ackCnt ⟨stages - 1, by omega⟩ ≤ s.srcCnt :=
    Nat.le_trans h1 (Nat.le_trans hinv.ad_le (Nat.le_trans hinv.dr_le (Nat.le_trans h2 hinv.rs_le)))
  have hp := parityBit_eq_of_le_succ hle hinv.sa_le
  have hsa := hinv.sa_le
  cases hb1 : parityBit s.srcCnt <;> cases hb2 : parityBit (s.ackCnt ⟨stages - 1, by omega⟩) <;>
    simp_all <;> omega

private theorem mb_pending_iff {dw stages : Nat} (hst : stages ≥ 2)
    (s : BusMailboxState dw stages) (hinv : BusMailboxInv hst s) :
    s.dstPending hst = true ↔ s.reqCnt ⟨stages - 1, by omega⟩ = s.dstCnt + 1 := by
  unfold BusMailboxState.dstPending BusMailboxState.dstReqSync
  rw [hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog]
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hup : s.reqCnt ⟨stages - 1, by omega⟩ ≤ s.dstCnt + 1 := by
    have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
  have hp := parityBit_eq_of_le_succ hinv.dr_le hup
  have hdr := hinv.dr_le
  cases hb1 : parityBit (s.reqCnt ⟨stages - 1, by omega⟩) <;> cases hb2 : parityBit s.dstCnt <;>
    simp_all <;> omega

theorem bus_mailbox_inv_preserved {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BusMailboxState dw stages) (ev : ClockEvent × Bool × BitVec dw × Bool)
    (hinv : BusMailboxInv hst s₁) (hstep : BusMailboxStep hst s₁ ev s₂) :
    BusMailboxInv hst s₂ := by
  have h_ack_mono_all : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackCnt ⟨0, by omega⟩ :=
    hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h_req_mono_all : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqCnt ⟨0, by omega⟩ :=
    hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  cases hstep with
  | releaseSrcRst h => exact { hinv with srst := fun h0 => by cases h0 }
  | releaseDstRst h => exact { hinv with drst := fun h0 => by cases h0 }
  | srcTick srcValid srcData qAck0 h_rst h_ack =>
    have hack_res := resolveStage0Cnt_eq s₁.ackWire s₁.dstCnt (s₁.ackCnt ⟨0, by omega⟩) qAck0
      (hinv.awv.trans hinv.dtog) hinv.awp (fun _ => hinv.ad_le) h_ack
    have hack_mono' := shiftStage_mono hst _ s₁.ackCnt hinv.amono hack_res.2.1
    have h_as' := shift_parity_mb qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
    have h_ack_last' : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤
        shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstCnt qAck0) s₁.ackCnt ⟨stages - 1, by omega⟩ := by
      rw [shiftStage_pos _ _ _ (by dsimp; omega)]
      exact hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    by_cases hacc : (srcValid && s₁.srcReady hst) = true
    · have hrdy : s₁.srcReady hst = true := by cases hr : s₁.srcReady hst <;> simp [hr] at hacc ⊢
      have hsrc_eq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ := by
        by_cases heq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩
        · exact heq
        · have hle : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans h_ack_mono_all (Nat.le_trans hinv.ad_le (Nat.le_trans hinv.dr_le (Nat.le_trans h_req_mono_all hinv.rs_le)))
          have hsa := hinv.sa_le
          have h1 : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ + 1 := by omega
          rw [(mb_ready_iff hst s₁ hinv h_rst).mpr h1] at hrdy; cases hrdy
      have h_all_eq : s₁.dstCnt = s₁.srcCnt ∧ s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt ∧
          s₁.reqCnt ⟨0, by omega⟩ = s₁.srcCnt := by
        have := hinv.ad_le; have := hinv.dr_le; have := hinv.rs_le; omega
      have hv_f : s₁.dstValid = false := by
        cases hv : s₁.dstValid
        · rfl
        · have := (hinv.valid_holds hv).1; omega
      have h_nlt : ¬ (s₁.dstCnt < s₁.srcCnt) := by omega
      have h_stream_eq : s₁.srcLog = s₁.dstLog := by
        have hs := hinv.stream_eq; simp [h_nlt] at hs; exact hs
      exact
        { stog := (by dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , rs := hinv.rs
        , dtog := hinv.dtog
        , as_eq := h_as'
        , rwv := (by dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte]
            intro old hold
            cases hpo : s₁.reqWire.pendingOld with
            | none =>
              unfold BoolWire.launch at hold
              rw [hpo, hinv.rwv] at hold
              cases hb : s₁.srcReqTog <;> simp [hb] at hold <;>
                (rw [hold, ← hb, hinv.stog]; exact ⟨by omega, by simp, by omega⟩)
            | some old0 => have := hinv.rwp old0 hpo; omega)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [mailboxSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , ad_le := (by dsimp [mailboxSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , dr_le := hinv.dr_le
        , rmono := hinv.rmono
        , rs_le := (by dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , sa_le := (by dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , valid_holds := (fun hv => by dsimp [mailboxSrcUpdate] at hv; rw [hv_f] at hv; cases hv)
        , stream_eq := (by dsimp [mailboxSrcUpdate]; simp only [hacc, ↓reduceIte, h_stream_eq]; simp [h_all_eq.1])
        , dst_len := hinv.dst_len
        , srst := (fun h0 => by dsimp [mailboxSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
    · have hacc_f : (srcValid && s₁.srcReady hst) = false := by
        cases ha : (srcValid && s₁.srcReady hst)
        · rfl
        · exact absurd ha hacc
      exact
        { stog := (by dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
        , rs := hinv.rs
        , dtog := hinv.dtog
        , as_eq := h_as'
        , rwv := (by dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [hinv.rwv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.rwp old hold)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [mailboxSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , ad_le := (by dsimp [mailboxSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , dr_le := hinv.dr_le
        , rmono := hinv.rmono
        , rs_le := (by dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.rs_le)
        , sa_le := (by dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; have := hinv.sa_le; omega)
        , valid_holds := (fun hv => by dsimp [mailboxSrcUpdate] at hv ⊢; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.valid_holds hv)
        , stream_eq := (by dsimp [mailboxSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
        , dst_len := hinv.dst_len
        , srst := (fun h0 => by dsimp [mailboxSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
  | dstTick dstReady qReq0 h_rst h_req =>
    have hreq_res := resolveStage0Cnt_eq s₁.reqWire s₁.srcCnt (s₁.reqCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => hinv.rs_le) h_req
    have hreq_mono' := shiftStage_mono hst _ s₁.reqCnt hinv.rmono hreq_res.2.1
    have h_rs' := shift_parity_mb qReq0 s₁.reqSync _ s₁.reqCnt hreq_res.1 hinv.rs
    have h_req_last' : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0)
        s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_req_last_le_prev : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      hinv.rmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    cases hv : s₁.dstValid with
    | false =>
      by_cases hpend : s₁.dstPending hst = true
      · have h_r_eq := (mb_pending_iff hst s₁ hinv).mp hpend
        have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by
          have := hinv.rs_le; have := hinv.sa_le; have := hinv.ad_le; omega
        have h_prev_eq : s₁.reqCnt ⟨stages - 2, by omega⟩ = s₁.reqCnt ⟨stages - 1, by omega⟩ := by
          have h1 : s₁.reqCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.rs_le
          omega
        exact
          { stog := hinv.stog
          , rs := h_rs'
          , dtog := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dtog)
          , as_eq := hinv.as_eq
          , rwv := hinv.rwv
          , rwp := (fun _ h => by dsimp [mailboxDstUpdate] at h; simp at h)
          , awv := (by dsimp [mailboxDstUpdate]; simp [hv, BoolWire.launch_val])
          , awp := (by
              dsimp [mailboxDstUpdate]; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold; rw [hinv.awv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              exact hinv.awp old hold)
          , amono := hinv.amono
          , ad_le := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.ad_le)
          , dr_le := (by dsimp [mailboxDstUpdate]; simp [hv, h_req_last']; omega)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mailboxDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := hinv.sa_le
          , valid_holds := (fun _ => by dsimp [mailboxDstUpdate]; simp [hv, hpend, h_req_last', h_prev_eq, h_r_eq])
          , stream_eq := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.stream_eq)
          , dst_len := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dst_len)
          , srst := hinv.srst
          , drst := (fun h0 => by dsimp [mailboxDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
      · have hpend_f : s₁.dstPending hst = false := by
          cases hp : s₁.dstPending hst
          · rfl
          · exact absurd hp hpend
        have h_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
          by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
          · exact he
          · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
              have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
            have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
            rw [(mb_pending_iff hst s₁ hinv).mpr h1] at hpend_f; cases hpend_f
        exact
          { stog := hinv.stog
          , rs := h_rs'
          , dtog := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dtog)
          , as_eq := hinv.as_eq
          , rwv := hinv.rwv
          , rwp := (fun _ h => by dsimp [mailboxDstUpdate] at h; simp at h)
          , awv := (by dsimp [mailboxDstUpdate]; simp [hv, BoolWire.launch_val])
          , awp := (by
              dsimp [mailboxDstUpdate]; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold; rw [hinv.awv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              exact hinv.awp old hold)
          , amono := hinv.amono
          , ad_le := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.ad_le)
          , dr_le := (by dsimp [mailboxDstUpdate]; simp [hv, h_req_last']; omega)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mailboxDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := hinv.sa_le
          , valid_holds := (fun h => by dsimp [mailboxDstUpdate] at h; simp [hv, hpend_f] at h)
          , stream_eq := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.stream_eq)
          , dst_len := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dst_len)
          , srst := hinv.srst
          , drst := (fun h0 => by dsimp [mailboxDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
    | true =>
      rcases hinv.valid_holds hv with ⟨h_r_eq, h_d_eq⟩
      have h_lt_src : s₁.dstCnt < s₁.srcCnt := by have := hinv.rs_le; omega
      have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by
        have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
      have h_prev_eq : s₁.reqCnt ⟨stages - 2, by omega⟩ = s₁.reqCnt ⟨stages - 1, by omega⟩ := by
        have h1 : s₁.reqCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.rs_le
        omega
      cases hdy : dstReady with
      | false =>
        exact
          { stog := hinv.stog
          , rs := h_rs'
          , dtog := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dtog)
          , as_eq := hinv.as_eq
          , rwv := hinv.rwv
          , rwp := (fun _ h => by dsimp [mailboxDstUpdate] at h; simp at h)
          , awv := (by dsimp [mailboxDstUpdate]; simp [hv, BoolWire.launch_val])
          , awp := (by
              dsimp [mailboxDstUpdate]; simp only [hv, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold; rw [hinv.awv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              exact hinv.awp old hold)
          , amono := hinv.amono
          , ad_le := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.ad_le)
          , dr_le := (by dsimp [mailboxDstUpdate]; simp [hv, h_req_last']; omega)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mailboxDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := hinv.sa_le
          , valid_holds := (fun _ => by dsimp [mailboxDstUpdate]; simp [hv, h_req_last', h_prev_eq, h_r_eq, h_d_eq])
          , stream_eq := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.stream_eq)
          , dst_len := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.dst_len)
          , srst := hinv.srst
          , drst := (fun h0 => by dsimp [mailboxDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
      | true =>
        exact
          { stog := hinv.stog
          , rs := h_rs'
          , dtog := (by dsimp [mailboxDstUpdate]; simp [hv]; exact hinv.rs ⟨stages - 1, by omega⟩)
          , as_eq := hinv.as_eq
          , rwv := hinv.rwv
          , rwp := (fun _ h => by dsimp [mailboxDstUpdate] at h; simp at h)
          , awv := (by dsimp [mailboxDstUpdate]; simp [hv, BoolWire.launch_val])
          , awp := (by
              dsimp [mailboxDstUpdate]; simp only [hv, Bool.true_and, ↓reduceIte]
              intro old hold
              cases hpo : s₁.ackWire.pendingOld with
              | none =>
                unfold BoolWire.launch at hold
                rw [hpo, hinv.awv, BusMailboxState.dstReqSync, hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog, h_r_eq] at hold
                cases hb : parityBit s₁.dstCnt <;> simp [parityBit_succ, hb] at hold <;>
                  (rw [hold, ← hb]; refine ⟨by omega, by simp [h_r_eq], by have := hinv.ad_le; omega⟩)
              | some old0 =>
                have hawp := hinv.awp old0 hpo
                have := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
                have := hinv.sa_le
                omega)
          , amono := hinv.amono
          , ad_le := (by dsimp [mailboxDstUpdate]; simp [hv]; have := hinv.ad_le; omega)
          , dr_le := (by dsimp [mailboxDstUpdate]; simp [hv, h_req_last']; exact h_req_last_le_prev)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mailboxDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := hinv.sa_le
          , valid_holds := (fun h => by dsimp [mailboxDstUpdate] at h; simp [hv] at h)
          , stream_eq := (by
              dsimp [mailboxDstUpdate]; simp [hv, h_src_eq, h_r_eq, h_d_eq]
              have hs := hinv.stream_eq; simp [h_lt_src] at hs; simpa using hs)
          , dst_len := (by dsimp [mailboxDstUpdate]; simp [hv, List.length_append, hinv.dst_len, h_r_eq])
          , srst := hinv.srst
          , drst := (fun h0 => by dsimp [mailboxDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
  | bothTick srcValid srcData dstReady qReq0 qAck0 h_srst h_drst h_req h_ack =>
    -- Clean decomposition: `src` can only accept when `srcCnt = ack_last` (so `dstValid = false` and `dstPending = false`)!
    have hreq_res := resolveStage0Cnt_eq s₁.reqWire s₁.srcCnt (s₁.reqCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => hinv.rs_le) h_req
    have hack_res := resolveStage0Cnt_eq s₁.ackWire s₁.dstCnt (s₁.ackCnt ⟨0, by omega⟩) qAck0
      (hinv.awv.trans hinv.dtog) hinv.awp (fun _ => hinv.ad_le) h_ack
    have hreq_mono' := shiftStage_mono hst _ s₁.reqCnt hinv.rmono hreq_res.2.1
    have hack_mono' := shiftStage_mono hst _ s₁.ackCnt hinv.amono hack_res.2.1
    have h_rs' := shift_parity_mb qReq0 s₁.reqSync _ s₁.reqCnt hreq_res.1 hinv.rs
    have h_as' := shift_parity_mb qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
    have h_req_last' : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0)
        s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_ack_last' : shiftStage (resolveStage0Cnt s₁.ackWire s₁.dstCnt qAck0)
        s₁.ackCnt ⟨stages - 1, by omega⟩ = s₁.ackCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_req_last_le_prev : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      hinv.rmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    have h_ack_last_ge : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.ackCnt ⟨stages - 2, by omega⟩ :=
      hinv.amono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    by_cases hacc : (srcValid && s₁.srcReady hst) = true
    · have hrdy : s₁.srcReady hst = true := by cases hr : s₁.srcReady hst <;> simp [hr] at hacc ⊢
      have hsrc_eq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ := by
        by_cases heq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩
        · exact heq
        · have hle : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans h_ack_mono_all (Nat.le_trans hinv.ad_le (Nat.le_trans hinv.dr_le (Nat.le_trans h_req_mono_all hinv.rs_le)))
          have hsa := hinv.sa_le
          have h1 : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ + 1 := by omega
          rw [(mb_ready_iff hst s₁ hinv h_srst).mpr h1] at hrdy; cases hrdy
      have h_all_eq : s₁.dstCnt = s₁.srcCnt ∧ s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
        have := hinv.ad_le; have := hinv.dr_le; have := hinv.rs_le; omega
      have hv_f : s₁.dstValid = false := by
        cases hv : s₁.dstValid
        · rfl
        · have := (hinv.valid_holds hv).1; omega
      have hpend_f : s₁.dstPending hst = false := by
        cases hp : s₁.dstPending hst
        · rfl
        · have := (mb_pending_iff hst s₁ hinv).mp hp; omega
      have h_nlt : ¬ (s₁.dstCnt < s₁.srcCnt) := by omega
      have h_stream_eq : s₁.srcLog = s₁.dstLog := by
        have hs := hinv.stream_eq; simp [h_nlt] at hs; exact hs
      exact
        { stog := (by dsimp [mailboxBothUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , rs := h_rs'
        , dtog := (by dsimp [mailboxBothUpdate]; simp [hv_f]; exact hinv.dtog)
        , as_eq := h_as'
        , rwv := (by dsimp [mailboxBothUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mailboxBothUpdate]; simp only [hacc, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
            cases hb : s₁.srcReqTog <;> simp [hb] at hold <;>
              (rw [hold, ← hb, hinv.stog]; refine ⟨by omega, by simp, ?_⟩;
               rw [shiftStage_zero _ _ _ (by dsimp)]; have := hreq_res.2.2; omega))
        , awv := (by dsimp [mailboxBothUpdate]; simp [hv_f, BoolWire.launch_val])
        , awp := (by
            dsimp [mailboxBothUpdate]; simp only [hv_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            cases hold)
        , amono := hack_mono'
        , ad_le := (by dsimp [mailboxBothUpdate]; simp only [hv_f, shiftStage_zero]; exact hack_res.2.2)
        , dr_le := (by dsimp [mailboxBothUpdate]; simp [hv_f, h_req_last']; omega)
        , rmono := hreq_mono'
        , rs_le := (by dsimp [mailboxBothUpdate]; simp only [hacc, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; have := hreq_res.2.2; omega)
        , sa_le := (by dsimp [mailboxBothUpdate]; simp only [hacc, ↓reduceIte]; simp; rw [h_ack_last']; omega)
        , valid_holds := (fun h => by dsimp [mailboxBothUpdate] at h; simp [hv_f, hpend_f] at h)
        , stream_eq := (by dsimp [mailboxBothUpdate]; simp [hacc, hv_f, h_stream_eq, h_all_eq.1])
        , dst_len := (by dsimp [mailboxBothUpdate]; simp [hv_f]; exact hinv.dst_len)
        , srst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_srst] at h0; cases h0)
        , drst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
    · have hacc_f : (srcValid && s₁.srcReady hst) = false := by
        cases ha : (srcValid && s₁.srcReady hst)
        · rfl
        · exact absurd ha hacc
      -- Source is idle on this tick (`msgReg` & `srcCnt` unchanged); only `dst` FSM updates.
      cases hv : s₁.dstValid with
      | false =>
        by_cases hpend : s₁.dstPending hst = true
        · have h_r_eq := (mb_pending_iff hst s₁ hinv).mp hpend
          have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by
            have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
          have h_prev_eq : s₁.reqCnt ⟨stages - 2, by omega⟩ = s₁.reqCnt ⟨stages - 1, by omega⟩ := by
            have h1 : s₁.reqCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
              Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.rs_le
            omega
          exact
            { stog := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
            , rs := h_rs'
            , dtog := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dtog)
            , as_eq := h_as'
            , rwv := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
            , rwp := (by
                dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , awv := (by dsimp [mailboxBothUpdate]; simp [hv, BoolWire.launch_val])
            , awp := (by
                dsimp [mailboxBothUpdate]; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , amono := hack_mono'
            , ad_le := (by dsimp [mailboxBothUpdate]; simp only [hv, shiftStage_zero]; exact hack_res.2.2)
            , dr_le := (by dsimp [mailboxBothUpdate]; simp [hv, h_req_last']; omega)
            , rmono := hreq_mono'
            , rs_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
            , sa_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
            , valid_holds := (fun _ => by dsimp [mailboxBothUpdate]; simp [hacc_f, hv, hpend, h_req_last', h_prev_eq, h_r_eq])
            , stream_eq := (by dsimp [mailboxBothUpdate]; simp [hacc_f, hv]; exact hinv.stream_eq)
            , dst_len := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dst_len)
            , srst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_srst] at h0; cases h0)
            , drst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
        · have hpend_f : s₁.dstPending hst = false := by
            cases hp : s₁.dstPending hst
            · rfl
            · exact absurd hp hpend
          have h_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
            by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
            · exact he
            · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
                have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
              have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
              rw [(mb_pending_iff hst s₁ hinv).mpr h1] at hpend_f; cases hpend_f
          exact
            { stog := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
            , rs := h_rs'
            , dtog := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dtog)
            , as_eq := h_as'
            , rwv := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
            , rwp := (by
                dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , awv := (by dsimp [mailboxBothUpdate]; simp [hv, BoolWire.launch_val])
            , awp := (by
                dsimp [mailboxBothUpdate]; simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , amono := hack_mono'
            , ad_le := (by dsimp [mailboxBothUpdate]; simp only [hv, shiftStage_zero]; exact hack_res.2.2)
            , dr_le := (by dsimp [mailboxBothUpdate]; simp [hv, h_req_last']; omega)
            , rmono := hreq_mono'
            , rs_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
            , sa_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
            , valid_holds := (fun h => by dsimp [mailboxBothUpdate] at h; simp [hv, hpend_f] at h)
            , stream_eq := (by dsimp [mailboxBothUpdate]; simp [hacc_f, hv]; exact hinv.stream_eq)
            , dst_len := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dst_len)
            , srst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_srst] at h0; cases h0)
            , drst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
      | true =>
        rcases hinv.valid_holds hv with ⟨h_r_eq, h_d_eq⟩
        have h_lt_src : s₁.dstCnt < s₁.srcCnt := by have := hinv.rs_le; omega
        have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by
          have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
        have h_prev_eq : s₁.reqCnt ⟨stages - 2, by omega⟩ = s₁.reqCnt ⟨stages - 1, by omega⟩ := by
          have h1 : s₁.reqCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.rs_le
          omega
        cases hdy : dstReady with
        | false =>
          exact
            { stog := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
            , rs := h_rs'
            , dtog := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dtog)
            , as_eq := h_as'
            , rwv := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
            , rwp := (by
                dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , awv := (by dsimp [mailboxBothUpdate]; simp [hv, BoolWire.launch_val])
            , awp := (by
                dsimp [mailboxBothUpdate]; simp only [hv, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , amono := hack_mono'
            , ad_le := (by dsimp [mailboxBothUpdate]; simp only [hv, Bool.true_and, Bool.false_eq_true, ↓reduceIte, shiftStage_zero]; exact hack_res.2.2)
            , dr_le := (by dsimp [mailboxBothUpdate]; simp [hv, h_req_last']; omega)
            , rmono := hreq_mono'
            , rs_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
            , sa_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]; rw [h_ack_last']; have := hinv.sa_le; omega)
            , valid_holds := (fun _ => by dsimp [mailboxBothUpdate]; simp [hacc_f, hv, h_req_last', h_prev_eq, h_r_eq, h_d_eq])
            , stream_eq := (by dsimp [mailboxBothUpdate]; simp [hacc_f, hv]; exact hinv.stream_eq)
            , dst_len := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.dst_len)
            , srst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_srst] at h0; cases h0)
            , drst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
        | true =>
          exact
            { stog := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
            , rs := h_rs'
            , dtog := (by dsimp [mailboxBothUpdate]; simp [hv]; exact hinv.rs ⟨stages - 1, by omega⟩)
            , as_eq := h_as'
            , rwv := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
            , rwp := (by
                dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
                simp only [beq_self_eq_true, ↓reduceIte] at hold
                cases hold)
            , awv := (by dsimp [mailboxBothUpdate]; simp [hv, BoolWire.launch_val])
            , awp := (by
                dsimp [mailboxBothUpdate]; simp only [hv, Bool.true_and, ↓reduceIte]
                intro old hold
                unfold BoolWire.launch at hold
                rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv, BusMailboxState.dstReqSync,
                  hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog, h_r_eq] at hold
                cases hb : parityBit s₁.dstCnt <;> simp [parityBit_succ, hb] at hold <;>
                  (rw [hold, ← hb]; refine ⟨by omega, by simp [h_r_eq], by rw [shiftStage_zero _ _ _ (by dsimp)]; have := hack_res.2.2; omega⟩))
            , amono := hack_mono'
            , ad_le := (by dsimp [mailboxBothUpdate]; simp only [hv, Bool.true_and, ↓reduceIte, shiftStage_zero]; have := hack_res.2.2; omega)
            , dr_le := (by dsimp [mailboxBothUpdate]; simp [hv, h_req_last']; exact h_req_last_le_prev)
            , rmono := hreq_mono'
            , rs_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
            , sa_le := (by dsimp [mailboxBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
            , valid_holds := (fun h => by dsimp [mailboxBothUpdate] at h; simp [hv] at h)
            , stream_eq := (by
                dsimp [mailboxBothUpdate]; simp [hacc_f, hv, h_src_eq, h_r_eq, h_d_eq]
                have hs := hinv.stream_eq; simp [h_lt_src] at hs; simpa using hs)
            , dst_len := (by dsimp [mailboxBothUpdate]; simp [hv, List.length_append, hinv.dst_len, h_r_eq])
            , srst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_srst] at h0; cases h0)
            , drst := (fun h0 => by dsimp [mailboxBothUpdate] at h0; rw [h_drst] at h0; cases h0) }

/-! ### Contract Safety, AXI-Stream Stability, Refinement & Liveness -/

theorem msg_reg_quiescent_while_inflight {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BusMailboxState dw stages) (srcValid : Bool) (srcData : BitVec dw)
    (hinv : BusMailboxInv hst s₁)
    (h_busy : s₁.dstCnt < s₁.srcCnt ∨ s₁.dstValid = true)
    (hstep : BusMailboxStep hst s₁ (.srcTick, srcValid, srcData, false) s₂) :
    s₂.msgReg = s₁.msgReg := by
  cases hstep with
  | srcTick _ _ qAck0 h_rst _ =>
    have h_not_rdy : s₁.srcReady hst = false := by
      apply (mb_ready_iff hst s₁ hinv h_rst).mpr
      have h1 : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt :=
        Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.ad_le
      have hsa := hinv.sa_le
      rcases h_busy with h | h
      · omega
      · have := (hinv.valid_holds h).1
        have hreq_le : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
        omega
    simp [mailboxSrcUpdate, h_not_rdy]

theorem dst_valid_data_integrity {dw stages : Nat} (hst : stages ≥ 2)
    (s : BusMailboxState dw stages) (hinv : BusMailboxInv hst s)
    (hv : s.dstValid = true) :
    s.dstData = s.msgReg :=
  (hinv.valid_holds hv).2

theorem axi_stream_stability {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BusMailboxState dw stages)
    (hv : s₁.dstValid = true)
    (hstep : BusMailboxStep hst s₁ (.dstTick, false, 0#dw, false) s₂) :
    s₂.dstValid = true ∧ s₂.dstData = s₁.dstData := by
  cases hstep
  simp [mailboxDstUpdate, hv]

theorem mailbox_refinement {dw stages : Nat} (hst : stages ≥ 2)
    (s : BusMailboxState dw stages) (hinv : BusMailboxInv hst s) :
    let queue := if s.dstCnt < s.srcCnt then [s.msgReg] else []
    s.srcLog = s.dstLog ++ queue ∧ queue.length ≤ 1 := by
  refine ⟨hinv.stream_eq, ?_⟩
  split <;> simp

theorem mailbox_asymmetric_reset_release_safe {dw stages : Nat} (hst : stages ≥ 2)
    (initMsg : BitVec dw)
    (s₀ s₁ s₂ : BusMailboxState dw stages)
    (h0 : s₀ = BusMailboxState.init dw stages initMsg false false)
    (hr1 : BusMailboxStep hst s₀ (.asyncResetSrc, false, 0#dw, false) s₁)
    (hr2 : BusMailboxStep hst s₁ (.asyncResetDst, false, 0#dw, false) s₂) :
    BusMailboxInv hst s₂ ∧ s₂.srcRstN = true ∧ s₂.dstRstN = true := by
  subst h0
  have hi := bus_mailbox_inv_init dw stages hst initMsg false false
  have hi1 := bus_mailbox_inv_preserved hst _ _ _ hi hr1
  have hi2 := bus_mailbox_inv_preserved hst _ _ _ hi1 hr2
  cases hr1; cases hr2
  exact ⟨hi2, rfl, rfl⟩

def validBit (b : Bool) : Nat := if b then 0 else 1

def mailboxMeasure {dw stages : Nat} (s : BusMailboxState dw stages) : Nat :=
  let reqLag := sumLag stages s.srcCnt s.reqCnt + wirePendBit s.reqWire
  let dstLag := s.srcCnt - s.dstCnt
  let ackLag := sumLag stages s.srcCnt s.ackCnt + wirePendBit s.ackWire
  2 * reqLag + 3 * dstLag + validBit s.dstValid + ackLag

theorem mailbox_liveness_dst_ready {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : BusMailboxState dw stages) (hinv : BusMailboxInv hst s₁)
    (h_pending : s₁.dstCnt < s₁.srcCnt ∨ s₁.reqWire.pendingOld.isSome = true)
    (hstep : BusMailboxStep hst s₁ (.dstTick, false, 0#dw, true) s₂) :
    mailboxMeasure s₂ < mailboxMeasure s₁ := by
  cases hstep with
  | dstTick _ qReq0 h_rst h_req =>
    have hreq_res := resolveStage0Cnt_eq s₁.reqWire s₁.srcCnt (s₁.reqCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => hinv.rs_le) h_req
    have h_req_sum_le : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0) s₁.reqCnt) ≤
        sumLag stages s₁.srcCnt s₁.reqCnt := by
      unfold sumLag
      apply sum_map_le_of_pointwise
      intro i _
      have hle : s₁.reqCnt i ≤ shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0) s₁.reqCnt i := by
        by_cases hi0 : i.val = 0
        · rw [shiftStage_zero _ _ _ hi0]
          have : s₁.reqCnt i = s₁.reqCnt ⟨0, by omega⟩ := by congr 1; ext; omega
          omega
        · rw [shiftStage_pos _ _ _ (by omega)]
          exact hinv.rmono ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
      omega
    unfold mailboxMeasure
    dsimp only [mailboxDstUpdate]
    have h_settle_zero : wirePendBit s₁.reqWire.settle = 0 := by simp [wirePendBit]
    rw [h_settle_zero]
    by_cases hv : s₁.dstValid = true
    · rcases hinv.valid_holds hv with ⟨h_r_eq, _⟩
      have h_ack_bound : wirePendBit (s₁.ackWire.launch (s₁.dstReqSync hst)) ≤ wirePendBit s₁.ackWire + 1 := by
        unfold wirePendBit
        cases (s₁.ackWire.launch (s₁.dstReqSync hst)).pendingOld <;> cases s₁.ackWire.pendingOld <;> simp
      have h_req_le : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
        Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, validBit]
      have h_w_le : 0 ≤ wirePendBit s₁.reqWire := Nat.zero_le _
      omega
    · have hvf : s₁.dstValid = false := by
        cases bv : s₁.dstValid
        · rfl
        · exact absurd bv hv
      have h_aw_unchanged : (s₁.ackWire.launch s₁.dstAckTog).pendingOld = s₁.ackWire.pendingOld := by
        unfold BoolWire.launch; rw [hinv.awv]; simp
      have h_awp_eq : wirePendBit (s₁.ackWire.launch s₁.dstAckTog) = wirePendBit s₁.ackWire := by
        simp [wirePendBit, h_aw_unchanged]
      simp only [hvf, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        h_awp_eq, validBit]
      by_cases hpend : s₁.dstPending hst = true
      · simp only [hpend, ↓reduceIte]; omega
      · have hpend_f : s₁.dstPending hst = false := by
          cases hp : s₁.dstPending hst
          · rfl
          · exact absurd hp hpend
        have h_req_eq_dst : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
          by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
          · exact he
          · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
              have := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
              have := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
              have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
            have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
            rw [(mb_pending_iff hst s₁ hinv).mpr h1] at hpend_f; cases hpend_f
        simp only [hpend_f, Bool.false_eq_true, ↓reduceIte]
        cases hpo : s₁.reqWire.pendingOld with
        | some old0 =>
          have h_w1 : wirePendBit s₁.reqWire = 1 := by simp [wirePendBit, hpo]
          rw [h_w1]; omega
        | none =>
          have h_w0 : wirePendBit s₁.reqWire = 0 := by simp [wirePendBit, hpo]
          rw [h_w0]
          have h_lt_src : s₁.dstCnt < s₁.srcCnt := by
            rcases h_pending with h | h
            · exact h
            · rw [hpo] at h; cases h
          have h_res_eq : resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0 = s₁.srcCnt := by
            unfold resolveStage0Cnt
            unfold BoolWire.sample BoolSample at h_req
            rw [hpo, Option.getD_none] at h_req
            have hq := boolSample_settled _ _ h_req
            simp [hq]
          have h_sh := shift_increases_from_gap hst s₁.srcCnt s₁.reqCnt hinv.rmono hinv.rs_le (by omega)
          rcases h_sh with ⟨hle_r, k, hk_lt⟩
          rw [← h_res_eq] at hk_lt hle_r
          have h_req_sum_lt : sumLag stages s₁.srcCnt (shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0) s₁.reqCnt) <
              sumLag stages s₁.srcCnt s₁.reqCnt := by
            unfold sumLag
            refine sum_map_lt_of_pointwise (List.finRange stages) _ _ ?_ k (List.mem_finRange k) ?_
            · intro i _
              have := hle_r i
              have hle_src : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0) s₁.reqCnt i ≤ s₁.srcCnt := by
                by_cases hi0 : i.val = 0
                · rw [shiftStage_zero _ _ _ hi0]; exact hreq_res.2.2
                · rw [shiftStage_pos _ _ _ (by omega)]
                  exact Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
              omega
            · have hle_src : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0) s₁.reqCnt k ≤ s₁.srcCnt := by
                by_cases hk0 : k.val = 0
                · rw [shiftStage_zero _ _ _ hk0]; exact hreq_res.2.2
                · rw [shiftStage_pos _ _ _ (by omega)]
                  exact Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨k.val - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
              have := hk_lt
              omega
          omega

end CDCForge
