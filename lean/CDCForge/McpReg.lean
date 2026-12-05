/-
  CDCForge.McpReg — Multi-Cycle Path (MCP) Register Synchronizer (`cdcforge_mcp_reg.sv`)
  Proved for ALL `dw : Nat` and `stages >= 2` under arbitrary dual-clock interleavings,
  metastable toggle sampling (Fix C1), data-bus quiescence at capture, exact 1-slot
  channel refinement (`srcLog = dstLog ++ inFlight.toList`, respecting Fix S2),
  unilateral reset hazard counterexample (Fix S4), and bounded liveness.

  Zero Mathlib, zero `sorry`.
-/
import CDCForge.PulseSync

namespace CDCForge

structure McpRegState (dw stages : Nat) where
  srcRstN : Bool
  dstRstN : Bool
  holdReg : BitVec dw
  srcReqTog : Bool
  reqWire : BoolWire
  reqSync : Fin stages → Bool
  dstAckTog : Bool
  dstValid : Bool
  dstData : BitVec dw
  ackWire : BoolWire
  ackSync : Fin stages → Bool
  -- Unwrapped ghost counts & stream logs
  srcCnt : Nat
  reqCnt : Fin stages → Nat
  dstCnt : Nat
  ackCnt : Fin stages → Nat
  srcLog : List (BitVec dw)
  dstLog : List (BitVec dw)

def McpRegState.srcReady {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages) : Bool :=
  s.srcRstN && !(s.srcReqTog != s.ackSync ⟨stages - 1, by omega⟩)

def McpRegState.dstReqSync {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages) : Bool :=
  s.reqSync ⟨stages - 1, by omega⟩

def McpRegState.dstLoad {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages) : Bool :=
  s.dstReqSync hst != s.dstAckTog

def McpRegState.init (dw stages : Nat) (initHold : BitVec dw := 0#dw)
    (srcRst dstRst : Bool := true) : McpRegState dw stages :=
  { srcRstN := srcRst
  , dstRstN := dstRst
  , holdReg := initHold
  , srcReqTog := false
  , reqWire := BoolWire.init false
  , reqSync := fun _ => false
  , dstAckTog := false
  , dstValid := false
  , dstData := 0#dw
  , ackWire := BoolWire.init false
  , ackSync := fun _ => false
  , srcCnt := 0
  , reqCnt := fun _ => 0
  , dstCnt := 0
  , ackCnt := fun _ => 0
  , srcLog := []
  , dstLog := [] }

def mcpSrcUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages)
    (srcValid : Bool) (srcData : BitVec dw) (qAck0 : Bool) : McpRegState dw stages :=
  let accept := srcValid && s.srcReady hst
  let nextTog := if accept then !s.srcReqTog else s.srcReqTog
  let nextHold := if accept then srcData else s.holdReg
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let nextSrcLog := if accept then s.srcLog ++ [srcData] else s.srcLog
  let nextAck0 := resolveStage0Cnt s.ackWire s.dstCnt qAck0
  { s with
    holdReg := nextHold
    srcReqTog := nextTog
    reqWire := s.reqWire.launch nextTog
    ackWire := s.ackWire.settle
    ackSync := shiftStage qAck0 s.ackSync
    srcCnt := nextSrcCnt
    ackCnt := shiftStage nextAck0 s.ackCnt
    srcLog := nextSrcLog }

def mcpDstUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages)
    (qReq0 : Bool) : McpRegState dw stages :=
  let load := s.dstLoad hst
  let reqS := s.dstReqSync hst
  let nextData := if load then s.holdReg else s.dstData
  let nextAckTog := if load then reqS else s.dstAckTog
  let nextDstCnt := if load then s.reqCnt ⟨stages - 1, by omega⟩ else s.dstCnt
  let nextDstLog := if load then s.dstLog ++ [s.holdReg] else s.dstLog
  let nextReq0 := resolveStage0Cnt s.reqWire s.srcCnt qReq0
  { s with
    reqWire := s.reqWire.settle
    reqSync := shiftStage qReq0 s.reqSync
    dstValid := load
    dstData := nextData
    dstAckTog := nextAckTog
    ackWire := s.ackWire.launch nextAckTog
    reqCnt := shiftStage nextReq0 s.reqCnt
    dstCnt := nextDstCnt
    dstLog := nextDstLog }

def mcpBothUpdate {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages)
    (srcValid : Bool) (srcData : BitVec dw) (qReq0 qAck0 : Bool) : McpRegState dw stages :=
  let accept := srcValid && s.srcReady hst
  let nextTog := if accept then !s.srcReqTog else s.srcReqTog
  let nextHold := if accept then srcData else s.holdReg
  let nextSrcCnt := if accept then s.srcCnt + 1 else s.srcCnt
  let nextSrcLog := if accept then s.srcLog ++ [srcData] else s.srcLog
  let load := s.dstLoad hst
  let reqS := s.dstReqSync hst
  let nextData := if load then s.holdReg else s.dstData
  let nextAckTog := if load then reqS else s.dstAckTog
  let nextDstCnt := if load then s.reqCnt ⟨stages - 1, by omega⟩ else s.dstCnt
  let nextDstLog := if load then s.dstLog ++ [s.holdReg] else s.dstLog
  let nextAck0 := resolveStage0Cnt s.ackWire s.dstCnt qAck0
  let nextReq0 := resolveStage0Cnt s.reqWire s.srcCnt qReq0
  { s with
    holdReg := nextHold
    srcReqTog := nextTog
    reqWire := (s.reqWire.settle).launch nextTog
    reqSync := shiftStage qReq0 s.reqSync
    dstValid := load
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

inductive McpRegStep {dw stages : Nat} (hst : stages ≥ 2) :
    McpRegState dw stages → (ClockEvent × Bool × BitVec dw) → McpRegState dw stages → Prop where
  | srcTick (s : McpRegState dw stages) (srcValid : Bool) (srcData : BitVec dw) (qAck0 : Bool)
      (h_rst : s.srcRstN = true) (h_ack : s.ackWire.sample qAck0) :
      McpRegStep hst s (.srcTick, srcValid, srcData) (mcpSrcUpdate hst s srcValid srcData qAck0)
  | dstTick (s : McpRegState dw stages) (qReq0 : Bool)
      (h_rst : s.dstRstN = true) (h_req : s.reqWire.sample qReq0) :
      McpRegStep hst s (.dstTick, false, 0#dw) (mcpDstUpdate hst s qReq0)
  | bothTick (s : McpRegState dw stages) (srcValid : Bool) (srcData : BitVec dw) (qReq0 qAck0 : Bool)
      (h_srst : s.srcRstN = true) (h_drst : s.dstRstN = true)
      (h_req : s.reqWire.sample qReq0) (h_ack : s.ackWire.sample qAck0) :
      McpRegStep hst s (.bothTick, srcValid, srcData) (mcpBothUpdate hst s srcValid srcData qReq0 qAck0)
  | releaseSrcRst (s : McpRegState dw stages) (h : s.srcRstN = false) :
      McpRegStep hst s (.asyncResetSrc, false, 0#dw) { s with srcRstN := true }
  | releaseDstRst (s : McpRegState dw stages) (h : s.dstRstN = false) :
      McpRegStep hst s (.asyncResetDst, false, 0#dw) { s with dstRstN := true }

structure McpRegInv {dw stages : Nat} (hst : stages ≥ 2) (s : McpRegState dw stages) : Prop where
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
  -- Stream refinement & Fix S2 (`dstData` equals last delivered word, not necessarily current `holdReg`)
  stream_eq : s.srcLog = s.dstLog ++ (if s.dstCnt < s.srcCnt then [s.holdReg] else [])
  dst_len : s.dstLog.length = s.dstCnt
  valid_last : s.dstValid = true → s.dstLog.getLast? = some s.dstData
  -- Asymmetric reset safety (Fix S4)
  srst : s.srcRstN = false → s.srcCnt = 0 ∧ s.ackCnt ⟨stages - 1, by omega⟩ = 0
  drst : s.dstRstN = false → s.reqCnt ⟨stages - 1, by omega⟩ = 0 ∧ s.dstCnt = 0 ∧ s.dstValid = false

theorem mcp_reg_inv_init (dw stages : Nat) (hst : stages ≥ 2)
    (initHold : BitVec dw) (srcRst dstRst : Bool) :
    McpRegInv hst (McpRegState.init dw stages initHold srcRst dstRst) :=
  { stog := rfl
  , rs := fun _ => rfl
  , dtog := rfl
  , as_eq := fun _ => rfl
  , rwv := rfl
  , rwp := fun _ h => by simp [McpRegState.init, BoolWire.init] at h
  , awv := rfl
  , awp := fun _ h => by simp [McpRegState.init, BoolWire.init] at h
  , amono := fun _ _ _ => Nat.le_refl _
  , ad_le := Nat.le_refl _
  , dr_le := Nat.le_refl _
  , rmono := fun _ _ _ => Nat.le_refl _
  , rs_le := Nat.le_refl _
  , sa_le := by simp [McpRegState.init]
  , stream_eq := by simp [McpRegState.init]
  , dst_len := rfl
  , valid_last := fun h => by simp [McpRegState.init] at h
  , srst := fun _ => ⟨rfl, rfl⟩
  , drst := fun _ => ⟨rfl, rfl, rfl⟩ }

private theorem shift_parity_mcp {stages : Nat} (q0 : Bool) (sync : Fin stages → Bool)
    (n0 : Nat) (cnt : Fin stages → Nat)
    (hq : q0 = parityBit n0) (hs : ∀ i : Fin stages, sync i = parityBit (cnt i)) :
    ∀ i : Fin stages, shiftStage q0 sync i = parityBit (shiftStage n0 cnt i) := by
  intro i
  by_cases hi0 : i.val = 0
  · simp [hi0, hq]
  · rw [shiftStage_pos _ _ _ (by omega), shiftStage_pos _ _ _ (by omega)]
    exact hs ⟨i.val - 1, by omega⟩

private theorem mcp_ready_iff {dw stages : Nat} (hst : stages ≥ 2)
    (s : McpRegState dw stages) (hinv : McpRegInv hst s) (hrst : s.srcRstN = true) :
    s.srcReady hst = false ↔ s.srcCnt = s.ackCnt ⟨stages - 1, by omega⟩ + 1 := by
  unfold McpRegState.srcReady
  rw [hrst, hinv.stog, hinv.as_eq ⟨stages - 1, by omega⟩]
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hle : s.ackCnt ⟨stages - 1, by omega⟩ ≤ s.srcCnt :=
    Nat.le_trans h1 (Nat.le_trans hinv.ad_le (Nat.le_trans hinv.dr_le (Nat.le_trans h2 hinv.rs_le)))
  have hp := parityBit_eq_of_le_succ hle hinv.sa_le
  have hsa := hinv.sa_le
  cases hb1 : parityBit s.srcCnt <;> cases hb2 : parityBit (s.ackCnt ⟨stages - 1, by omega⟩) <;>
    simp_all <;> omega

private theorem mcp_load_iff {dw stages : Nat} (hst : stages ≥ 2)
    (s : McpRegState dw stages) (hinv : McpRegInv hst s) :
    s.dstLoad hst = true ↔ s.reqCnt ⟨stages - 1, by omega⟩ = s.dstCnt + 1 := by
  unfold McpRegState.dstLoad McpRegState.dstReqSync
  rw [hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog]
  have h1 := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hup : s.reqCnt ⟨stages - 1, by omega⟩ ≤ s.dstCnt + 1 := by
    have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
  have hp := parityBit_eq_of_le_succ hinv.dr_le hup
  have hdr := hinv.dr_le
  cases hb1 : parityBit (s.reqCnt ⟨stages - 1, by omega⟩) <;> cases hb2 : parityBit s.dstCnt <;>
    simp_all <;> omega

private theorem list_getLast?_append_singleton {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa [List.cons_append] using ih

theorem mcp_reg_inv_preserved {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : McpRegState dw stages) (ev : ClockEvent × Bool × BitVec dw)
    (hinv : McpRegInv hst s₁) (hstep : McpRegStep hst s₁ ev s₂) :
    McpRegInv hst s₂ := by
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
    have h_as' := shift_parity_mcp qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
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
          rw [(mcp_ready_iff hst s₁ hinv h_rst).mpr h1] at hrdy; cases hrdy
      have h_all_eq : s₁.dstCnt = s₁.srcCnt ∧ s₁.reqCnt ⟨0, by omega⟩ = s₁.srcCnt := by
        have := hinv.ad_le; have := hinv.dr_le; have := hinv.rs_le; omega
      have h_nlt : ¬ (s₁.dstCnt < s₁.srcCnt) := by omega
      have h_stream_eq : s₁.srcLog = s₁.dstLog := by
        have hs := hinv.stream_eq; simp [h_nlt] at hs; exact hs
      exact
        { stog := (by dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , rs := hinv.rs
        , dtog := hinv.dtog
        , as_eq := h_as'
        , rwv := (by dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte]
            intro old hold
            cases hpo : s₁.reqWire.pendingOld with
            | none =>
              unfold BoolWire.launch at hold
              rw [hpo, hinv.rwv] at hold
              cases hb : s₁.srcReqTog <;> simp [hb] at hold <;>
                (rw [hold, ← hb, hinv.stog]; exact ⟨by omega, by simp, by omega⟩)
            | some old0 =>
              have := hinv.rwp old0 hpo; omega)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [mcpSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , ad_le := (by dsimp [mcpSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , dr_le := hinv.dr_le
        , rmono := hinv.rmono
        , rs_le := (by dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , sa_le := (by dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte]; omega)
        , stream_eq := (by dsimp [mcpSrcUpdate]; simp only [hacc, ↓reduceIte, h_stream_eq]; simp [h_all_eq.1])
        , dst_len := hinv.dst_len
        , valid_last := hinv.valid_last
        , srst := (fun h0 => by dsimp [mcpSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
    · have hacc_f : (srcValid && s₁.srcReady hst) = false := by
        cases ha : (srcValid && s₁.srcReady hst)
        · rfl
        · exact absurd ha hacc
      exact
        { stog := (by dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
        , rs := hinv.rs
        , dtog := hinv.dtog
        , as_eq := h_as'
        , rwv := (by dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [hinv.rwv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.rwp old hold)
        , awv := hinv.awv
        , awp := (fun _ h => by dsimp [mcpSrcUpdate] at h; simp at h)
        , amono := hack_mono'
        , ad_le := (by dsimp [mcpSrcUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , dr_le := hinv.dr_le
        , rmono := hinv.rmono
        , rs_le := (by dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.rs_le)
        , sa_le := (by dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; have := hinv.sa_le; omega)
        , stream_eq := (by dsimp [mcpSrcUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
        , dst_len := hinv.dst_len
        , valid_last := hinv.valid_last
        , srst := (fun h0 => by dsimp [mcpSrcUpdate] at h0; rw [h_rst] at h0; cases h0)
        , drst := hinv.drst }
  | dstTick qReq0 h_rst h_req =>
    have hreq_res := resolveStage0Cnt_eq s₁.reqWire s₁.srcCnt (s₁.reqCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => hinv.rs_le) h_req
    have hreq_mono' := shiftStage_mono hst _ s₁.reqCnt hinv.rmono hreq_res.2.1
    have h_rs' := shift_parity_mcp qReq0 s₁.reqSync _ s₁.reqCnt hreq_res.1 hinv.rs
    have h_req_last' : shiftStage (resolveStage0Cnt s₁.reqWire s₁.srcCnt qReq0)
        s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      shiftStage_pos _ _ _ (by dsimp; omega)
    have h_req_last_le_prev : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.reqCnt ⟨stages - 2, by omega⟩ :=
      hinv.rmono ⟨stages - 2, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
    by_cases hload : s₁.dstLoad hst = true
    · have h_r_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := (mcp_load_iff hst s₁ hinv).mp hload
      have h_lt_src : s₁.dstCnt < s₁.srcCnt := by have := hinv.rs_le; omega
      have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by
        have := hinv.ad_le; have := hinv.sa_le; omega
      have h_prev_eq : s₁.reqCnt ⟨stages - 2, by omega⟩ = s₁.reqCnt ⟨stages - 1, by omega⟩ := by
        have h1 : s₁.reqCnt ⟨stages - 2, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 2, by omega⟩ (by dsimp; omega)) hinv.rs_le
        omega
      exact
        { stog := hinv.stog
        , rs := h_rs'
        , dtog := (by dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte]; exact hinv.rs ⟨stages - 1, by omega⟩)
        , as_eq := hinv.as_eq
        , rwv := hinv.rwv
        , rwp := (fun _ h => by dsimp [mcpDstUpdate] at h; simp at h)
        , awv := (by dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte, BoolWire.launch_val])
        , awp := (by
            dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte]
            intro old hold
            cases hpo : s₁.ackWire.pendingOld with
            | none =>
              unfold BoolWire.launch at hold
              rw [hpo, hinv.awv, McpRegState.dstReqSync, hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog, h_r_eq] at hold
              cases hb : parityBit s₁.dstCnt <;> simp [parityBit_succ, hb] at hold <;>
                (rw [hold, ← hb]; refine ⟨by omega, by simp [h_r_eq], by have := hinv.ad_le; omega⟩)
            | some old0 =>
              have := hinv.awp old0 hpo; have := hinv.ad_le; have := hinv.sa_le; have := hinv.rs_le
              have h_rle : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
                Nat.le_trans h_req_mono_all hinv.rs_le
              omega)
        , amono := hinv.amono
        , ad_le := (by dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte]; have := hinv.ad_le; omega)
        , dr_le := (by dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte, h_req_last']; exact h_req_last_le_prev)
        , rmono := hreq_mono'
        , rs_le := (by dsimp [mcpDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
        , sa_le := hinv.sa_le
        , stream_eq := (by
            dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte, h_src_eq, h_r_eq]
            have hs := hinv.stream_eq
            simp [h_lt_src] at hs
            simpa using hs)
        , dst_len := (by dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte, List.length_append, List.length_singleton, hinv.dst_len, h_r_eq])
        , valid_last := (by
            dsimp [mcpDstUpdate]; simp only [hload, ↓reduceIte]
            intro _; exact list_getLast?_append_singleton _ _)
        , srst := hinv.srst
        , drst := (fun h0 => by dsimp [mcpDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
    · have hload_f : s₁.dstLoad hst = false := by
        cases hl : s₁.dstLoad hst
        · rfl
        · exact absurd hl hload
      have h_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
        by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
        · exact he
        · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
            have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
          have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
          rw [(mcp_load_iff hst s₁ hinv).mpr h1] at hload_f; cases hload_f
      exact
        { stog := hinv.stog
        , rs := h_rs'
        , dtog := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dtog)
        , as_eq := hinv.as_eq
        , rwv := hinv.rwv
        , rwp := (fun _ h => by dsimp [mcpDstUpdate] at h; simp at h)
        , awv := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , awp := (by
            dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [hinv.awv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            exact hinv.awp old hold)
        , amono := hinv.amono
        , ad_le := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.ad_le)
        , dr_le := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, h_req_last']; omega)
        , rmono := hreq_mono'
        , rs_le := (by dsimp [mcpDstUpdate]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
        , sa_le := hinv.sa_le
        , stream_eq := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
        , dst_len := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dst_len)
        , valid_last := (by dsimp [mcpDstUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; intro h; cases h)
        , srst := hinv.srst
        , drst := (fun h0 => by dsimp [mcpDstUpdate] at h0; rw [h_rst] at h0; cases h0) }
  | bothTick srcValid srcData qReq0 qAck0 h_srst h_drst h_req h_ack =>
    have hreq_res := resolveStage0Cnt_eq s₁.reqWire s₁.srcCnt (s₁.reqCnt ⟨0, by omega⟩) qReq0
      (hinv.rwv.trans hinv.stog) hinv.rwp (fun _ => hinv.rs_le) h_req
    have hack_res := resolveStage0Cnt_eq s₁.ackWire s₁.dstCnt (s₁.ackCnt ⟨0, by omega⟩) qAck0
      (hinv.awv.trans hinv.dtog) hinv.awp (fun _ => hinv.ad_le) h_ack
    have hreq_mono' := shiftStage_mono hst _ s₁.reqCnt hinv.rmono hreq_res.2.1
    have hack_mono' := shiftStage_mono hst _ s₁.ackCnt hinv.amono hack_res.2.1
    have h_rs' := shift_parity_mcp qReq0 s₁.reqSync _ s₁.reqCnt hreq_res.1 hinv.rs
    have h_as' := shift_parity_mcp qAck0 s₁.ackSync _ s₁.ackCnt hack_res.1 hinv.as_eq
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
    -- Critical simultaneous invariant: `accept = true` (`srcCnt = ack_last`) and `load = true` (`req_last = dstCnt + 1`) are MUTUALLY EXCLUSIVE!
    by_cases hacc : (srcValid && s₁.srcReady hst) = true
    · have hrdy : s₁.srcReady hst = true := by cases hr : s₁.srcReady hst <;> simp [hr] at hacc ⊢
      have hsrc_eq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ := by
        by_cases heq : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩
        · exact heq
        · have hle : s₁.ackCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
            Nat.le_trans h_ack_mono_all (Nat.le_trans hinv.ad_le (Nat.le_trans hinv.dr_le (Nat.le_trans h_req_mono_all hinv.rs_le)))
          have hsa := hinv.sa_le
          have h1 : s₁.srcCnt = s₁.ackCnt ⟨stages - 1, by omega⟩ + 1 := by omega
          rw [(mcp_ready_iff hst s₁ hinv h_srst).mpr h1] at hrdy; cases hrdy
      have h_all_eq : s₁.dstCnt = s₁.srcCnt ∧ s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
        have := hinv.ad_le; have := hinv.dr_le; have := hinv.rs_le; omega
      have hload_f : s₁.dstLoad hst = false := by
        cases hl : s₁.dstLoad hst with
        | false => rfl
        | true => have := (mcp_load_iff hst s₁ hinv).mp hl; omega
      have h_nlt : ¬ (s₁.dstCnt < s₁.srcCnt) := by omega
      have h_stream_eq : s₁.srcLog = s₁.dstLog := by
        have hs := hinv.stream_eq; simp [h_nlt] at hs; exact hs
      exact
        { stog := (by dsimp [mcpBothUpdate]; simp only [hacc, ↓reduceIte]; rw [parityBit_succ, hinv.stog])
        , rs := h_rs'
        , dtog := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dtog)
        , as_eq := h_as'
        , rwv := (by dsimp [mcpBothUpdate]; simp only [hacc, ↓reduceIte, BoolWire.launch_val])
        , rwp := (by
            dsimp [mcpBothUpdate]; simp only [hacc, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
            cases hb : s₁.srcReqTog <;> simp [hb] at hold <;>
              (rw [hold, ← hb, hinv.stog]; refine ⟨by omega, by simp, ?_⟩;
               rw [shiftStage_zero _ _ _ (by dsimp)]; have := hreq_res.2.2; omega))
        , awv := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
        , awp := (by
            dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]
            intro old hold
            unfold BoolWire.launch at hold
            rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
            simp only [beq_self_eq_true, ↓reduceIte] at hold
            cases hold)
        , amono := hack_mono'
        , ad_le := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
        , dr_le := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, h_req_last']; omega)
        , rmono := hreq_mono'
        , rs_le := (by dsimp [mcpBothUpdate]; simp only [hacc, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; have := hreq_res.2.2; omega)
        , sa_le := (by dsimp [mcpBothUpdate]; simp only [hacc, ↓reduceIte]; rw [h_ack_last']; omega)
        , stream_eq := (by dsimp [mcpBothUpdate]; simp only [hacc, hload_f, Bool.false_eq_true, ↓reduceIte, h_stream_eq]; simp [h_all_eq.1])
        , dst_len := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dst_len)
        , valid_last := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; intro h; cases h)
        , srst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_srst] at h0; cases h0)
        , drst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
    · have hacc_f : (srcValid && s₁.srcReady hst) = false := by
        cases ha : (srcValid && s₁.srcReady hst)
        · rfl
        · exact absurd ha hacc
      by_cases hload : s₁.dstLoad hst = true
      · have h_r_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := (mcp_load_iff hst s₁ hinv).mp hload
        have h_lt_src : s₁.dstCnt < s₁.srcCnt := by have := hinv.rs_le; omega
        have h_src_eq : s₁.srcCnt = s₁.dstCnt + 1 := by have := hinv.sa_le; omega
        exact
          { stog := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
          , rs := h_rs'
          , dtog := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte]; exact hinv.rs ⟨stages - 1, by omega⟩)
          , as_eq := h_as'
          , rwv := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
          , rwp := (by
              dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold
              rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              cases hold)
          , awv := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte, BoolWire.launch_val])
          , awp := (by
              dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold
              rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv, McpRegState.dstReqSync,
                hinv.rs ⟨stages - 1, by omega⟩, hinv.dtog, h_r_eq] at hold
              cases hb : parityBit s₁.dstCnt <;> simp [parityBit_succ, hb] at hold <;>
                (rw [hold, ← hb, h_r_eq, shiftStage_zero _ _ _ (by dsimp)]
                 refine ⟨by omega, by simp, by have := hack_res.2.2; omega⟩))
          , amono := hack_mono'
          , ad_le := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; have := hack_res.2.2; omega)
          , dr_le := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte, h_req_last']; exact h_req_last_le_prev)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
          , stream_eq := (by
              dsimp [mcpBothUpdate]; simp only [hacc_f, hload, Bool.false_eq_true, ↓reduceIte, h_src_eq, h_r_eq]
              have hs := hinv.stream_eq
              simp [h_lt_src] at hs
              simpa using hs)
          , dst_len := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte, List.length_append, List.length_singleton, hinv.dst_len, h_r_eq])
          , valid_last := (by dsimp [mcpBothUpdate]; simp only [hload, ↓reduceIte]; intro _; exact list_getLast?_append_singleton _ _)
          , srst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_srst] at h0; cases h0)
          , drst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_drst] at h0; cases h0) }
      · have hload_f : s₁.dstLoad hst = false := by
          cases hl : s₁.dstLoad hst
          · rfl
          · exact absurd hl hload
        have h_eq : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
          by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
          · exact he
          · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
              have := hinv.rs_le; have := hinv.sa_le; omega
            have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
            rw [(mcp_load_iff hst s₁ hinv).mpr h1] at hload_f; cases hload_f
        exact
          { stog := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stog)
          , rs := h_rs'
          , dtog := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dtog)
          , as_eq := h_as'
          , rwv := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
          , rwp := (by
              dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold
              rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.rwv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              cases hold)
          , awv := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, BoolWire.launch_val])
          , awp := (by
              dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]
              intro old hold
              unfold BoolWire.launch at hold
              rw [BoolWire.settle_pendingOld, BoolWire.settle_val, hinv.awv] at hold
              simp only [beq_self_eq_true, ↓reduceIte] at hold
              cases hold)
          , amono := hack_mono'
          , ad_le := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hack_res.2.2)
          , dr_le := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte, h_req_last']; omega)
          , rmono := hreq_mono'
          , rs_le := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [shiftStage_zero _ _ _ (by dsimp)]; exact hreq_res.2.2)
          , sa_le := (by dsimp [mcpBothUpdate]; simp only [hacc_f, Bool.false_eq_true, ↓reduceIte]; rw [h_ack_last']; have := hinv.sa_le; omega)
          , stream_eq := (by dsimp [mcpBothUpdate]; simp only [hacc_f, hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.stream_eq)
          , dst_len := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; exact hinv.dst_len)
          , valid_last := (by dsimp [mcpBothUpdate]; simp only [hload_f, Bool.false_eq_true, ↓reduceIte]; intro h; cases h)
          , srst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_srst] at h0; cases h0)
          , drst := (fun h0 => by dsimp [mcpBothUpdate] at h0; rw [h_drst] at h0; cases h0) }

/-! ### Contract Quiescence, Refinement & Unilateral-Reset Hazard Theorems -/

/-- Bundled-Data Quiescence Theorem: whenever `dstLoad = true`, `srcReady = false`
    and `holdReg` CANNOT mutate on the source clock — proving zero data-bus metastability. -/
theorem hold_reg_quiescent_at_capture {dw stages : Nat} (hst : stages ≥ 2)
    (s : McpRegState dw stages) (hinv : McpRegInv hst s)
    (hrst : s.srcRstN = true)
    (hload : s.dstLoad hst = true) :
    s.srcReady hst = false := by
  have h1 := (mcp_load_iff hst s hinv).mp hload
  have h2 : s.ackCnt ⟨stages - 1, by omega⟩ ≤ s.dstCnt :=
    Nat.le_trans (hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.ad_le
  have h3 : s.reqCnt ⟨stages - 1, by omega⟩ ≤ s.srcCnt :=
    Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
  have hsa := hinv.sa_le
  exact (mcp_ready_iff hst s hinv hrst).mpr (by omega)

theorem hold_reg_stable_when_busy {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : McpRegState dw stages) (srcValid : Bool) (srcData : BitVec dw)
    (hbusy : s₁.srcReady hst = false)
    (hstep : McpRegStep hst s₁ (.srcTick, srcValid, srcData) s₂) :
    s₂.holdReg = s₁.holdReg := by
  cases hstep
  simp [mcpSrcUpdate, hbusy]

/-- Exact 1-slot channel refinement (`srcLog = dstLog ++ inFlight.toList`,
    and whenever `dstValid = true`, `dstData` equals the last delivered word). -/
theorem mcp_channel_refinement {dw stages : Nat} (hst : stages ≥ 2)
    (s : McpRegState dw stages) (hinv : McpRegInv hst s) :
    s.srcLog = s.dstLog ++ (if s.dstCnt < s.srcCnt then [s.holdReg] else []) ∧
    (s.dstValid = true → s.dstLog.getLast? = some s.dstData) :=
  ⟨hinv.stream_eq, hinv.valid_last⟩

/-- Unilateral Reset Hazard (Review Fix S4):
    Resetting `src_rst_n` alone while `dstAckTog = true` fabricates a phantom `dstLoad = true`
    even though `srcLog = []` and `holdReg` was never freshly handshaken! -/
theorem mcp_unilateral_reset_hazard :
    ∃ s : McpRegState 8 2,
      s.srcReqTog = false ∧ s.dstReqSync (by omega) = false ∧ s.dstAckTog = true ∧
      s.dstLoad (by omega) = true := by
  refine ⟨{ McpRegState.init 8 2 (0xAA#8) with dstAckTog := true }, rfl, rfl, rfl, rfl⟩

/-- Bounded Liveness measure for `cdcforge_mcp_reg`. -/
def mcpMeasure {dw stages : Nat} (s : McpRegState dw stages) : Nat :=
  let reqLag := sumLag stages s.srcCnt s.reqCnt + wirePendBit s.reqWire
  let dstLag := s.srcCnt - s.dstCnt
  let ackLag := sumLag stages s.srcCnt s.ackCnt + wirePendBit s.ackWire
  2 * (reqLag + dstLag) + ackLag

theorem mcp_liveness_dst_decreases {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : McpRegState dw stages) (hinv : McpRegInv hst s₁)
    (h_pending : s₁.dstCnt < s₁.srcCnt ∨ s₁.reqWire.pendingOld.isSome = true)
    (hstep : McpRegStep hst s₁ (.dstTick, false, 0#dw) s₂) :
    mcpMeasure s₂ < mcpMeasure s₁ := by
  cases hstep with
  | dstTick qReq0 h_rst h_req =>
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
    unfold mcpMeasure
    dsimp only [mcpDstUpdate]
    have h_settle_zero : wirePendBit s₁.reqWire.settle = 0 := by simp [wirePendBit]
    rw [h_settle_zero]
    by_cases hload : s₁.dstLoad hst = true
    · have h_r_eq := (mcp_load_iff hst s₁ hinv).mp hload
      have h_dst_lt : s₁.srcCnt - s₁.reqCnt ⟨stages - 1, by omega⟩ < s₁.srcCnt - s₁.dstCnt := by
        have h_req_le_src : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.srcCnt :=
          Nat.le_trans (hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)) hinv.rs_le
        omega
      simp only [hload, ↓reduceIte]
      have h_ack_bound : wirePendBit (s₁.ackWire.launch (s₁.dstReqSync hst)) ≤ wirePendBit s₁.ackWire + 1 := by
        unfold wirePendBit
        cases (s₁.ackWire.launch (s₁.dstReqSync hst)).pendingOld <;> cases s₁.ackWire.pendingOld <;> simp
      have h_w_le : wirePendBit s₁.reqWire ≥ 0 := Nat.zero_le _
      omega
    · have hload_f : s₁.dstLoad hst = false := by
        cases hl : s₁.dstLoad hst
        · rfl
        · exact absurd hl hload
      simp only [hload_f, Bool.false_eq_true, ↓reduceIte]
      have h_aw_unchanged : (s₁.ackWire.launch s₁.dstAckTog).pendingOld = s₁.ackWire.pendingOld := by
        unfold BoolWire.launch; rw [hinv.awv]; simp
      have h_awp_eq : wirePendBit (s₁.ackWire.launch s₁.dstAckTog) = wirePendBit s₁.ackWire := by
        simp [wirePendBit, h_aw_unchanged]
      rw [h_awp_eq]
      have h_req_eq_dst : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt := by
        by_cases he : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt
        · exact he
        · have hup : s₁.reqCnt ⟨stages - 1, by omega⟩ ≤ s₁.dstCnt + 1 := by
            have := hinv.rmono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
            have := hinv.amono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
            have := hinv.ad_le; have := hinv.rs_le; have := hinv.sa_le; omega
          have h1 : s₁.reqCnt ⟨stages - 1, by omega⟩ = s₁.dstCnt + 1 := by have := hinv.dr_le; omega
          rw [(mcp_load_iff hst s₁ hinv).mpr h1] at hload_f; cases hload_f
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
