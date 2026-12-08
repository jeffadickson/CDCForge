/-
  CDCForge.BramFifo — BRAM-Inferable Sync-Read Dual-Clock Async FIFO with Levels
  (`rtl/cdcforge_bram_fifo.sv` and `contracts/cdcforge_bram_fifo.vfc`).

  Composes `CDCForge.AsyncFifo` (Cummings Style #1 BRAM array + Gray pointers)
  with the 1-entry synchronous BRAM FWFT output prefetch stage (`bramQ`, `outValid`),
  for ALL data widths `dw`, address widths `aw >= 1`, synchronizer stages `stages >= 2`,
  and programmable almost-full / almost-empty thresholds.

  Proves:
  - Inductive invariant preservation across arbitrary dual-clock interleavings
  - Write-side level conservative upper bound (`fifoContents.length <= wlevel.toNat`)
  - Read-side level conservative lower bound (`rlevel.toNat <= inFlight.length`)
  - End-to-end lossless FWFT queue refinement (`wLog = rLogOut ++ inFlight` and head = `rdata`)

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.AsyncFifo

namespace CDCForge

structure BramFifoState (dw aw stages : Nat) where
  fifo     : AsyncFifoState dw aw stages
  outValid : Bool
  bramQ    : BitVec dw
  rLogOut  : List (BitVec dw)

def BramFifoState.rempty {dw aw stages : Nat} (s : BramFifoState dw aw stages) : Bool :=
  !s.outValid

def BramFifoState.rdata {dw aw stages : Nat} (s : BramFifoState dw aw stages) : BitVec dw :=
  s.bramQ

def BramFifoState.wfull {dw aw stages : Nat} (s : BramFifoState dw aw stages) : Bool :=
  s.fifo.wFull

def BramFifoState.inFlight {dw aw stages : Nat} (s : BramFifoState dw aw stages) : List (BitVec dw) :=
  (if s.outValid then [s.bramQ] else []) ++ s.fifo.fifoContents

def BramFifoState.wlevel {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) : BitVec (aw + 1) :=
  BitVec.ofNat (aw + 1) s.fifo.wBin - grayToBin (s.fifo.r2wSync ⟨stages - 1, by omega⟩)

def BramFifoState.rlevel {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) : BitVec (aw + 1) :=
  (grayToBin (s.fifo.w2rSync ⟨stages - 1, by omega⟩) - BitVec.ofNat (aw + 1) s.fifo.rBin) +
    (if s.outValid then 1#(aw + 1) else 0#(aw + 1))

def BramFifoState.walmostFull {dw aw stages : Nat} (hst : stages ≥ 2)
    (afullThresh : Nat) (s : BramFifoState dw aw stages) : Bool :=
  s.wfull || decide (afullThresh ≤ (s.wlevel hst).toNat)

def BramFifoState.ralmostEmpty {dw aw stages : Nat} (hst : stages ≥ 2)
    (aemptyThresh : Nat) (s : BramFifoState dw aw stages) : Bool :=
  s.rempty || decide ((s.rlevel hst).toNat ≤ aemptyThresh)

def BramFifoState.init (dw aw stages : Nat) (initMem : Nat → BitVec dw)
    (wRst rRst : Bool := true) : BramFifoState dw aw stages :=
  { fifo := AsyncFifoState.init dw aw stages initMem wRst rRst
  , outValid := false
  , bramQ := 0#dw
  , rLogOut := [] }

def bramWriteUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
    (qr0 : BitVec (aw + 1)) : BramFifoState dw aw stages :=
  { s with fifo := fifoWriteUpdate hst s.fifo winc wdata qr0 }

def bramReadUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (rinc : Bool)
    (qw0 : BitVec (aw + 1)) : BramFifoState dw aw stages :=
  let bramRdEn := !s.fifo.rEmpty && (!s.outValid || rinc)
  let nextFifo := fifoReadUpdate hst s.fifo bramRdEn qw0
  let nextValid := if bramRdEn then true else if rinc then false else s.outValid
  let nextQ := if bramRdEn then s.fifo.rdata else s.bramQ
  let nextLog := if s.outValid && rinc then s.rLogOut ++ [s.bramQ] else s.rLogOut
  { fifo := nextFifo
  , outValid := nextValid
  , bramQ := nextQ
  , rLogOut := nextLog }

def bramBothUpdate {dw aw stages : Nat} (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw) (rinc : Bool)
    (qw0 qr0 : BitVec (aw + 1)) : BramFifoState dw aw stages :=
  let bramRdEn := !s.fifo.rEmpty && (!s.outValid || rinc)
  let nextFifo := fifoBothUpdate hst s.fifo winc wdata bramRdEn qw0 qr0
  let nextValid := if bramRdEn then true else if rinc then false else s.outValid
  let nextQ := if bramRdEn then s.fifo.rdata else s.bramQ
  let nextLog := if s.outValid && rinc then s.rLogOut ++ [s.bramQ] else s.rLogOut
  { fifo := nextFifo
  , outValid := nextValid
  , bramQ := nextQ
  , rLogOut := nextLog }

inductive BramFifoStep {dw aw stages : Nat} (hst : stages ≥ 2) :
    BramFifoState dw aw stages → (ClockEvent × Bool × BitVec dw × Bool) →
    BramFifoState dw aw stages → Prop where
  | wTick (s : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
      (qr0 : BitVec (aw + 1))
      (h_rst : s.fifo.wRstN = true)
      (h_meta : s.fifo.r2wWire.sampleWindow qr0)
      (h_skew : (winc && !s.fifo.wFull) = true → s.fifo.w2rWire.pendingOld = none) :
      BramFifoStep hst s (.srcTick, winc, wdata, false) (bramWriteUpdate hst s winc wdata qr0)
  | rTick (s : BramFifoState dw aw stages) (rinc : Bool)
      (qw0 : BitVec (aw + 1))
      (h_rst : s.fifo.rRstN = true)
      (h_meta : s.fifo.w2rWire.sampleWindow qw0)
      (h_skew : (!s.fifo.rEmpty && (!s.outValid || rinc)) = true → s.fifo.r2wWire.pendingOld = none) :
      BramFifoStep hst s (.dstTick, false, 0#dw, rinc) (bramReadUpdate hst s rinc qw0)
  | bothTick (s : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw) (rinc : Bool)
      (qw0 qr0 : BitVec (aw + 1))
      (h_wrst : s.fifo.wRstN = true) (h_rrst : s.fifo.rRstN = true)
      (h_wmeta : s.fifo.w2rWire.sampleWindow qw0)
      (h_rmeta : s.fifo.r2wWire.sampleWindow qr0) :
      BramFifoStep hst s (.bothTick, winc, wdata, rinc) (bramBothUpdate hst s winc wdata rinc qw0 qr0)
  | rstBoth (s : BramFifoState dw aw stages) (initMem : Nat → BitVec dw) :
      BramFifoStep hst s (.asyncResetSrc, false, 0#dw, false)
        (BramFifoState.init dw aw stages initMem true true)
  | coordinatedReset (s : BramFifoState dw aw stages) (wRst' rRst' : Bool)
      (h_coord : wRst' = false ∨ rRst' = false → wRst' = false ∧ rRst' = false) :
      BramFifoStep hst s (.asyncResetSrc, false, 0#dw, false)
        { fifo :=
            { s.fifo with
              wRstN := wRst'
              rRstN := rRst'
              wBin := if wRst' then s.fifo.wBin else 0
              rBin := if rRst' then s.fifo.rBin else 0
              wFull := if wRst' then s.fifo.wFull else true
              rEmpty := if rRst' then s.fifo.rEmpty else true
              w2rWire := if wRst' then s.fifo.w2rWire else CdcWire.init (binToGray (0#(aw + 1)))
              r2wWire := if rRst' then s.fifo.r2wWire else CdcWire.init (binToGray (0#(aw + 1)))
              w2rSync := if rRst' then s.fifo.w2rSync else (fun _ => binToGray (0#(aw + 1)))
              r2wSync := if wRst' then s.fifo.r2wSync else (fun _ => binToGray (0#(aw + 1)))
              w2rCnt := if rRst' then s.fifo.w2rCnt else (fun _ => 0)
              r2wCnt := if wRst' then s.fifo.r2wCnt else (fun _ => 0)
              wLog := if wRst' then s.fifo.wLog else []
              rLog := if rRst' then s.fifo.rLog else [] }
        , outValid := if rRst' then s.outValid else false
        , bramQ := if rRst' then s.bramQ else 0#dw
        , rLogOut := if rRst' then s.rLogOut else [] }
  | asyncReleaseSrc (s : BramFifoState dw aw stages)
      (h_quiet : s.fifo.wBin = 0 ∧ s.fifo.rBin = 0) :
      BramFifoStep hst s (.asyncResetSrc, true, 0#dw, false)
        { s with fifo := { s.fifo with wRstN := true } }
  | asyncReleaseDst (s : BramFifoState dw aw stages)
      (h_quiet : s.fifo.wBin = 0 ∧ s.fifo.rBin = 0) :
      BramFifoStep hst s (.asyncResetDst, false, 0#dw, true)
        { s with fifo := { s.fifo with rRstN := true } }

structure BramFifoInv {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) : Prop where
  fifo_inv : AsyncFifoInv haw hst s.fifo
  pipe_eq  : s.fifo.rLog = s.rLogOut ++ (if s.outValid then [s.bramQ] else [])

theorem bram_fifo_inv_init (dw aw stages : Nat) (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (initMem : Nat → BitVec dw) (wRst rRst : Bool := true) :
    BramFifoInv haw hst (BramFifoState.init dw aw stages initMem wRst rRst) :=
  { fifo_inv := async_fifo_inv_init dw aw stages haw hst initMem wRst rRst
  , pipe_eq := rfl }

private theorem bram_pipe_step {dw : Type} (rLog rLogOut : List dw)
    (outValid rinc empty : Bool) (head q : dw)
    (h_eq : rLog = rLogOut ++ (if outValid then [q] else [])) :
    let rd := !empty && (!outValid || rinc)
    let rLog' := if rd && !empty then rLog ++ [head] else rLog
    let valid' := if rd then true else if rinc then false else outValid
    let q' := if rd then head else q
    let out' := if outValid && rinc then rLogOut ++ [q] else rLogOut
    rLog' = out' ++ (if valid' then [q'] else []) := by
  cases empty <;> cases outValid <;> cases rinc <;> simp [h_eq]

theorem bram_fifo_inv_preserved {dw aw stages : Nat} (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : BramFifoState dw aw stages) (ev : ClockEvent × Bool × BitVec dw × Bool)
    (hinv : BramFifoInv haw hst s₁) (hstep : BramFifoStep hst s₁ ev s₂) :
    BramFifoInv haw hst s₂ := by
  cases hstep with
  | wTick winc wdata qr0 h_rst h_meta h_skew =>
    exact
      { fifo_inv := async_fifo_inv_preserved haw hst s₁.fifo _ _ hinv.fifo_inv
          (AsyncFifoStep.srcTick s₁.fifo winc wdata qr0 h_rst h_meta h_skew)
      , pipe_eq := hinv.pipe_eq }
  | rTick rinc qw0 h_rst h_meta h_skew =>
    have h_sk' : ( (!s₁.fifo.rEmpty && (!s₁.outValid || rinc)) && !s₁.fifo.rEmpty ) = true →
        s₁.fifo.r2wWire.pendingOld = none := fun h => by
      apply h_skew
      cases h1 : (!s₁.fifo.rEmpty && (!s₁.outValid || rinc)) <;> simp_all
    refine
      { fifo_inv := async_fifo_inv_preserved haw hst s₁.fifo _ _ hinv.fifo_inv
          (AsyncFifoStep.dstTick s₁.fifo (!s₁.fifo.rEmpty && (!s₁.outValid || rinc)) qw0
            h_rst h_meta h_sk')
      , pipe_eq := by
          dsimp [bramReadUpdate, fifoReadUpdate]
          simpa using bram_pipe_step s₁.fifo.rLog s₁.rLogOut s₁.outValid rinc
            s₁.fifo.rEmpty s₁.fifo.rdata s₁.bramQ hinv.pipe_eq }
  | bothTick winc wdata rinc qw0 qr0 h_wrst h_rrst h_wmeta h_rmeta =>
    refine
      { fifo_inv := async_fifo_inv_preserved haw hst s₁.fifo _ _ hinv.fifo_inv
          (AsyncFifoStep.bothTick s₁.fifo winc wdata (!s₁.fifo.rEmpty && (!s₁.outValid || rinc))
            qw0 qr0 h_wrst h_rrst h_wmeta h_rmeta)
      , pipe_eq := by
          dsimp [bramBothUpdate, fifoBothUpdate]
          simpa using bram_pipe_step s₁.fifo.rLog s₁.rLogOut s₁.outValid rinc
            s₁.fifo.rEmpty s₁.fifo.rdata s₁.bramQ hinv.pipe_eq }
  | rstBoth initMem =>
    exact bram_fifo_inv_init dw aw stages haw hst initMem true true
  | coordinatedReset wRst' rRst' h_coord =>
    refine
      { fifo_inv := by
          dsimp only
          exact @async_fifo_inv_preserved dw aw stages haw hst s₁.fifo _ (.asyncResetSrc, false, 0#dw, false)
            hinv.fifo_inv (@AsyncFifoStep.coordinatedReset dw aw stages hst s₁.fifo wRst' rRst' h_coord)
      , pipe_eq := by
          cases rRst' with
          | false => simp
          | true => simpa using hinv.pipe_eq }
  | asyncReleaseSrc hq =>
    exact
      { fifo_inv := @async_fifo_inv_preserved dw aw stages haw hst s₁.fifo _ _ hinv.fifo_inv
          (@AsyncFifoStep.asyncReleaseSrc dw aw stages hst s₁.fifo hq)
      , pipe_eq := hinv.pipe_eq }
  | asyncReleaseDst hq =>
    exact
      { fifo_inv := @async_fifo_inv_preserved dw aw stages haw hst s₁.fifo _ _ hinv.fifo_inv
          (@AsyncFifoStep.asyncReleaseDst dw aw stages hst s₁.fifo hq)
      , pipe_eq := hinv.pipe_eq }

private theorem bitvec_sub_toNat_bram {w a b : Nat} (hle : b ≤ a) (hlt : a - b < 2 ^ w) :
    (BitVec.ofNat w a - BitVec.ofNat w b).toNat = a - b := by
  have hdiff : BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
    apply BitVec.eq_of_toNat_eq
    have ha : a = b + (a - b) := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hpow : 0 < 2 ^ w := Nat.pow_pos (by omega)
    have ha_mod : a % 2 ^ w = (b % 2 ^ w + (a - b) % 2 ^ w) % 2 ^ w := by
      conv => lhs; rw [ha, Nat.add_mod]
    rw [ha_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : 2 ^ w - b % 2 ^ w + (b % 2 ^ w + (a - b) % 2 ^ w) = 2 ^ w + (a - b) % 2 ^ w := by
      have := Nat.mod_lt b hpow; omega
    rw [this, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hpow)]
  rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem two_pow_lt_succ {aw : Nat} (haw : 1 ≤ aw) : 2 ^ aw + 1 < 2 ^ (aw + 1) := by
  rw [Nat.pow_succ]
  have hge : 2 ≤ 2 ^ aw := by
    calc 2 = 2 ^ 1 := by omega
    _ ≤ 2 ^ aw := Nat.pow_le_pow_right (by omega) haw
  omega

/-- Write-Level Conservative Upper Bound Theorem:
    `wlevel` never under-estimates true BRAM occupancy (`fifoContents.length <= wlevel.toNat`),
    so `walmost_full` cannot fail to warn when near capacity. -/
theorem bram_fifo_wlevel_conservative_upper_bound {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s) :
    s.fifo.fifoContents.length ≤ (s.wlevel hst).toNat := by
  have hi := hinv.fifo_inv
  have h1 := hi.r2w_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hi.w2r_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hr2w := Nat.le_trans h1 hi.r2w_le_r
  have hr_w := Nat.le_trans hi.r_le_w2r (Nat.le_trans h2 hi.w2r_le_w)
  have hdep := hi.w_le_r2w_depth
  have hlt : s.fifo.wBin - s.fifo.r2wCnt ⟨stages - 1, by omega⟩ < 2 ^ (aw + 1) := by
    have := two_pow_lt_succ haw; omega
  have hlen : s.fifo.fifoContents.length = s.fifo.wBin - s.fifo.rBin := by
    simp [AsyncFifoState.fifoContents]
  unfold BramFifoState.wlevel
  rw [hi.r2w_enc ⟨stages - 1, by omega⟩, grayToBin_binToGray,
    bitvec_sub_toNat_bram (Nat.le_trans hr2w hr_w) hlt, hlen]
  omega

/-- Read-Level Conservative Lower Bound Theorem:
    `rlevel` never over-estimates true total buffered items (`rlevel.toNat <= inFlight.length`),
    so `ralmost_empty` never over-promises unread data. -/
theorem bram_fifo_rlevel_conservative_lower_bound {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s) :
    (s.rlevel hst).toNat ≤ s.inFlight.length := by
  have hi := hinv.fifo_inv
  have h1 := hi.r2w_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have h2 := hi.w2r_mono ⟨0, by omega⟩ ⟨stages - 1, by omega⟩ (by dsimp; omega)
  have hr_w2r := hi.r_le_w2r
  have hw2r_w := Nat.le_trans h2 hi.w2r_le_w
  have hr2w_r := Nat.le_trans h1 hi.r2w_le_r
  have hdep := hi.w_le_r2w_depth
  have hlt_pow := two_pow_lt_succ haw
  have hlt : s.fifo.w2rCnt ⟨stages - 1, by omega⟩ - s.fifo.rBin < 2 ^ (aw + 1) := by omega
  have hlen : s.inFlight.length =
      (if s.outValid then 1 else 0) + (s.fifo.wBin - s.fifo.rBin) := by
    unfold BramFifoState.inFlight AsyncFifoState.fifoContents
    cases s.outValid <;> simp [Nat.add_comm]
  unfold BramFifoState.rlevel
  rw [hi.w2r_enc ⟨stages - 1, by omega⟩, grayToBin_binToGray]
  have hdiff : (BitVec.ofNat (aw + 1) (s.fifo.w2rCnt ⟨stages - 1, by omega⟩) -
      BitVec.ofNat (aw + 1) s.fifo.rBin).toNat =
      s.fifo.w2rCnt ⟨stages - 1, by omega⟩ - s.fifo.rBin :=
    bitvec_sub_toNat_bram hr_w2r hlt
  have h1lt : 1 < 2 ^ (aw + 1) := by omega
  cases hov : s.outValid with
  | false =>
    simp only [hov, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hdiff, hlen]
    omega
  | true =>
    simp only [hov, ↓reduceIte, BitVec.toNat_add, hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt, hlen]
    have hsum_lt : (s.fifo.w2rCnt ⟨stages - 1, by omega⟩ - s.fifo.rBin) + 1 < 2 ^ (aw + 1) := by omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    omega

/-- End-to-End FWFT Queue Refinement Theorem:
    All accepted writes are preserved in exact FIFO order across `rLogOut` and `inFlight`,
    and whenever `!rempty`, `inFlight.head? = some rdata` (`bramQ`). -/
theorem bram_fifo_queue_refinement {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s) :
    s.fifo.wLog = s.rLogOut ++ s.inFlight ∧
    (s.rempty = false → s.inFlight.head? = some s.rdata) := by
  refine ⟨?_, fun hne => ?_⟩
  · unfold BramFifoState.inFlight
    rw [← List.append_assoc, ← hinv.pipe_eq, hinv.fifo_inv.stream_eq]
  · unfold BramFifoState.rempty at hne
    have hov : s.outValid = true := by cases h : s.outValid <;> simp_all
    simp [BramFifoState.inFlight, BramFifoState.rdata, hov]

/-- No-Overflow Theorem: when `wfull = true`, `wTick` keeps `wBin` and `fifoContents` unchanged. -/
theorem bram_fifo_no_overflow {dw aw stages : Nat} (_haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : BramFifoState dw aw stages) (winc : Bool) (wdata : BitVec dw)
    (hstep : BramFifoStep hst s₁ (.srcTick, winc, wdata, false) s₂)
    (hf : s₁.wfull = true) :
    s₂.fifo.wBin = s₁.fifo.wBin ∧ s₂.fifo.wLog = s₁.fifo.wLog := by
  cases hstep with
  | wTick =>
    simp only [BramFifoState.wfull] at hf
    simp [bramWriteUpdate, fifoWriteUpdate, hf]

/-- No-Underflow Theorem: when `rempty = true` and underlying BRAM is empty, `rTick`
    cannot advance `rBin` or `rLogOut` (`outValid` stays `false`). -/
theorem bram_fifo_no_underflow {dw aw stages : Nat} (_haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₁ s₂ : BramFifoState dw aw stages) (rinc : Bool)
    (hstep : BramFifoStep hst s₁ (.dstTick, false, 0#dw, rinc) s₂)
    (he_out : s₁.rempty = true) (he_bram : s₁.fifo.rEmpty = true) :
    s₂.fifo.rBin = s₁.fifo.rBin ∧ s₂.rLogOut = s₁.rLogOut ∧ s₂.outValid = false := by
  have hov : s₁.outValid = false := by cases h : s₁.outValid <;> simp_all [BramFifoState.rempty]
  cases hstep with
  | rTick =>
    simp [bramReadUpdate, fifoReadUpdate, he_bram, hov]

/-- Almost-Full & Almost-Empty Soundness Theorems:
    - If true BRAM occupancy ≥ `afullThresh` (with `< 2^(aw+1)` capacity), `walmostFull = true`.
    - If `inFlight.length > aemptyThresh` when synchronized and bounded, `ralmostEmpty` matches
      the conservative `rlevel` threshold check cleanly. -/
theorem bram_fifo_walmost_full_sound {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2) (afullThresh : Nat)
    (s : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s)
    (hocc : afullThresh ≤ s.fifo.fifoContents.length) :
    s.walmostFull hst afullThresh = true := by
  have hup := bram_fifo_wlevel_conservative_upper_bound haw hst s hinv
  unfold BramFifoState.walmostFull
  have hdec : decide (afullThresh ≤ (s.wlevel hst).toNat) = true := decide_eq_true (by omega)
  simp [hdec]

theorem bram_fifo_ralmost_empty_sound {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2) (aemptyThresh : Nat)
    (s : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s)
    (hne : s.rempty = false) (hrl : aemptyThresh < (s.rlevel hst).toNat) :
    s.ralmostEmpty hst aemptyThresh = false ∧ aemptyThresh < s.inFlight.length := by
  have hlo := bram_fifo_rlevel_conservative_lower_bound haw hst s hinv
  unfold BramFifoState.ralmostEmpty
  have hdec : decide ((s.rlevel hst).toNat ≤ aemptyThresh) = false := decide_eq_false (by omega)
  exact ⟨by simp [hne, hdec], by omega⟩

/-- Coordinated Reset & Asymmetric Release Safety Theorem (`COORD_RST = 1`):
    unilateral reset assertion resets both write & read sides (including `outValid = false`),
    and asymmetric write-first / read-first release preserves `BramFifoInv`. -/
theorem bram_fifo_asymmetric_reset_release_safe {dw aw stages : Nat}
    (haw : 1 ≤ aw) (hst : stages ≥ 2)
    (s₀ s₁ s₂ : BramFifoState dw aw stages) (hinv : BramFifoInv haw hst s₀)
    (h_rst : BramFifoStep hst s₀ (.asyncResetSrc, false, 0#dw, false) s₁)
    (h_rrst : s₁.fifo.rRstN = false)
    (h_s0 : s₁.fifo.wBin = 0 ∧ s₁.fifo.rBin = 0)
    (h_rel_w : BramFifoStep hst s₁ (.asyncResetSrc, true, 0#dw, false) s₂) :
    BramFifoInv haw hst s₁ ∧ BramFifoInv haw hst s₂ ∧ s₁.outValid = false := by
  have hi1 := bram_fifo_inv_preserved haw hst s₀ s₁ _ hinv h_rst
  have hi2 := bram_fifo_inv_preserved haw hst s₁ s₂ _ hi1 h_rel_w
  cases h_rst with
  | rstBoth => exact ⟨hi1, hi2, rfl⟩
  | coordinatedReset _ rRst' _ =>
    have hr : rRst' = false := h_rrst
    exact ⟨hi1, hi2, by simp [hr]⟩

end CDCForge
