/-
  CDCForge.SkidBuffer — Dual-Clock AXI-Stream Ping-Pong Skid Buffer Formal Proofs (Tier 3).

  Covers `rtl/cdcforge_skid_buffer.sv` and `contracts/cdcforge_skid_buffer.vfc`
  for ALL data widths `dw` and ALL synchronizer depths `stages >= 2`.

  Composes directly with `CDCForge.AsyncFifo` (`aw = 1`, depth = 2 ping-pong RAM)
  plus a registered downstream AXI-Stream output slice (`mValid`, `mData`), giving:
  - Total 3-entry queue refinement (`sLog = mLog ++ slice ++ fifoContents`)
  - AXI-Stream downstream stability (`mValid && !mReady -> mValid' = true /\ mData' = mData`)
  - Dual-port 2-slot collision freedom (`no_rw_slot_collision`)
  - Bounded occupancy (`<= 3` in-flight items) and forward progress

  Zero Mathlib, zero `sorry`, pure-kernel axioms only.
-/
import CDCForge.AsyncFifo

namespace CDCForge

structure SkidBufferState (dw stages : Nat) where
  fifo : AsyncFifoState dw 1 stages
  mValid : Bool
  mData : BitVec dw
  mLog : List (BitVec dw)

def SkidBufferState.sReady {dw stages : Nat} (s : SkidBufferState dw stages) : Bool :=
  !s.fifo.wFull

def SkidBufferState.inFlight {dw stages : Nat} (s : SkidBufferState dw stages) : List (BitVec dw) :=
  s.fifo.fifoContents ++ (if s.mValid then [s.mData] else [])

def SkidBufferState.init (dw stages : Nat) (initMem : Nat → BitVec dw)
    (sRst mRst : Bool) : SkidBufferState dw stages :=
  { fifo := AsyncFifoState.init dw 1 stages initMem sRst mRst
  , mValid := false
  , mData := 0#dw
  , mLog := [] }

def skidSrcUpdate {dw stages : Nat} (hst : stages ≥ 2)
    (s : SkidBufferState dw stages) (sValid : Bool) (sData : BitVec dw)
    (qr0 : BitVec 2) : SkidBufferState dw stages :=
  { s with fifo := fifoWriteUpdate hst s.fifo sValid sData qr0 }

def skidDstUpdate {dw stages : Nat} (hst : stages ≥ 2)
    (s : SkidBufferState dw stages) (mReady : Bool)
    (qw0 : BitVec 2) : SkidBufferState dw stages :=
  let popRinc := !s.mValid || mReady
  let doRetire := s.mValid && mReady
  let doPop := !s.fifo.rEmpty && popRinc
  let nextFifo := fifoReadUpdate hst s.fifo popRinc qw0
  let nextMValid := if popRinc then !s.fifo.rEmpty else s.mValid
  let nextMData := if doPop then s.fifo.rdata else s.mData
  let nextMLog := if doRetire then s.mLog ++ [s.mData] else s.mLog
  { fifo := nextFifo
  , mValid := nextMValid
  , mData := nextMData
  , mLog := nextMLog }

def skidBothUpdate {dw stages : Nat} (hst : stages ≥ 2)
    (s : SkidBufferState dw stages) (sValid : Bool) (sData : BitVec dw) (mReady : Bool)
    (qw0 qr0 : BitVec 2) : SkidBufferState dw stages :=
  let popRinc := !s.mValid || mReady
  let doRetire := s.mValid && mReady
  let doPop := !s.fifo.rEmpty && popRinc
  let nextFifo := fifoBothUpdate hst s.fifo sValid sData popRinc qw0 qr0
  let nextMValid := if popRinc then !s.fifo.rEmpty else s.mValid
  let nextMData := if doPop then s.fifo.rdata else s.mData
  let nextMLog := if doRetire then s.mLog ++ [s.mData] else s.mLog
  { fifo := nextFifo
  , mValid := nextMValid
  , mData := nextMData
  , mLog := nextMLog }

inductive SkidBufferStep {dw stages : Nat} (hst : stages ≥ 2) :
    SkidBufferState dw stages → (ClockEvent × Bool × BitVec dw × Bool) →
    SkidBufferState dw stages → Prop where
  | srcTick (s : SkidBufferState dw stages) (sValid : Bool) (sData : BitVec dw) (qr0 : BitVec 2)
      (h_rst : s.fifo.wRstN = true)
      (h_meta : s.fifo.r2wWire.sampleWindow qr0)
      (h_skew : (sValid && !s.fifo.wFull) = true → s.fifo.w2rWire.pendingOld = none) :
      SkidBufferStep hst s (.srcTick, sValid, sData, false) (skidSrcUpdate hst s sValid sData qr0)
  | dstTick (s : SkidBufferState dw stages) (mReady : Bool) (qw0 : BitVec 2)
      (h_rst : s.fifo.rRstN = true)
      (h_meta : s.fifo.w2rWire.sampleWindow qw0)
      (h_skew : ((!s.mValid || mReady) && !s.fifo.rEmpty) = true → s.fifo.r2wWire.pendingOld = none) :
      SkidBufferStep hst s (.dstTick, false, 0#dw, mReady) (skidDstUpdate hst s mReady qw0)
  | bothTick (s : SkidBufferState dw stages) (sValid : Bool) (sData : BitVec dw) (mReady : Bool)
      (qw0 qr0 : BitVec 2)
      (h_wrst : s.fifo.wRstN = true) (h_rrst : s.fifo.rRstN = true)
      (h_wmeta : s.fifo.w2rWire.sampleWindow qw0)
      (h_rmeta : s.fifo.r2wWire.sampleWindow qr0) :
      SkidBufferStep hst s (.bothTick, sValid, sData, mReady)
        (skidBothUpdate hst s sValid sData mReady qw0 qr0)
  | coordinatedReset (s : SkidBufferState dw stages) (sRst' mRst' : Bool)
      (h_coord : sRst' = false ∨ mRst' = false → sRst' = false ∧ mRst' = false) :
      SkidBufferStep hst s (.asyncResetSrc, false, 0#dw, false)
        { fifo :=
            { s.fifo with
              wRstN := sRst'
              rRstN := mRst'
              wBin := if sRst' then s.fifo.wBin else 0
              rBin := if mRst' then s.fifo.rBin else 0
              wFull := if sRst' then s.fifo.wFull else true
              rEmpty := if mRst' then s.fifo.rEmpty else true
              w2rWire := if sRst' then s.fifo.w2rWire else CdcWire.init (binToGray 0#2)
              r2wWire := if mRst' then s.fifo.r2wWire else CdcWire.init (binToGray 0#2)
              w2rSync := if sRst' then s.fifo.w2rSync else (fun _ => binToGray 0#2)
              r2wSync := if mRst' then s.fifo.r2wSync else (fun _ => binToGray 0#2)
              w2rCnt := if sRst' then s.fifo.w2rCnt else (fun _ => 0)
              r2wCnt := if mRst' then s.fifo.r2wCnt else (fun _ => 0)
              wLog := if sRst' then s.fifo.wLog else []
              rLog := if mRst' then s.fifo.rLog else [] }
        , mValid := if mRst' then s.mValid else false
        , mData := if mRst' then s.mData else 0#dw
        , mLog := if mRst' then s.mLog else [] }
  | asyncReleaseSrc (s : SkidBufferState dw stages)
      (h_quiet : s.fifo.wBin = 0 ∧ s.fifo.rBin = 0) :
      SkidBufferStep hst s (.asyncResetSrc, true, 0#dw, false)
        { s with fifo := { s.fifo with wRstN := true } }
  | asyncReleaseDst (s : SkidBufferState dw stages)
      (h_quiet : s.fifo.wBin = 0 ∧ s.fifo.rBin = 0) :
      SkidBufferStep hst s (.asyncResetDst, false, 0#dw, true)
        { s with fifo := { s.fifo with rRstN := true } }

structure SkidInv {dw stages : Nat} (hst : stages ≥ 2) (s : SkidBufferState dw stages) : Prop where
  fifo_inv : AsyncFifoInv (aw := 1) (by omega) hst s.fifo
  slice_eq : s.fifo.rLog = s.mLog ++ (if s.mValid then [s.mData] else [])
  mrst : s.fifo.rRstN = false → s.mValid = false ∧ s.mLog = []

theorem skid_inv_init (dw stages : Nat) (hst : stages ≥ 2)
    (initMem : Nat → BitVec dw) (sRst mRst : Bool) :
    SkidInv hst (SkidBufferState.init dw stages initMem sRst mRst) :=
  { fifo_inv := async_fifo_inv_init dw 1 stages (by omega) hst initMem sRst mRst
  , slice_eq := rfl
  , mrst := fun _ => ⟨rfl, rfl⟩ }

private theorem slice_eq_after_dst {dw stages : Nat}
    (s : SkidBufferState dw stages) (mReady : Bool)
    (h_slice : s.fifo.rLog = s.mLog ++ (if s.mValid then [s.mData] else [])) :
    (if (!s.mValid || mReady) && !s.fifo.rEmpty then s.fifo.rLog ++ [s.fifo.rdata] else s.fifo.rLog) =
      (if s.mValid && mReady then s.mLog ++ [s.mData] else s.mLog) ++
        (if (if !s.mValid || mReady then !s.fifo.rEmpty else s.mValid) then
          [if !s.fifo.rEmpty && (!s.mValid || mReady) then s.fifo.rdata else s.mData]
        else []) := by
  cases hm : s.mValid <;> cases hr : mReady <;> cases he : s.fifo.rEmpty <;> simp_all

theorem skid_inv_preserved {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SkidBufferState dw stages) (ev : ClockEvent × Bool × BitVec dw × Bool)
    (hinv : SkidInv hst s₁) (hstep : SkidBufferStep hst s₁ ev s₂) :
    SkidInv hst s₂ := by
  cases hstep with
  | srcTick sValid sData qr0 h_rst h_meta h_skew =>
    have hf : AsyncFifoInv (by omega) hst (fifoWriteUpdate hst s₁.fifo sValid sData qr0) :=
      async_fifo_inv_preserved (by omega) hst s₁.fifo _ (.srcTick, sValid, sData, false)
        hinv.fifo_inv (.srcTick s₁.fifo sValid sData qr0 h_rst h_meta h_skew)
    exact
      { fifo_inv := hf
      , slice_eq := hinv.slice_eq
      , mrst := hinv.mrst }
  | dstTick mReady qw0 h_rst h_meta h_skew =>
    have hf : AsyncFifoInv (by omega) hst (fifoReadUpdate hst s₁.fifo (!s₁.mValid || mReady) qw0) :=
      async_fifo_inv_preserved (by omega) hst s₁.fifo _ (.dstTick, false, 0#dw, !s₁.mValid || mReady)
        hinv.fifo_inv (.dstTick s₁.fifo (!s₁.mValid || mReady) qw0 h_rst h_meta h_skew)
    exact
      { fifo_inv := hf
      , slice_eq := by
          dsimp [skidDstUpdate, fifoReadUpdate]
          exact slice_eq_after_dst s₁ mReady hinv.slice_eq
      , mrst := fun h0 => by
          dsimp [skidDstUpdate, fifoReadUpdate] at h0
          rw [h_rst] at h0
          cases h0 }
  | bothTick sValid sData mReady qw0 qr0 h_wrst h_rrst h_wmeta h_rmeta =>
    have hf : AsyncFifoInv (by omega) hst
        (fifoBothUpdate hst s₁.fifo sValid sData (!s₁.mValid || mReady) qw0 qr0) :=
      async_fifo_inv_preserved (by omega) hst s₁.fifo _ (.bothTick, sValid, sData, !s₁.mValid || mReady)
        hinv.fifo_inv (.bothTick s₁.fifo sValid sData (!s₁.mValid || mReady) qw0 qr0
          h_wrst h_rrst h_wmeta h_rmeta)
    exact
      { fifo_inv := hf
      , slice_eq := by
          dsimp [skidBothUpdate, fifoBothUpdate]
          exact slice_eq_after_dst s₁ mReady hinv.slice_eq
      , mrst := fun h0 => by
          dsimp [skidBothUpdate, fifoBothUpdate] at h0
          rw [h_rrst] at h0
          cases h0 }
  | coordinatedReset sRst' mRst' h_coord =>
    have hf :=
      async_fifo_inv_preserved (aw := 1) (by omega) hst s₁.fifo _ (.asyncResetSrc, false, 0#dw, false)
        hinv.fifo_inv (.coordinatedReset s₁.fifo sRst' mRst' h_coord)
    by_cases hneg : sRst' = false ∨ mRst' = false
    · rcases h_coord hneg with ⟨hw0, hr0⟩
      subst hw0; subst hr0
      exact
        { fifo_inv := hf
        , slice_eq := by simp
        , mrst := fun _ => ⟨rfl, rfl⟩ }
    · have hw1 : sRst' = true := by cases sRst' <;> simp_all
      have hr1 : mRst' = true := by cases mRst' <;> simp_all
      subst hw1; subst hr1
      exact
        { fifo_inv := hf
        , slice_eq := hinv.slice_eq
        , mrst := fun h0 => by cases h0 }
  | asyncReleaseSrc h_quiet =>
    have hf : AsyncFifoInv (by omega) hst { s₁.fifo with wRstN := true } :=
      async_fifo_inv_preserved (by omega) hst s₁.fifo _ (.asyncResetSrc, true, 0#dw, false)
        hinv.fifo_inv (.asyncReleaseSrc s₁.fifo h_quiet)
    exact { fifo_inv := hf, slice_eq := hinv.slice_eq, mrst := hinv.mrst }
  | asyncReleaseDst h_quiet =>
    have hf : AsyncFifoInv (by omega) hst { s₁.fifo with rRstN := true } :=
      async_fifo_inv_preserved (by omega) hst s₁.fifo _ (.asyncResetDst, false, 0#dw, true)
        hinv.fifo_inv (.asyncReleaseDst s₁.fifo h_quiet)
    exact
      { fifo_inv := hf
      , slice_eq := hinv.slice_eq
      , mrst := fun h0 => by cases h0 }

/-! ### AXI-Stream Stability, Collision Freedom, 3-Entry Queue Refinement & Liveness -/

/-- AXI-Stream stability: if `mValid = true` and `mReady = false`, `mValid` stays `true`
    and `mData` remains constant on any destination-domain tick. -/
theorem skid_axi_stream_stability {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SkidBufferState dw stages) (mReady : Bool) (qw0 : BitVec 2)
    (hv : s₁.mValid = true) (hnot : mReady = false)
    (hstep : s₂ = skidDstUpdate hst s₁ mReady qw0) :
    s₂.mValid = true ∧ s₂.mData = s₁.mData := by
  subst hstep
  simp [skidDstUpdate, hv, hnot]

/-- Internal 2-slot ping-pong RAM collision freedom whenever `!wFull && !rEmpty`. -/
theorem skid_no_slot_collision {dw stages : Nat} (hst : stages ≥ 2)
    (s : SkidBufferState dw stages) (hinv : SkidInv hst s)
    (hnf : s.fifo.wFull = false) (hne : s.fifo.rEmpty = false) :
    s.fifo.wAddr ≠ s.fifo.rAddr :=
  no_rw_slot_collision s.fifo hinv.fifo_inv hnf hne

/-- End-to-end 3-entry queue refinement (`s.fifo.wLog = s.mLog ++ (slice ++ fifoContents)`),
    with total buffered occupancy at most 3 items (`1` in slice + `<= 2` in ping-pong FIFO). -/
theorem skid_queue_refinement {dw stages : Nat} (hst : stages ≥ 2)
    (initMem : Nat → BitVec dw) (sRst mRst : Bool)
    (s : SkidBufferState dw stages)
    (hreach : Reachable (SkidBufferStep hst) (SkidBufferState.init dw stages initMem sRst mRst) s) :
    s.fifo.wLog = s.mLog ++ ((if s.mValid then [s.mData] else []) ++ s.fifo.fifoContents) ∧
    (if s.mValid then 1 else 0) + s.fifo.fifoContents.length ≤ 3 := by
  have hinv := reachable_ind (skid_inv_init dw stages hst initMem sRst mRst)
    (fun _ _ _ h1 hs => skid_inv_preserved hst _ _ _ h1 hs) hreach
  have hocc := occupancy_bounded s.fifo hinv.fifo_inv
  have hstream : s.fifo.wLog = s.mLog ++ ((if s.mValid then [s.mData] else []) ++ s.fifo.fifoContents) := by
    rw [hinv.fifo_inv.stream_eq, hinv.slice_eq, List.append_assoc]
  have hlen : s.fifo.fifoContents.length = s.fifo.wBin - s.fifo.rBin := by
    simp [AsyncFifoState.fifoContents]
  have hslice_le : (if s.mValid then 1 else 0) ≤ 1 := by
    cases s.mValid <;> simp
  refine ⟨hstream, by omega⟩

/-- Forward progress: once an item sits at the FIFO read output (`!rEmpty`) and the slice is empty
    (`!mValid`), a single `dstTick` loads `mValid := true` (`mData := fifo.rdata`). -/
theorem skid_dst_capture_progress {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SkidBufferState dw stages) (mReady : Bool) (qw0 : BitVec 2)
    (h_empty_slice : s₁.mValid = false)
    (h_fifo_nonempty : s₁.fifo.rEmpty = false)
    (hstep : s₂ = skidDstUpdate hst s₁ mReady qw0) :
    s₂.mValid = true ∧ s₂.mData = s₁.fifo.rdata := by
  subst hstep
  simp [skidDstUpdate, h_empty_slice, h_fifo_nonempty]

/-- Forward progress: once the slice holds data (`mValid = true`) and downstream is ready (`mReady = true`),
    a single `dstTick` retires `s₁.mData` onto `mLog`. -/
theorem skid_dst_retire_progress {dw stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : SkidBufferState dw stages) (qw0 : BitVec 2)
    (hv : s₁.mValid = true)
    (hstep : s₂ = skidDstUpdate hst s₁ true qw0) :
    s₂.mLog = s₁.mLog ++ [s₁.mData] := by
  subst hstep
  simp [skidDstUpdate, hv]

end CDCForge
