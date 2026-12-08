/-
  CDCForge — Formal Verification Library in Pure-Kernel Lean 4.

  Covers all 17 RTL primitives across 17 library proof modules in `rtl/*.sv`
  (plus `CDCForge.RtlBridge` and `CDCForge.Audit`):
  - `CDCForge.Transition`: Labeled transition systems, clock interleaving, metastable sampling
  - `CDCForge.Gray`: Universal Gray code bijectivity, adjacency, Cummings full-mask, `cdcforge_gray_sync`
  - `CDCForge.SyncFF`: `cdcforge_sync_ff` (`STAGES >= 2`, async reset, bounded capture latency)
  - `CDCForge.ResetSync`: `cdcforge_reset_sync` (immediate assert, glitch-free recovery, `STAGES + 1` release)
  - `CDCForge.DualResetSync`: `cdcforge_dual_reset_sync` (coordinated dual-domain reset & busy release gate)
  - `CDCForge.PulseSync`: `cdcforge_pulse_sync` (toggle conservation, no spurious pulses, liveness)
  - `CDCForge.McpReg`: `cdcforge_mcp_reg` (closed-loop capture quiescence, valid-data match, liveness)
  - `CDCForge.BusMailbox`: `cdcforge_bus_mailbox` (1-entry AXI-Stream backpressure, stability, refinement)
  - `CDCForge.AsyncFifo`: `cdcforge_async_fifo` (universal `aw >= 1`, no overflow/underflow/collision, FIFO refinement)
  - `CDCForge.SkidBuffer`: `cdcforge_skid_buffer` (2-slot ping-pong + slice, 3-entry refinement, AXI stability)
  - `CDCForge.EdgeSync`: `cdcforge_edge_sync` (synchronized edge detection, disjoint pulses, single-cycle duration)
  - `CDCForge.ClkMux`: `cdcforge_clk_mux` (break-before-make glitch-free 2:1 clock mux, unilateral reset safety)
  - `CDCForge.PulseAccum`: `cdcforge_pulse_accum` (zero-backpressure burst conservation & drain liveness)
  - `CDCForge.SnapshotSync`: `cdcforge_snapshot_sync` (atomic telemetry snapshot, coordinated reset safety)
  - `CDCForge.ReqResp`: `cdcforge_req_resp` (bidirectional hold quiescence, integrity, watchdog safety)
  - `CDCForge.BramFifo`: `cdcforge_bram_fifo` (sync-read BRAM + FWFT, conservative levels, overflow/underflow)
  - `CDCForge.ProtocolBridges`: `cdcforge_axis_cdc` & `cdcforge_axil_cdc` (AXI4-Stream/AXI4-Lite FSM refinement)
-/
import CDCForge.Transition
import CDCForge.Gray
import CDCForge.SyncFF
import CDCForge.ResetSync
import CDCForge.DualResetSync
import CDCForge.PulseSync
import CDCForge.McpReg
import CDCForge.BusMailbox
import CDCForge.AsyncFifo
import CDCForge.SkidBuffer
import CDCForge.EdgeSync
import CDCForge.ClkMux
import CDCForge.PulseAccum
import CDCForge.SnapshotSync
import CDCForge.ReqResp
import CDCForge.BramFifo
import CDCForge.ProtocolBridges
