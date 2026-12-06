/-
  CDCForge — Formal Verification Library in Pure-Kernel Lean 4.

  Covers all 8 Clock-Domain Crossing & AXI-Stream primitives in `rtl/*.sv`:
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
