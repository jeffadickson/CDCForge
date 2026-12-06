# CDCForge — VeloFormal-Proved Clock Domain Crossing (CDC) Library

**CDCForge** is a flagship, formally verified SystemVerilog CDC IP library proved end-to-end with **VeloFormal** (pure-Rust `slang-rs` frontend, non-invasive `.vfc` contracts, Cameo.Formal round-trip verification, Questa-class structural CDC/RDC analysis, 4-gate Anti-Cheating Trust Audit, and SLEC vendor equivalence).

## Theoretical & Engineering Foundations

Every CDCForge primitive directly implements the rules from:
- **Clifford E. Cummings**, *"Clock Domain Crossing (CDC) Design & Verification Techniques Using SystemVerilog"* (SNUG Boston 2008)
- **Clifford E. Cummings**, *"Simulation and Synthesis Techniques for Asynchronous FIFO Design"* (SNUG San Jose 2002)
- **AMD / Xilinx**: UG901 (Synthesis), UG903 (Constraints), UG912 (`ASYNC_REG`), UG949 (UltraFast Methodology)
- **Microchip / Actel / Microsemi**: Libero SoC / Synplify Pro / SmartTime (PolarFire, SmartFusion2, IGLOO2, RTG4)
- **Lattice Semiconductor**: Radiant / Diamond LSE & Synplify Pro (CrossLink-NX, ECP5, MachXO3, iCE40)
- **Gowin Semiconductor**: GowinSynthesis SUG100 / UG286 (GW1N, GW2A, GW5A)

## Library Modules (`rtl/`)

| Module | Function | Cummings Reference | Formal Proof Coverage |
| :--- | :--- | :--- | :--- |
| `cdcforge_sync_ff.sv` | N-stage (`STAGES >= 2`) bit/vector synchronizer with FPGA vendor attributes | SNUG 2008 §4.1 | `STAGES=2` &amp; `STAGES=4` proofs ([`contracts/cdcforge_sync_ff.vfc`](contracts/cdcforge_sync_ff.vfc), [`cdcforge_sync_ff_4s.vfc`](contracts/cdcforge_sync_ff_4s.vfc)), non-vacuity, 6-way vendor SLEC (`STAGES=2,3,4`) |
| `cdcforge_reset_sync.sv` | Async-assert, sync-deassert reset bridge | SNUG 2003 / 2008 | Clean deassertion latency, RDC-safe release, non-vacuity |
| `cdcforge_dual_reset_sync.sv` | Coordinated dual-domain reset bridge &amp; cross-domain release handshake | SNUG 2008 + XPM-style | Unilateral-assert resets both sides, busy release gate (`DualResetSync.lean` + `.vfc`) |
| `cdcforge_pulse_sync.sv` | Closed-loop toggle pulse synchronizer (`COORD_RST` 0/1) | SNUG 2008 §5.2 | Busy XOR invariant, no spurious toggle, zero drop, structural CDC clean |
| `cdcforge_gray_sync.sv` | Registered Gray-code counter synchronizer (`COORD_RST` 0/1) | SNUG 2002 / 2008 §5.5 | Registered Gray encoding, Hamming distance ≤ 1, bijective decode, structural CDC clean |
| `cdcforge_mcp_reg.sv` | Closed-loop Multi-Cycle Path register synchronizer (`COORD_RST` 0/1) | SNUG 2008 §5.6 | Payload stability, capture integrity + unilateral-reset-safe `COORD_RST=1` (`cdcforge_mcp_reg_coord.vfc`) |
| `cdcforge_async_fifo.sv` | Dual-clock async FIFO (`COORD_RST` 0/1, Gray ptrs + dual-port RAM) | SNUG 2002 Style #1 | Gray pointer encoding &amp; adjacency, no overflow/underflow, `COORD_RST=1` unilateral-reset contract |
| `cdcforge_bus_mailbox.sv` | Backpressured ready/valid CDC bus mailbox (`COORD_RST` 0/1) | SNUG 2008 §5.6 + AXI-Stream | Valid/ready stability under backpressure, held payload stability, handshake safety |
| `cdcforge_skid_buffer.sv` | 2-entry registered ping-pong Gray CDC skid buffer (`COORD_RST` 0/1) | SNUG 2002 (AW=1) + Skid | 2-bit Gray adjacency, zero-BRAM registered outputs, valid/ready stability, structural CDC clean |
| `cdcforge_edge_sync.sv` | Multi-bit registered rising / falling / any-edge CDC detector | SNUG 2008 §4.1 | `PROVED (PDR)`, 4/4 non-vacuous, 2/2 covers; bitwise `rise_pulse` / `fall_pulse` exclusion |
| `cdcforge_clk_mux.sv` | Glitch-free break-before-make dual-clock multiplexer with `switch_busy` | SNUG 2008 + N-FF BBM | Mutual exclusion `!(en_a_neg && en_b_neg)`, reset-safe gating, safe switching guard |
| `cdcforge_pulse_accum.sv` | Zero-backpressure back-to-back pulse / credit accumulator (`COORD_RST` 0/1) | SNUG 2008 §5.2 + Gray | Exact pulse/credit conservation, zero spurious drain, drain liveness |
| `cdcforge_snapshot_sync.sv` | Autonomous continuous closed-loop telemetry snapshot synchronizer (`COORD_RST` 0/1) | SNUG 2008 §5.6 | `PROVED (k=1)`, monotonic `dst_valid` latch, zero bitwise tearing across updates |
| `cdcforge_req_resp.sv` | Bidirectional 4-phase request/response CSR bridge with optional `TIMEOUT_W` (`COORD_RST` 0/1) | SNUG 2008 §5.6 + Handshake | Forward/return quiescence, at-most-1 in-flight conservation, watchdog preservation |
| `cdcforge_bram_fifo.sv` | True sync-read Block RAM FWFT async FIFO with `wlevel`/`rlevel` &amp; almost flags (`COORD_RST` 0/1) | SNUG 2002 + BRAM FWFT | Lossless FWFT queue refinement, conservative `wlevel` / `rlevel` occupancy bounds |
| `cdcforge_axis_cdc.sv` | AXI4-Stream `{TDATA, TKEEP, TLAST, TUSER}` CDC bridge (`USE_SKID=1` or `BRAM_FIFO=0`) | AMBA AXI4-Stream + SNUG 2002 | `PROVED (k=1)`, strict TVALID/sideband stability under backpressure, lossless metadata |
| `cdcforge_axil_cdc.sv` | AXI4-Lite Master/Slave read/write CDC transaction bridge (`TIMEOUT_W`, `COORD_RST` 0/1) | AMBA AXI4-Lite + `req_resp` | `PROVED (k=1)`, `BRESP`/`RDATA`/`RRESP` integrity, serialized AW+W→B &amp; AR→R refinement |
| `cdcforge_vendor_wrappers.sv` | Drop-in `XILINX` / `ACTEL` / `RTG4` / `RTAX` / `LATTICE` / `GOWIN` wrappers | Vendor App Notes | 6-way SLEC bit-exact equivalence (`GENERIC == XILINX == ACTEL == RTG4 == RTAX == LATTICE == GOWIN`) |
| `cdcforge_buggy_cdc.sv` | Deliberately buggy CDC reference (negative test) | Anti-patterns | Caught by `veloformal cdc` (`multi_bit_cdc` + `GRAY FAIL`) |

## FPGA Family Support Matrix (`VENDOR` parameter & `constraints/`)

See [`docs/FPGA_SYNCHRONIZER_DIRECTIVES.md`](docs/FPGA_SYNCHRONIZER_DIRECTIVES.md) for the complete cross-vendor research matrix on **forcing dual/triple-FF synchronizer stages adjacent** (native `ASYNC_REG` vs tight inter-stage `set_max_delay` + physical placement directives).

| `VENDOR` | Target FPGA Families | Embedded RTL Synthesis Attributes | Adjacent-FF Placement Strategy | Constraint Template |
| :--- | :--- | :--- | :--- | :--- |
| `"XILINX"` | AMD/Xilinx 7-Series, UltraScale(+), Versal | `ASYNC_REG="TRUE"`, `SHREG_EXTRACT="NO"`, `DONT_TOUCH="TRUE"` | **Native** (`ASYNC_REG` packs into same SLICE) | `constraints/xilinx_vivado.xdc` |
| `"ACTEL"` | Microchip/Actel PolarFire, SmartFusion2, IGLOO2 | `syn_preserve=1`, `syn_keep=1`, `syn_srlstyle="registers"` | **Timing-driven** (`set_max_delay 1.5 ns` on `[0]->[1]` + optional PDC region) | `constraints/actel_microchip_libero.sdc` |
| `"RTG4"` | Microchip/Microsemi **RTG4** (Rad-Tolerant, silicon TMR SLE) | `syn_preserve=1`, `syn_keep=1`, `syn_srlstyle="registers"` (`STAGES=3` recommended) | **Timing-driven** (`set_max_delay 1.5 ns` on `[0]->[1]` & `[1]->[2]` + PDC) | `constraints/microsemi_rtg4_libero.sdc` |
| `"RTAX"` | Microsemi/Actel **RTAX-S/SL** (Rad-Hard antifuse, silicon R-cell TMR) | `syn_preserve=1`, `syn_keep=1`, `syn_radhardlevel="none"` | **Timing-driven** (`set_max_delay 2.0 ns` on R-cell `[0]->[1]`; no soft-TMR voter split) | `constraints/microsemi_rtax_designer.sdc` |
| `"LATTICE"` | Lattice CrossLink-NX, Certus-NX, ECP5, MachXO3, iCE40 | `syn_preserve=1`, `syn_keep=1`, `NOMERGE="TRUE"` | **Timing-driven** (`set_max_delay 1.5 ns` + optional `UGROUP`) | `constraints/lattice_radiant.ldc` |
| `"GOWIN"` | Gowin GW1N, GW2A, GW5A | `syn_preserve=1`, `syn_keep=1`, `syn_ramstyle="distributed_ram"` | **Timing-driven** (`set_max_delay 1.5 ns` + optional `.cst` `INS_LOC`) | `constraints/gowin_eda.sdc` |
| `"GENERIC"` | ASIC / Portable RTL | Clean behavioral SystemVerilog | Tool-specific | — |

## Hardware Self-Checking Demo: Sipeed Tang 20K (`boards/sipeed_tang20k/`)

`boards/sipeed_tang20k/` exercises **all 8 CDCForge primitives** simultaneously in a closed-loop multi-clock hardware self-test targeting the **Sipeed Tang Nano 20K** (`GW2AR-LV18QN88C8/I7`) and **Tang Primer 20K** (`GW2A-LV18PG256C8/I7`):

- **3 Asynchronous/Coprime Clock Domains** generated from the 27 MHz oscillator via two Gowin `rPLL` instances:
  - `clk_a` (27.000 MHz) → `cdcforge_mcp_reg` → `clk_b` (37.125 MHz, 11:8 coprime) → `cdcforge_async_fifo` → `clk_c` (59.400 MHz, 11:5 coprime) → `cdcforge_bus_mailbox` → `clk_b` → `cdcforge_skid_buffer` → `clk_a`
  - Plus `cdcforge_reset_sync` (×3), `cdcforge_sync_ff`, `cdcforge_pulse_sync`, and `cdcforge_gray_sync` running concurrently.
- **Self-Checking & Error-Free Counter**: Deterministic 16-bit maximal-length LFSR generator & mirror checker with a **48-bit `pass_count`** error-free iteration counter, `error_sticky`, and `error_count` wired to the 6 onboard LEDs.
- **Formally Proved**: [`cdcforge_tang20k_selftest.vfc`](boards/sipeed_tang20k/cdcforge_tang20k_selftest.vfc) proved unbounded by VeloFormal PDR.

## StrictDoc Requirements Traceability (`requirements/cdcforge_hrs.sdoc`)

Formal DO-254 / ECSS-style hardware requirements with bidirectional traceability to RTL, `.vfc` contracts, and vendor constraint files live in [`requirements/cdcforge_hrs.sdoc`](requirements/cdcforge_hrs.sdoc) (configured via [`strictdoc.toml`](strictdoc.toml)).

## Interactive HTML Deep Dives (`docs/`)

Open [`docs/cdcforge_library_and_formal_deep_dive.html`](docs/cdcforge_library_and_formal_deep_dive.html) in any browser (zero external dependencies) for:
- **Dual-Formal Architecture**: End-to-end walkthrough of how VeloFormal (PDR/SLEC/CDC) and Pure-Kernel Lean 4 + `vf-lean` verify the exact same RTL.
- **All 8 Primitives + `Transition.lean` Diagrammed**: Custom inline SVG schematics, SystemVerilog usage, `.vfc`/`.cameo` contracts, and verified Lean 4 theorem signatures.

Open [`docs/metastability_and_cdc_deep_dive.html`](docs/metastability_and_cdc_deep_dive.html) in any browser for:
- **Metastability Physics**: Bistable CMOS latch saddle point, aperture window $W$, exponential decay $\tau$, and failure modes (including space-flight soft-TMR voter split).
- **Interactive FPGA MTBF vs. Inter-Stage Delay Calculator**: Live $\log_{10}(\text{MTBF})$ vs. $t_{\text{route}}$ plot comparing **Xilinx UltraScale+**, **Xilinx 7-Series**, **Lattice CrossLink-NX**, **Gowin GW2A (Tang 20K)**, **Microsemi RTG4 (TMR SLE spotlight)**, and **Microsemi RTAX-S/SL**.
- **Schematics & Usage Guide**: Inline SVG block diagrams, instantiation snippets, and formal proof coverage for all 8 CDCForge primitives + the 3-clock Sipeed Tang 20K loopback ring.

## Quick Verification Commands (with [VeloFormal](https://github.com/jeffadickson/VeloFormal))

```bash
# 1. Prove any CDCForge contract with vacuity checking
veloformal contract rtl/cdcforge_sync_ff.sv rtl/cdcforge_async_fifo.sv \
    --spec contracts/cdcforge_async_fifo.vfc \
    --top cdcforge_async_fifo --vacuity

# 2. Structural CDC analysis (clean on CDCForge, catches bugs on rtl/cdcforge_buggy_cdc.sv)
veloformal cdc rtl/cdcforge_sync_ff.sv rtl/cdcforge_skid_buffer.sv \
    --top cdcforge_skid_buffer

# 3. 4-Gate Anti-Cheating Trust Audit
veloformal audit rtl/cdcforge_sync_ff.sv rtl/cdcforge_gray_sync.sv \
    --spec contracts/cdcforge_gray_sync.vfc \
    --top cdcforge_gray_sync --format json

# 4. 6-Way Vendor SLEC Equivalence (2-stage XILINX/ACTEL/LATTICE/GOWIN + 3-stage RTG4/RTAX)
veloformal equiv \
    --gold rtl/cdcforge_sync_ff.sv --gold rtl/cdcforge_vendor_wrappers.sv --gold-top cdcforge_sync_generic_3s \
    --gate rtl/cdcforge_sync_ff.sv --gate rtl/cdcforge_vendor_wrappers.sv --gate-top cdcforge_sync_rtg4 \
    --reset dst_rst_n=0

# 5. Prove the Sipeed Tang 20K 8-primitive self-checking loopback core
veloformal contract rtl/cdcforge_sync_ff.sv rtl/cdcforge_reset_sync.sv rtl/cdcforge_pulse_sync.sv \
    rtl/cdcforge_gray_sync.sv rtl/cdcforge_mcp_reg.sv rtl/cdcforge_async_fifo.sv \
    rtl/cdcforge_bus_mailbox.sv rtl/cdcforge_skid_buffer.sv \
    boards/sipeed_tang20k/cdcforge_tang20k_selftest_core.sv \
    --spec boards/sipeed_tang20k/cdcforge_tang20k_selftest.vfc \
    --top cdcforge_tang20k_selftest_core --vacuity
```

## Pure-Kernel Lean 4 Formal Proofs (`lean/`)

In addition to bounded/unbounded hardware PDR (`veloformal`), CDCForge ships a zero-Mathlib, zero-`sorry` Lean 4 (`v4.36.0`) formal proof suite in [`lean/CDCForge/`](lean/CDCForge/) proving universal correctness for arbitrary data widths `dw`, address widths `aw >= 1`, and synchronizer depths `stages >= 2`:

| Module | RTL Covered | Flagship Theorems |
| --- | --- | --- |
| [`Transition.lean`](lean/CDCForge/Transition.lean) | Core CDC semantics | `reachable_ind`, `metastableSample_iff_bitvec`, `metastable_settled`, `metastable_hamming_le1`, `binary_metastable_counterexample` |
| [`Gray.lean`](lean/CDCForge/Gray.lean) | [`cdcforge_gray_sync.sv`](rtl/cdcforge_gray_sync.sv) | `binToGray_grayToBin`, `grayToBin_binToGray`, `binToGray_succ_hamming_le1`, `cummings_full_iff`, `gray_sync_bijective_decode` |
| [`SyncFF.lean`](lean/CDCForge/SyncFF.lean) | [`cdcforge_sync_ff.sv`](rtl/cdcforge_sync_ff.sv) | `sync_async_reset_immediate`, `sync_metastable_single_bit_safe`, `sync_transition_capture_latency` |
| [`ResetSync.lean`](lean/CDCForge/ResetSync.lean) | [`cdcforge_reset_sync.sv`](rtl/cdcforge_reset_sync.sv) | `async_assert_immediate`, `monotonic_glitch_free_release`, `no_premature_release`, `clean_release_bounded` |
| [`DualResetSync.lean`](lean/CDCForge/DualResetSync.lean) | [`cdcforge_dual_reset_sync.sv`](rtl/cdcforge_dual_reset_sync.sv) | `unilateral_src_assert_resets_both`, `unilateral_dst_assert_resets_both`, `dual_reset_no_premature_release`, `src_not_busy_implies_both_released` |
| [`PulseSync.lean`](lean/CDCForge/PulseSync.lean) | [`cdcforge_pulse_sync.sv`](rtl/cdcforge_pulse_sync.sv) | `pulse_conservation`, `no_toggle_when_busy`, `no_spurious_dst_pulse`, `asymmetric_reset_release_safe`, `pulse_liveness_dst_decreases` |
| [`McpReg.lean`](lean/CDCForge/McpReg.lean) | [`cdcforge_mcp_reg.sv`](rtl/cdcforge_mcp_reg.sv) | `hold_reg_quiescent_at_capture`, `hold_reg_stable_when_busy`, `mcp_channel_refinement`, `mcp_unilateral_reset_hazard` |
| [`BusMailbox.lean`](lean/CDCForge/BusMailbox.lean) | [`cdcforge_bus_mailbox.sv`](rtl/cdcforge_bus_mailbox.sv) | `msg_reg_quiescent_while_inflight`, `dst_valid_data_integrity`, `axi_stream_stability`, `mailbox_refinement` |
| [`AsyncFifo.lean`](lean/CDCForge/AsyncFifo.lean) | [`cdcforge_async_fifo.sv`](rtl/cdcforge_async_fifo.sv) | `wfull_safety`, `rempty_safety`, `occupancy_bounded`, `no_overflow`, `no_underflow`, `no_rw_slot_collision`, `async_fifo_queue_refinement`, `unilateral_reset_breaks_invariant` |
| [`SkidBuffer.lean`](lean/CDCForge/SkidBuffer.lean) | [`cdcforge_skid_buffer.sv`](rtl/cdcforge_skid_buffer.sv) | `skid_axi_stream_stability`, `skid_no_slot_collision`, `skid_queue_refinement`, `skid_dst_capture_progress` |
| [`EdgeSync.lean`](lean/CDCForge/EdgeSync.lean) | [`cdcforge_edge_sync.sv`](rtl/cdcforge_edge_sync.sv) | `edge_sync_reset_quiet`, `edge_sync_rise_fall_disjoint`, `edge_sync_any_iff_or`, `edge_sync_rise_implies_transition` |
| [`ClkMux.lean`](lean/CDCForge/ClkMux.lean) | [`cdcforge_clk_mux.sv`](rtl/cdcforge_clk_mux.sv) | `clk_mux_inv_preserved`, `clk_mux_mutual_exclusion`, `clk_mux_reset_safe`, `clk_mux_safe_switch_from_a_to_b` |
| [`PulseAccum.lean`](lean/CDCForge/PulseAccum.lean) | [`cdcforge_pulse_accum.sv`](rtl/cdcforge_pulse_accum.sv) | `pulse_accum_inv_preserved`, `pulse_accum_conservation`, `pulse_accum_no_spurious_drain`, `pulse_accum_drain_liveness` |
| [`SnapshotSync.lean`](lean/CDCForge/SnapshotSync.lean) | [`cdcforge_snapshot_sync.sv`](rtl/cdcforge_snapshot_sync.sv) | `snapshot_inv_preserved`, `snapshot_valid_monotonic`, `snapshot_no_bit_tearing` |
| [`ReqResp.lean`](lean/CDCForge/ReqResp.lean) | [`cdcforge_req_resp.sv`](rtl/cdcforge_req_resp.sv) | `req_resp_inv_preserved`, `req_hold_quiescent_at_dst`, `resp_hold_quiescent_at_src`, `req_resp_transaction_conservation`, `req_resp_roundtrip_refinement`, `req_resp_timeout_preserves_inv` |
| [`BramFifo.lean`](lean/CDCForge/BramFifo.lean) | [`cdcforge_bram_fifo.sv`](rtl/cdcforge_bram_fifo.sv) | `bram_fifo_inv_preserved`, `bram_fifo_wlevel_conservative_upper_bound`, `bram_fifo_rlevel_conservative_lower_bound`, `bram_fifo_queue_refinement` |
| [`ProtocolBridges.lean`](lean/CDCForge/ProtocolBridges.lean) | [`cdcforge_axis_cdc.sv`](rtl/cdcforge_axis_cdc.sv), [`cdcforge_axil_cdc.sv`](rtl/cdcforge_axil_cdc.sv) | `axis_cdc_axi_stream_stability`, `axis_cdc_metadata_refinement`, `axil_cdc_resp_integrity`, `axil_cdc_read_write_refinement` |
| [`RtlBridge.lean`](lean/CDCForge/RtlBridge.lean) | Generated raw-IR models (`lean/CDCForge/Generated/*.lean`) | `sync_ff4_rtl_*`, `dual_reset_rtl_*`, `async_fifo_rtl_*`, `pulse_sync_rtl_*`, `edge_sync_rtl_disjoint`, `clk_mux_rtl_reset_safe`, `pulse_accum_rtl_reset_safe`, `req_resp_rtl_reset_safe` |
| [`Audit.lean`](lean/CDCForge/Audit.lean) | Kernel axiom check | `#print axioms` verification confirming only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no `bv_decide`) |

> **Two Reset Modes (`COORD_RST` = `0` vs `1`)**: Every dual-clock CDC primitive defaults to lightweight `COORD_RST = 0` (requiring a shared root reset synchronized per domain via `cdcforge_reset_sync` — asymmetric *release* is formally proved safe, whereas unilateral single-domain reset is hazardous, proved in `mcp_unilateral_reset_hazard` and `unilateral_reset_breaks_invariant`). Setting `COORD_RST = 1` embeds [`cdcforge_dual_reset_sync`](rtl/cdcforge_dual_reset_sync.sv) internally so asserting *either* reset input immediately resets both sides and holds launch/backpressure busy until both domains release cleanly (`CDC-RDC-003`).

```bash
cd lean
lake build CDCForge CDCForge.RtlBridge
lake env lean CDCForge/Audit.lean
lake env lean CDCForge/RtlBridge.lean
```


