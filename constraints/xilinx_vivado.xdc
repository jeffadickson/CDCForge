# =============================================================================
# CDCForge — AMD / Xilinx Vivado XDC Constraints (7-Series, UltraScale+, Versal)
# =============================================================================
# References: UG903 (Using Constraints), UG912 (ASYNC_REG), UG949 (UltraFast)
#
# Usage (Recommended — Module-Scoped XDC per UG903):
#   Attach scoped XDC blocks with `read_xdc -ref <module>` so `-from` and `-to`
#   target each FIFO / Gray-sync / MCP instance independently (never lumping
#   multiple FIFOs into a single global `set_bus_skew`!).
#
# Note: `ASYNC_REG = "TRUE"` in `cdcforge_sync_ff.sv` automatically instructs
#       Vivado placer to pack `sync_s0`, `sync_s1`, `sync_s2` into the same SLICE.
#       DO NOT use `set_clock_groups -asynchronous` between clocks that carry
#       Gray-code buses or MCP payloads — it overrides `set_max_delay` & `set_bus_skew`!
# =============================================================================

# Replace with the minimum period (ns) of the faster clock at the crossing:
set min_period 4.0

# 1. Scoped to cdcforge_gray_sync (read_xdc -ref cdcforge_gray_sync):
#    Bound Gray-code skew to < 1 destination clock period so at most 1 bit changes.
set_max_delay -datapath_only \
    -from [get_cells -hier -filter {NAME =~ *src_gray_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_gray_sync*sync_s0_reg*}] \
    $min_period

set_bus_skew \
    -from [get_cells -hier -filter {NAME =~ *src_gray_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_gray_sync*sync_s0_reg*}] \
    [expr {$min_period * 0.8}]

# 2. Scoped to cdcforge_async_fifo / cdcforge_skid_buffer:
#    Bound both wptr->rclk and rptr->wclk Gray pointer crossings independently.
set_max_delay -datapath_only \
    -from [get_cells -hier -filter {NAME =~ *wptr_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_sync_w2r*sync_s0_reg*}] \
    $min_period

set_bus_skew \
    -from [get_cells -hier -filter {NAME =~ *wptr_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_sync_w2r*sync_s0_reg*}] \
    [expr {$min_period * 0.8}]

set_max_delay -datapath_only \
    -from [get_cells -hier -filter {NAME =~ *rptr_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_sync_r2w*sync_s0_reg*}] \
    $min_period

set_bus_skew \
    -from [get_cells -hier -filter {NAME =~ *rptr_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *u_sync_r2w*sync_s0_reg*}] \
    [expr {$min_period * 0.8}]

# 3. MCP, Bus Mailbox, Snapshot & Req/Resp payload arrival bounds (data must beat toggle sync):
set_max_delay -datapath_only \
    -from [get_cells -hier -filter {NAME =~ *hold_reg* || NAME =~ *msg_reg* || NAME =~ *req_hold_reg* || NAME =~ *resp_hold_reg*}] \
    -to   [get_cells -hier -filter {NAME =~ *dst_data_reg* || NAME =~ *dst_req_data_reg* || NAME =~ *src_resp_data_reg*}] \
    $min_period

# 4. Registered ping-pong skid/axis payload path (cdcforge_skid_buffer / cdcforge_axis_cdc USE_SKID=1):
set_max_delay -datapath_only -quiet \
    -from [get_cells -hier -quiet -filter {NAME =~ *slot_reg*}] \
    -to   [get_cells -hier -quiet -filter {NAME =~ *dst_data_reg*}] \
    $min_period

# 4b. FIFO RAM array payload paths (scope via `read_xdc -ref <module>` to isolate per FIFO):
#     - For `cdcforge_async_fifo` (distributed/LUTRAM async read out through `rdata`):
#       set_max_delay -datapath_only -from [get_cells -hier -filter {NAME =~ *mem_reg*}] -to [get_ports rdata*] $min_period
#     - For `cdcforge_bram_fifo` (`mem -> bram_q` is synchronous on `rclk`; bound cross-clock write->read):
#       set_max_delay -datapath_only -from [get_clocks wclk] -to [get_cells -hier -filter {NAME =~ *mem_reg*}] $min_period

# 5. Single-bit CDC entry paths (edge_sync, pulse_sync, req_resp, mcp, mailbox, dual_reset_sync):
set_max_delay -datapath_only -quiet \
    -from [get_clocks -of_objects [get_ports -quiet *clk*]] \
    -to   [get_cells -hier -quiet -filter {NAME =~ *u_sync*sync_s0_reg* || NAME =~ *u_fwd_sync*sync_s0_reg* || NAME =~ *u_gray_sync*sync_s0_reg* || NAME =~ *u_req_sync*sync_s0_reg* || NAME =~ *u_ack_sync*sync_s0_reg* || NAME =~ *u_dst2src_rst*sync_s0_reg* || NAME =~ *u_src2dst_rst*sync_s0_reg*}] \
    $min_period

# 6. Glitch-free clock mux (cdcforge_clk_mux): cross-clock interlocks & BUFGCTRL guidance:
#    Replace clock/port names below with your board clocks (`clk_a`, `clk_b`):
# create_generated_clock -name clk_mux_a -source [get_ports clk_a] -divide_by 1 [get_ports clk_out]
# create_generated_clock -name clk_mux_b -source [get_ports clk_b] -divide_by 1 -add -master_clock clk_b [get_ports clk_out]
# set_clock_groups -physically_exclusive -group {clk_mux_a} -group {clk_mux_b}
# A -> B cross-clock interlock (`u_sync_a/sync_s*` & `en_a_neg` -> `u_sync_b/sync_s0`):
set_max_delay -datapath_only -quiet \
    -from [get_cells -hier -quiet -filter {NAME =~ *en_a_neg_reg* || NAME =~ *u_sync_a*sync_s1_reg* || NAME =~ *u_sync_a*sync_s2_reg* || NAME =~ *u_sync_a*sync_sx_reg*}] \
    -to   [get_cells -hier -quiet -filter {NAME =~ *u_sync_b*sync_s0_reg*}] \
    $min_period
# B -> A cross-clock interlock (`u_sync_b/sync_s*` & `en_b_neg` -> `u_sync_a/sync_s0`):
set_max_delay -datapath_only -quiet \
    -from [get_cells -hier -quiet -filter {NAME =~ *en_b_neg_reg* || NAME =~ *u_sync_b*sync_s1_reg* || NAME =~ *u_sync_b*sync_s2_reg* || NAME =~ *u_sync_b*sync_sx_reg*}] \
    -to   [get_cells -hier -quiet -filter {NAME =~ *u_sync_a*sync_s0_reg*}] \
    $min_period
# If USE_VENDOR_BUF = 1 (Xilinx BUFGCTRL `u_bufgmux`), constrain enable paths within half clock period:
# set_max_delay -quiet -from [get_cells -hier -quiet -filter {NAME =~ *en_a_neg_reg* || NAME =~ *en_b_neg_reg*}] -to [get_pins -hier -quiet -filter {NAME =~ *u_bufgmux*/S0 || NAME =~ *u_bufgmux*/S1}] [expr {$min_period * 0.45}]

# 7. Fast-source pulse_accum / STAGES >= 4 note:
#    For cdcforge_pulse_accum with src_clk >> dst_clk, set min_period = T_src_clk above so
#    src_gray skew < 1 * T_src_clk! Inter-stage ASYNC_REG chains (STAGES >= 4) pack automatically.

# 8. Async reset bridges (`reset_sync`, `dual_reset_sync`, `clk_mux` `u_rst_*`):
#    False-path async clear/preset pins driven by external asynchronous resets (`arst_n`,
#    plus `PRE` on `wfull`/`rempty` and `u_rst_*` inside `cdcforge_clk_mux`). When using
#    `COORD_RST=1`, also scope `-from [get_ports <external_rst_n>]` onto async pins of
#    downstream registers fed via `int_*_rst_n` if reset assertion propagates directly.
set_false_path -quiet -to [get_pins -hier -quiet -filter {NAME =~ *u_rst_sync*sync_s*_reg*/CLR || NAME =~ *u_rst_sync*sync_s*_reg*/PRE || NAME =~ *u_src_rst*sync_s*_reg*/CLR || NAME =~ *u_dst_rst*sync_s*_reg*/CLR || NAME =~ *u_rst_a*sync_s*_reg*/CLR || NAME =~ *u_rst_b*sync_s*_reg*/CLR || NAME =~ *rst_a_neg_pipe*_reg*/CLR || NAME =~ *rst_b_neg_pipe*_reg*/CLR}]
