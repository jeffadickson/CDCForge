# =============================================================================
# CDCForge — Microsemi / Microchip RTG4 Space-Flight SDC Constraints (Libero SoC)
# =============================================================================
# RTG4 Architecture Notes:
#   - 65nm rad-tolerant Flash FPGA with built-in silicon TMR SLE flip-flops.
#   - No native ASYNC_REG placement directive: tight inter-stage `set_max_delay`
#     forces Libero P&R to place sync_s0, sync_s1, and sync_s2 in adjacent SLEs.
#   - Use STAGES = 3 for destination clocks > 125 MHz (default in
#     `cdcforge_sync_rtg4`); STAGES = 2 is sufficient for <= 125 MHz with
#     tight inter-stage routing.
#   - Inter-stage budget: `2.5 ns` accounts for RTG4 SLE t_co + t_su + internal
#     TMR voter + SET filter (~1.5-1.7 ns worst-case PVT+TID) plus ~0.8 ns local
#     adjacent routing. (Use 2.0 ns only if SET filter is explicitly bypassed.)
#   - Pair inter-clock `set_max_delay` with `set_false_path -hold` (and
#     `-ignore_clock_latency` on Libero v2024.2+). Do NOT use `set_clock_groups`.
# =============================================================================

set src_clk src_clk
set dst_clk dst_clk
set min_period 6.6

# 1. Inter-clock CDC entry ONLY on true CDC synchronizer `sync_s0` cells (never blanket `*sync_s0*`):
set_max_delay $min_period -from [get_clocks $src_clk] -to [get_cells -hier {*u_sync*sync_s0* *u_fwd_sync*sync_s0* *u_gray_sync*sync_s0* *u_req_sync*sync_s0* *u_sync_w2r*sync_s0* *u_src2dst_rst*sync_s0*}]
set_false_path -hold      -from [get_clocks $src_clk] -to [get_cells -hier {*u_sync*sync_s0* *u_fwd_sync*sync_s0* *u_gray_sync*sync_s0* *u_req_sync*sync_s0* *u_sync_w2r*sync_s0* *u_src2dst_rst*sync_s0*}]

set_max_delay $min_period -from [get_clocks $dst_clk] -to [get_cells -hier {*u_ack_sync*sync_s0* *u_sync_r2w*sync_s0* *u_dst2src_rst*sync_s0*}]
set_false_path -hold      -from [get_clocks $dst_clk] -to [get_cells -hier {*u_ack_sync*sync_s0* *u_sync_r2w*sync_s0* *u_dst2src_rst*sync_s0*}]

# 2. CRITICAL: Tight inter-stage constraints force adjacent RTG4 TMR SLE placement
#    across s0->s1->s2 (STAGES=3 recommended; uncomment STAGES >= 4 line for deeper chains).
set_max_delay 2.5 -from [get_cells -hier {*sync_s0*}] -to [get_cells -hier {*sync_s1*}]
set_max_delay 2.5 -from [get_cells -hier {*sync_s1*}] -to [get_cells -hier {*sync_s2*}]
# [Uncomment when STAGES >= 4]: set_max_delay 2.5 -from [get_cells -hier {*sync_s2* *sync_sx*}] -to [get_cells -hier {*sync_sx*}]

# 3. Multi-bit payload paths (MCP, Mailbox, Req/Resp, Skid; FIFO arrays scoped per instance)
set_max_delay $min_period -from [get_cells -hier {*hold_reg* *msg_reg* *req_hold* *resp_hold* *slot*}] -to [get_cells -hier {*dst_data* *dst_req_data* *src_resp_data*}]
set_false_path -hold      -from [get_cells -hier {*hold_reg* *msg_reg* *req_hold* *resp_hold* *slot*}] -to [get_cells -hier {*dst_data* *dst_req_data* *src_resp_data*}]
# For `cdcforge_async_fifo` / `cdcforge_bram_fifo`, scope to the FIFO instance (replace `<fifo_inst>`):
# set_max_delay $min_period -from [get_cells -hier {<fifo_inst>/*mem*}] -to [get_cells -hier {<fifo_inst>/*bram_q*}]
# set_false_path -hold      -from [get_cells -hier {<fifo_inst>/*mem*}] -to [get_cells -hier {<fifo_inst>/*bram_q*}]

# 4. cdcforge_clk_mux cross-domain interlock & fast pulse_accum guidance:
# set_max_delay $min_period -from [get_cells -hier {*en_a_neg* *u_sync_a*sync_s1* *u_sync_a*sync_s2* *u_sync_a*sync_sx*}] -to [get_cells -hier {*u_sync_b*sync_s0*}]
# set_false_path -hold      -from [get_cells -hier {*en_a_neg* *u_sync_a*sync_s1* *u_sync_a*sync_s2* *u_sync_a*sync_sx*}] -to [get_cells -hier {*u_sync_b*sync_s0*}]
# set_max_delay $min_period -from [get_cells -hier {*en_b_neg* *u_sync_b*sync_s1* *u_sync_b*sync_s2* *u_sync_b*sync_sx*}] -to [get_cells -hier {*u_sync_a*sync_s0*}]
# set_false_path -hold      -from [get_cells -hier {*en_b_neg* *u_sync_b*sync_s1* *u_sync_b*sync_s2* *u_sync_b*sync_sx*}] -to [get_cells -hier {*u_sync_a*sync_s0*}]
# create_generated_clock -name clk_mux_a -source [get_ports clk_a] -divide_by 1 [get_ports clk_out]
# create_generated_clock -name clk_mux_b -source [get_ports clk_b] -divide_by 1 -add -master_clock clk_b [get_ports clk_out]
# set_clock_groups -physically_exclusive -group {clk_mux_a} -group {clk_mux_b}
# For fast-source cdcforge_pulse_accum: set min_period = T_src_clk (bus skew < T_src_clk).

# 5. Async reset assertion on cdcforge_reset_sync / cdcforge_dual_reset_sync / cdcforge_clk_mux
set_false_path -to [get_pins -hier {*u_rst_sync*/ALn *u_src_rst*/ALn *u_dst_rst*/ALn *u_rst_a*/ALn *u_rst_b*/ALn}]
