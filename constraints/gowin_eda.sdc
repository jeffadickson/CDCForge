# =============================================================================
# CDCForge — Gowin EDA SDC Timing Constraints (GW1N, GW2A / Tang 20K, GW5A)
# =============================================================================
# Reference: Gowin Timing Constraints User Guide (SUG940)
#
# IMPORTANT:
#   - Do NOT use `set_clock_groups -asynchronous` across Gray/MCP crossings
#     (it overrides `set_max_delay` in Gowin Timing Analyzer).
#   - Pair every inter-clock `set_max_delay` with `set_false_path -hold`.
# =============================================================================

set src_clk src_clk
set dst_clk dst_clk
set min_period 5.0

# 1. Inter-clock CDC entry ONLY on true CDC synchronizer `sync_s0` cells (never blanket `*sync_s0*`):
set_max_delay $min_period -from [get_clocks $src_clk] -to [get_cells -hier {*u_sync*sync_s0* *u_fwd_sync*sync_s0* *u_gray_sync*sync_s0* *u_req_sync*sync_s0* *u_sync_w2r*sync_s0* *u_src2dst_rst*sync_s0*}]
set_false_path -hold      -from [get_clocks $src_clk] -to [get_cells -hier {*u_sync*sync_s0* *u_fwd_sync*sync_s0* *u_gray_sync*sync_s0* *u_req_sync*sync_s0* *u_sync_w2r*sync_s0* *u_src2dst_rst*sync_s0*}]

set_max_delay $min_period -from [get_clocks $dst_clk] -to [get_cells -hier {*u_ack_sync*sync_s0* *u_sync_r2w*sync_s0* *u_dst2src_rst*sync_s0*}]
set_false_path -hold      -from [get_clocks $dst_clk] -to [get_cells -hier {*u_ack_sync*sync_s0* *u_sync_r2w*sync_s0* *u_dst2src_rst*sync_s0*}]

# 2. CRITICAL: Tight inter-stage constraint forces adjacent CFU placement on Gowin
set_max_delay 1.5 -from [get_cells -hier {*sync_s0*}] -to [get_cells -hier {*sync_s1*}]
# [Uncomment when STAGES >= 3]: set_max_delay 1.5 -from [get_cells -hier {*sync_s1*}] -to [get_cells -hier {*sync_s2*}]
# [Uncomment when STAGES >= 4]: set_max_delay 1.5 -from [get_cells -hier {*sync_s2* *sync_sx*}] -to [get_cells -hier {*sync_sx*}]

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

# 5. Async reset assertion on cdcforge_reset_sync / cdcforge_dual_reset_sync / cdcforge_clk_mux (clear pins)
set_false_path -to [get_pins -hier {*u_rst_sync*/CLEAR *u_src_rst*/CLEAR *u_dst_rst*/CLEAR *u_rst_a*/CLEAR *u_rst_b*/CLEAR}]
