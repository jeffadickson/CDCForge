/-
  CDCForge.Audit — Pure-Kernel Axiom Verification Script.

  Checks `#print axioms` on every flagship theorem across all 9 CDCForge Lean modules.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound` ONLY.
  Forbidden: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
-/
import CDCForge

-- Transition
#print axioms CDCForge.reachable_ind
#print axioms CDCForge.metastableSample_iff_bitvec
#print axioms CDCForge.metastable_settled
#print axioms CDCForge.metastable_hamming_le1
#print axioms CDCForge.binary_metastable_counterexample
#print axioms CDCForge.bus_skew_two_step_gray_counterexample

-- Gray
#print axioms CDCForge.binToGray_grayToBin
#print axioms CDCForge.grayToBin_binToGray
#print axioms CDCForge.binToGray_succ_hamming_le1
#print axioms CDCForge.hamming_le1_iff_bittrick
#print axioms CDCForge.cummings_full_iff
#print axioms CDCForge.gray_sync_inv_preserved
#print axioms CDCForge.gray_sync_bijective_decode

-- SyncFF
#print axioms CDCForge.sync_async_reset_immediate
#print axioms CDCForge.sync_metastable_single_bit_safe
#print axioms CDCForge.sync_settled_capture_latency
#print axioms CDCForge.sync_transition_capture_latency

-- ResetSync
#print axioms CDCForge.reset_sync_inv_preserved
#print axioms CDCForge.async_assert_immediate
#print axioms CDCForge.monotonic_glitch_free_release
#print axioms CDCForge.no_premature_release
#print axioms CDCForge.clean_release_bounded

-- DualResetSync
#print axioms CDCForge.dual_reset_inv_preserved
#print axioms CDCForge.unilateral_src_assert_resets_both
#print axioms CDCForge.unilateral_dst_assert_resets_both
#print axioms CDCForge.dual_reset_no_premature_release
#print axioms CDCForge.src_not_busy_implies_both_released
#print axioms CDCForge.dst_not_busy_implies_both_released

-- PulseSync
#print axioms CDCForge.pulse_sync_inv_preserved
#print axioms CDCForge.pulse_conservation
#print axioms CDCForge.no_toggle_when_busy
#print axioms CDCForge.no_spurious_dst_pulse
#print axioms CDCForge.asymmetric_reset_release_safe
#print axioms CDCForge.pulse_liveness_dst_decreases
#print axioms CDCForge.pulse_liveness_src_decreases

-- McpReg
#print axioms CDCForge.mcp_reg_inv_preserved
#print axioms CDCForge.hold_reg_quiescent_at_capture
#print axioms CDCForge.hold_reg_stable_when_busy
#print axioms CDCForge.mcp_channel_refinement
#print axioms CDCForge.mcp_unilateral_reset_hazard
#print axioms CDCForge.mcp_liveness_dst_decreases

-- BusMailbox
#print axioms CDCForge.bus_mailbox_inv_preserved
#print axioms CDCForge.msg_reg_quiescent_while_inflight
#print axioms CDCForge.dst_valid_data_integrity
#print axioms CDCForge.axi_stream_stability
#print axioms CDCForge.mailbox_refinement
#print axioms CDCForge.mailbox_asymmetric_reset_release_safe
#print axioms CDCForge.mailbox_liveness_dst_ready

-- AsyncFifo
#print axioms CDCForge.async_fifo_inv_preserved
#print axioms CDCForge.wfull_safety
#print axioms CDCForge.rempty_safety
#print axioms CDCForge.occupancy_bounded
#print axioms CDCForge.no_overflow
#print axioms CDCForge.no_underflow
#print axioms CDCForge.no_rw_slot_collision
#print axioms CDCForge.async_fifo_queue_refinement
#print axioms CDCForge.async_fifo_asymmetric_reset_release_safe
#print axioms CDCForge.unilateral_reset_breaks_invariant
#print axioms CDCForge.fifo_w2r_liveness_step

-- SkidBuffer
#print axioms CDCForge.skid_inv_preserved
#print axioms CDCForge.skid_axi_stream_stability
#print axioms CDCForge.skid_no_slot_collision
#print axioms CDCForge.skid_queue_refinement
#print axioms CDCForge.skid_dst_capture_progress
#print axioms CDCForge.skid_dst_retire_progress

-- Extended & Protocol Primitives (Tier 1 & Tier 2)
#print axioms CDCForge.edge_sync_reset_quiet
#print axioms CDCForge.edge_sync_rise_fall_disjoint
#print axioms CDCForge.edge_sync_any_iff_or
#print axioms CDCForge.edge_sync_rise_implies_transition

#print axioms CDCForge.clk_mux_inv_init
#print axioms CDCForge.clk_mux_inv_preserved
#print axioms CDCForge.clk_mux_mutual_exclusion
#print axioms CDCForge.clk_mux_reset_safe
#print axioms CDCForge.clk_mux_safe_switch_from_a_to_b

#print axioms CDCForge.pulse_accum_inv_init
#print axioms CDCForge.pulse_accum_inv_preserved
#print axioms CDCForge.pulse_accum_conservation
#print axioms CDCForge.pulse_accum_no_spurious_drain
#print axioms CDCForge.pulse_accum_drain_liveness

#print axioms CDCForge.snapshot_inv_init
#print axioms CDCForge.snapshot_inv_preserved
#print axioms CDCForge.snapshot_valid_monotonic
#print axioms CDCForge.snapshot_no_bit_tearing

#print axioms CDCForge.req_resp_inv_init
#print axioms CDCForge.req_resp_inv_preserved
#print axioms CDCForge.req_hold_quiescent_at_dst
#print axioms CDCForge.resp_hold_quiescent_at_src
#print axioms CDCForge.req_resp_transaction_conservation
#print axioms CDCForge.req_resp_roundtrip_refinement
#print axioms CDCForge.req_resp_timeout_preserves_inv

#print axioms CDCForge.bram_fifo_inv_init
#print axioms CDCForge.bram_fifo_inv_preserved
#print axioms CDCForge.bram_fifo_wlevel_conservative_upper_bound
#print axioms CDCForge.bram_fifo_rlevel_conservative_lower_bound
#print axioms CDCForge.bram_fifo_queue_refinement

#print axioms CDCForge.axisBeat_unpack_pack
#print axioms CDCForge.axisBeat_pack_unpack
#print axioms CDCForge.axis_cdc_axi_stream_stability
#print axioms CDCForge.axis_cdc_metadata_refinement
#print axioms CDCForge.axilResp_unpack_pack
#print axioms CDCForge.axilResp_pack_unpack
#print axioms CDCForge.axil_cdc_resp_integrity
#print axioms CDCForge.axil_cdc_read_write_refinement
