// =============================================================================
// CDCForge — Coordinated Dual-Domain Reset Bridge & Release Handshake
// =============================================================================
// Eliminates unilateral single-domain reset hazards across dual-clock CDC blocks:
//   - If EITHER `src_arst_n` OR `dst_arst_n` asserts (0), `comb_arst_n` drops
//     to 0 immediately, asynchronously asserting BOTH `src_srst_n` and `dst_srst_n`
//     (and raising `src_rst_busy` / `dst_rst_busy` = 1) with zero single-domain
//     pointer or toggle corruption.
//   - When both `src_arst_n` and `dst_arst_n` deassert (1), each domain releases
//     synchronously through `cdcforge_reset_sync` (`STAGES` FFs) in its own clock.
//   - `src_rst_busy` stays HIGH until BOTH `src_srst_n == 1` AND `dst_srst_n` has
//     crossed back via `u_dst2src_rst` (and symmetrically for `dst_rst_busy`),
//     gating upstream launch until both clock domains are safely out of reset.
// =============================================================================
module cdcforge_dual_reset_sync #(
    parameter int    STAGES = 2,
    parameter string VENDOR = "GENERIC"
) (
    input  logic src_clk,
    input  logic src_arst_n,
    output logic src_srst_n,
    output logic src_rst_busy,

    input  logic dst_clk,
    input  logic dst_arst_n,
    output logic dst_srst_n,
    output logic dst_rst_busy
);
    logic comb_arst_n;
    logic src_srst_n_i;
    logic dst_srst_n_i;
    logic dst_srst_in_src;
    logic src_srst_in_dst;

    assign comb_arst_n = src_arst_n & dst_arst_n;
    assign src_srst_n  = src_srst_n_i;
    assign dst_srst_n  = dst_srst_n_i;

    cdcforge_reset_sync #(
        .STAGES (STAGES),
        .VENDOR (VENDOR)
    ) u_src_rst (
        .dst_clk (src_clk),
        .arst_n  (comb_arst_n),
        .srst_n  (src_srst_n_i)
    );

    cdcforge_reset_sync #(
        .STAGES (STAGES),
        .VENDOR (VENDOR)
    ) u_dst_rst (
        .dst_clk (dst_clk),
        .arst_n  (comb_arst_n),
        .srst_n  (dst_srst_n_i)
    );

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_dst2src_rst (
        .dst_clk   (src_clk),
        .dst_rst_n (src_srst_n_i),
        .d_async   (dst_srst_n_i),
        .q_sync    (dst_srst_in_src)
    );

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_src2dst_rst (
        .dst_clk   (dst_clk),
        .dst_rst_n (dst_srst_n_i),
        .d_async   (src_srst_n_i),
        .q_sync    (src_srst_in_dst)
    );

    assign src_rst_busy = !src_srst_n_i || !dst_srst_in_src;
    assign dst_rst_busy = !dst_srst_n_i || !src_srst_in_dst;
endmodule
