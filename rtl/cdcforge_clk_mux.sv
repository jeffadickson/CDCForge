// =============================================================================
// CDCForge — Glitch-Free Dual-Clock Multiplexer (`cdcforge_clk_mux`)
// =============================================================================
// Classic closed-loop break-before-make glitch-free clock switch:
//   - Two asynchronous input clocks (`clk_a`, `clk_b`) with independent enables
//   - Positive-edge `cdcforge_sync_ff` synchronizes `(!sel && !en_b_neg)` into
//     `clk_a` and `(sel && !en_a_neg)` into `clk_b`.
//   - Negative-edge gating FFs (`en_a_neg`, `en_b_neg`) ensure `en_a_neg` and
//     `en_b_neg` only toggle while their respective clock is LOW, preventing
//     runt pulses and guaranteeing mutual exclusion (`!(en_a_out && en_b_out)`).
//
// FPGA Note:
//   On AMD/Xilinx UltraScale/7-Series, replace or back `clk_out` muxing with a
//   dedicated `BUFGMUX_CTRL` / `BUFGCTRL` for dedicated clock-tree routing.
//   On ASIC/generic LUT fabric, map `(clk & en_neg)` to glitch-free ICG cells.
// =============================================================================
module cdcforge_clk_mux #(
    parameter int    STAGES = 2,
    parameter string VENDOR = "GENERIC"
) (
    input  logic clk_a,
    input  logic rst_a_n,
    input  logic clk_b,
    input  logic rst_b_n,
    input  logic sel,       // 0: select clk_a, 1: select clk_b (hold stable while switch_busy)
    output logic en_a_out,
    output logic en_b_out,
    output logic switch_busy,
    output logic clk_out
);
    logic sel_a_in;
    logic sel_b_in;
    logic en_a_pos;
    logic en_b_pos;
    logic en_a_neg;
    logic en_b_neg;

    assign sel_a_in = !sel && !en_b_neg;
    assign sel_b_in =  sel && !en_a_neg;

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_sync_a (
        .dst_clk   (clk_a),
        .dst_rst_n (rst_a_n),
        .d_async   (sel_a_in),
        .q_sync    (en_a_pos)
    );

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_sync_b (
        .dst_clk   (clk_b),
        .dst_rst_n (rst_b_n),
        .d_async   (sel_b_in),
        .q_sync    (en_b_pos)
    );

`ifdef FORMAL
    initial begin
        en_a_neg = 1'b0;
        en_b_neg = 1'b0;
    end
`endif

    always_ff @(negedge clk_a or negedge rst_a_n) begin
        if (!rst_a_n) en_a_neg <= 1'b0;
        else          en_a_neg <= en_a_pos;
    end

    always_ff @(negedge clk_b or negedge rst_b_n) begin
        if (!rst_b_n) en_b_neg <= 1'b0;
        else          en_b_neg <= en_b_pos;
    end

    assign en_a_out    = en_a_neg;
    assign en_b_out    = en_b_neg;
    assign switch_busy = sel ? !en_b_neg : !en_a_neg;
    assign clk_out     = (clk_a & en_a_neg) | (clk_b & en_b_neg);
endmodule
