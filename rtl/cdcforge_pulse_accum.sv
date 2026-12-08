// =============================================================================
// CDCForge — Zero-Backpressure Back-to-Back Pulse / Credit Accumulator
// =============================================================================
// Transfers every-cycle source pulses (`src_pulse`) across clock domains with
// ZERO backpressure when `src_clk >> dst_clk` (or credit/event bursts):
//   - Source increments a `COUNT_W`-bit registered Gray counter via
//     `cdcforge_gray_sync` (supports `COORD_RST = 0 / 1`).
//   - Destination compares synchronized source binary count (`dst_src_bin`)
//     against `dst_drained` and drains exactly 1 event per `dst_clk` cycle via
//     `dst_pulse`, exposing remaining backlog `dst_pending = dst_src_bin - dst_drained`.
//   - Constraint: burst backlog must remain < 2^(COUNT_W - 1) events before wrap.
// =============================================================================
module cdcforge_pulse_accum #(
    parameter int    COUNT_W   = 8,
    parameter int    STAGES    = 2,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0
) (
    input  logic               src_clk,
    input  logic               src_rst_n,
    input  logic               src_pulse,
    output logic [COUNT_W-1:0] src_count,
    output logic               src_rst_busy,

    input  logic               dst_clk,
    input  logic               dst_rst_n,
    output logic               dst_pulse,
    output logic [COUNT_W-1:0] dst_pending
);
    logic [COUNT_W-1:0] src_gray_unused;
    logic [COUNT_W-1:0] dst_gray_unused;
    logic [COUNT_W-1:0] dst_src_bin;
    logic [COUNT_W-1:0] dst_drained;
    logic               has_pending;
    logic               int_src_rst_n;
    logic               int_dst_rst_n;
    logic               src_rst_busy_i;
    logic               dst_rst_busy_i;

    generate
        if (COORD_RST) begin : gen_coord_rst
            cdcforge_dual_reset_sync #(
                .STAGES (STAGES),
                .VENDOR (VENDOR)
            ) u_coord_rst (
                .src_clk      (src_clk),
                .src_arst_n   (src_rst_n),
                .src_srst_n   (int_src_rst_n),
                .src_rst_busy (src_rst_busy_i),
                .dst_clk      (dst_clk),
                .dst_arst_n   (dst_rst_n),
                .dst_srst_n   (int_dst_rst_n),
                .dst_rst_busy (dst_rst_busy_i)
            );
        end else begin : gen_direct_rst
            assign int_src_rst_n  = src_rst_n;
            assign int_dst_rst_n  = dst_rst_n;
            assign src_rst_busy_i = 1'b0;
            assign dst_rst_busy_i = 1'b0;
        end
    endgenerate

    cdcforge_gray_sync #(
        .WIDTH     (COUNT_W),
        .STAGES    (STAGES),
        .VENDOR    (VENDOR),
        .COORD_RST (1'b0)
    ) u_cnt_sync (
        .src_clk   (src_clk),
        .src_rst_n (int_src_rst_n),
        .src_inc   (src_pulse && !(COORD_RST && src_rst_busy_i)),
        .src_bin   (src_count),
        .src_gray  (src_gray_unused),
        .dst_clk   (dst_clk),
        .dst_rst_n (int_dst_rst_n),
        .dst_gray  (dst_gray_unused),
        .dst_bin   (dst_src_bin)
    );

    assign dst_pending  = dst_src_bin - dst_drained;
    assign has_pending  = (dst_src_bin != dst_drained) && !(COORD_RST && dst_rst_busy_i);
    assign src_rst_busy = COORD_RST ? src_rst_busy_i : 1'b0;

`ifdef FORMAL
    initial begin
        dst_drained = '0;
        dst_pulse   = 1'b0;
    end
`endif

    always_ff @(posedge dst_clk or negedge int_dst_rst_n) begin
        if (!int_dst_rst_n) begin
            dst_drained <= '0;
            dst_pulse   <= 1'b0;
        end else if (COORD_RST && dst_rst_busy_i) begin
            dst_drained <= '0;
            dst_pulse   <= 1'b0;
        end else begin
            dst_pulse <= has_pending;
            if (has_pending) begin
                dst_drained <= dst_drained + COUNT_W'(1);
            end
        end
    end
endmodule
