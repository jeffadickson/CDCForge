// =============================================================================
// CDCForge — Synchronized Edge Detector (`cdcforge_edge_sync`)
// =============================================================================
// Synchronizes an asynchronous level/button/GPIO/IRQ signal via `cdcforge_sync_ff`
// FIRST, then performs single-cycle edge detection cleanly in `dst_clk`.
// Prevents the classic CDC bug of edge-detecting before synchronization.
// =============================================================================
module cdcforge_edge_sync #(
    parameter int              WIDTH    = 1,
    parameter int              STAGES   = 2,
    parameter logic [WIDTH-1:0] INIT_VAL = '0,
    parameter string           VENDOR   = "GENERIC"
) (
    input  logic             dst_clk,
    input  logic             dst_rst_n,
    input  logic [WIDTH-1:0] d_async,
    output logic [WIDTH-1:0] q_sync,
    output logic [WIDTH-1:0] rise_pulse,
    output logic [WIDTH-1:0] fall_pulse,
    output logic [WIDTH-1:0] any_edge
);
    logic [WIDTH-1:0] q_prev;

    cdcforge_sync_ff #(
        .WIDTH    (WIDTH),
        .STAGES   (STAGES),
        .INIT_VAL (INIT_VAL),
        .VENDOR   (VENDOR)
    ) u_sync (
        .dst_clk   (dst_clk),
        .dst_rst_n (dst_rst_n),
        .d_async   (d_async),
        .q_sync    (q_sync)
    );

`ifdef FORMAL
    initial q_prev = INIT_VAL;
`endif

    always_ff @(posedge dst_clk or negedge dst_rst_n) begin
        if (!dst_rst_n) begin
            q_prev <= INIT_VAL;
        end else begin
            q_prev <= q_sync;
        end
    end

    assign rise_pulse = dst_rst_n ? (q_sync & ~q_prev) : '0;
    assign fall_pulse = dst_rst_n ? (~q_sync & q_prev) : '0;
    assign any_edge   = dst_rst_n ? (q_sync ^ q_prev)  : '0;
endmodule
