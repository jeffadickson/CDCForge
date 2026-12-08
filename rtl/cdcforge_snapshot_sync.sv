// =============================================================================
// CDCForge — Autonomous Telemetry Snapshot Synchronizer
// =============================================================================
// Free-running closed-loop MCP synchronizer that continuously samples live
// status/sensor/CSR vectors (`src_data`) whenever the prior ack returns:
//   - `dst_data` is ALWAYS a coherent, non-torn word sampled atomically on a
//     single `src_clk` edge (zero handshake boilerplate required by callers).
//   - `dst_updated` pulses high for 1 `dst_clk` cycle on every fresh snapshot.
//   - `dst_valid` becomes 1 on the first snapshot and stays high cleanly.
// =============================================================================
module cdcforge_snapshot_sync #(
    parameter int    DATA_W    = 32,
    parameter int    STAGES    = 2,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0
) (
    input  logic              src_clk,
    input  logic              src_rst_n,
    input  logic [DATA_W-1:0] src_data,

    input  logic              dst_clk,
    input  logic              dst_rst_n,
    output logic              dst_valid,
    output logic              dst_updated,
    output logic [DATA_W-1:0] dst_data
);
    logic int_src_rst_n;
    logic int_dst_rst_n;
    logic src_rst_busy_i;
    logic dst_rst_busy_i;
    logic src_ready_unused;
    logic dst_updated_i;
    logic dst_valid_reg;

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

    cdcforge_mcp_reg #(
        .DATA_W    (DATA_W),
        .STAGES    (STAGES),
        .VENDOR    (VENDOR),
        .COORD_RST (1'b0)
    ) u_mcp (
        .src_clk   (src_clk),
        .src_rst_n (int_src_rst_n),
        .src_valid (!(COORD_RST && src_rst_busy_i)),
        .src_ready (src_ready_unused),
        .src_data  (src_data),
        .dst_clk   (dst_clk),
        .dst_rst_n (int_dst_rst_n),
        .dst_valid (dst_updated_i),
        .dst_data  (dst_data)
    );

    assign dst_updated = dst_updated_i && int_dst_rst_n && !(COORD_RST && dst_rst_busy_i);

`ifdef FORMAL
    initial dst_valid_reg = 1'b0;
`endif

    always_ff @(posedge dst_clk or negedge int_dst_rst_n) begin
        if (!int_dst_rst_n) begin
            dst_valid_reg <= 1'b0;
        end else if (COORD_RST && dst_rst_busy_i) begin
            dst_valid_reg <= 1'b0;
        end else if (dst_updated) begin
            dst_valid_reg <= 1'b1;
        end
    end

    // Coherent with dst_updated/dst_data on the first capture edge; intended for synchronous dst_clk consumers.
    assign dst_valid = (dst_valid_reg || dst_updated) && int_dst_rst_n && !(COORD_RST && dst_rst_busy_i);
endmodule
