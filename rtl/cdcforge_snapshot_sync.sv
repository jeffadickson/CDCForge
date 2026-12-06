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
    logic src_ready_unused;

    cdcforge_mcp_reg #(
        .DATA_W    (DATA_W),
        .STAGES    (STAGES),
        .VENDOR    (VENDOR),
        .COORD_RST (COORD_RST)
    ) u_mcp (
        .src_clk   (src_clk),
        .src_rst_n (src_rst_n),
        .src_valid (1'b1),
        .src_ready (src_ready_unused),
        .src_data  (src_data),
        .dst_clk   (dst_clk),
        .dst_rst_n (dst_rst_n),
        .dst_valid (dst_updated),
        .dst_data  (dst_data)
    );

`ifdef FORMAL
    initial dst_valid = 1'b0;
`endif

    always_ff @(posedge dst_clk or negedge dst_rst_n) begin
        if (!dst_rst_n) begin
            dst_valid <= 1'b0;
        end else if (COORD_RST && !src_rst_n) begin
            dst_valid <= 1'b0;
        end else if (dst_updated) begin
            dst_valid <= 1'b1;
        end
    end
endmodule
