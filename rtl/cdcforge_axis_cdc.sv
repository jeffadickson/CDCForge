// =============================================================================
// CDCForge — AXI4-Stream Clock Domain Crossing Bridge (`cdcforge_axis_cdc`)
// =============================================================================
// Standards-compliant AXI4-Stream CDC carrying `{TDATA, TKEEP, TLAST, TUSER}`.
//   - `USE_SKID = 1`: 2-entry zero-BRAM ping-pong Gray skid buffer (lowest footprint).
//   - `USE_SKID = 0`: Deep BRAM-inferable FWFT FIFO (`DEPTH = 2^ADDR_W`).
//   - Strict AXI4-Stream compliance: `m_axis_tvalid` and all payload sidebands
//     remain strictly constant while `m_axis_tvalid && !m_axis_tready`.
// =============================================================================
module cdcforge_axis_cdc #(
    parameter int    DATA_W    = 32,
    parameter int    USER_W    = 1,
    parameter int    ADDR_W    = 4,
    parameter int    STAGES    = 2,
    parameter bit    USE_SKID  = 1'b1,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0,
    parameter int    KEEP_W    = (DATA_W / 8 > 0) ? (DATA_W / 8) : 1
) (
    input  logic                  s_axis_aclk,
    input  logic                  s_axis_aresetn,
    input  logic                  s_axis_tvalid,
    output logic                  s_axis_tready,
    input  logic [DATA_W-1:0]     s_axis_tdata,
    input  logic [KEEP_W-1:0]     s_axis_tkeep,
    input  logic                  s_axis_tlast,
    input  logic [USER_W-1:0]     s_axis_tuser,

    input  logic                  m_axis_aclk,
    input  logic                  m_axis_aresetn,
    output logic                  m_axis_tvalid,
    input  logic                  m_axis_tready,
    output logic [DATA_W-1:0]     m_axis_tdata,
    output logic [KEEP_W-1:0]     m_axis_tkeep,
    output logic                  m_axis_tlast,
    output logic [USER_W-1:0]     m_axis_tuser
);
    localparam int PACK_W = DATA_W + KEEP_W + 1 + USER_W;

    logic [PACK_W-1:0] s_pack;
    logic [PACK_W-1:0] m_pack;

    assign s_pack = {s_axis_tdata, s_axis_tkeep, s_axis_tlast, s_axis_tuser};
    assign {m_axis_tdata, m_axis_tkeep, m_axis_tlast, m_axis_tuser} = m_pack;

    generate
        if (USE_SKID) begin : gen_skid
            cdcforge_skid_buffer #(
                .DATA_W    (PACK_W),
                .STAGES    (STAGES),
                .VENDOR    (VENDOR),
                .COORD_RST (COORD_RST)
            ) u_skid (
                .src_clk   (s_axis_aclk),
                .src_rst_n (s_axis_aresetn),
                .src_valid (s_axis_tvalid),
                .src_ready (s_axis_tready),
                .src_data  (s_pack),
                .dst_clk   (m_axis_aclk),
                .dst_rst_n (m_axis_aresetn),
                .dst_valid (m_axis_tvalid),
                .dst_ready (m_axis_tready),
                .dst_data  (m_pack)
            );
        end else begin : gen_bram_fifo
            logic fifo_full;
            logic fifo_empty;
            logic unused_af, unused_ae;
            logic [ADDR_W:0] unused_wl, unused_rl;

            assign s_axis_tready = !fifo_full;
            assign m_axis_tvalid = !fifo_empty;

            cdcforge_bram_fifo #(
                .DATA_W    (PACK_W),
                .ADDR_W    (ADDR_W),
                .STAGES    (STAGES),
                .VENDOR    (VENDOR),
                .COORD_RST (COORD_RST)
            ) u_fifo (
                .wclk          (s_axis_aclk),
                .wrst_n        (s_axis_aresetn),
                .winc          (s_axis_tvalid && !fifo_full),
                .wdata         (s_pack),
                .wfull         (fifo_full),
                .walmost_full  (unused_af),
                .wlevel        (unused_wl),
                .rclk          (m_axis_aclk),
                .rrst_n        (m_axis_aresetn),
                .rinc          (m_axis_tvalid && m_axis_tready),
                .rdata         (m_pack),
                .rempty        (fifo_empty),
                .ralmost_empty (unused_ae),
                .rlevel        (unused_rl)
            );
        end
    endgenerate
endmodule
