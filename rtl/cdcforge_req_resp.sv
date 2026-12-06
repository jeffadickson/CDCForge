// =============================================================================
// CDCForge — Bidirectional Request/Response CSR CDC Bridge (`cdcforge_req_resp`)
// =============================================================================
// Closed-loop atomic request/response crossing for control/CSR/AXI-Lite buses:
//   1. Source accepts `{src_req_data}` when `src_req_valid && src_req_ready`,
//      latches `req_hold` (NO async reset -> zero RDC), and toggles `src_req_tog`.
//   2. Destination presents `dst_req_valid`/`dst_req_data` (AXI-Stream stable
//      until `dst_req_ready`), then waits for `dst_resp_valid` (`dst_resp_ready`).
//   3. Destination latches `resp_hold` (NO async reset -> zero RDC) and toggles
//      `dst_ack_tog` back to `src_clk`.
//   4. Source presents `src_resp_valid`/`src_resp_data` until `src_resp_ready`.
//   5. Optional watchdog (`TIMEOUT_W > 0`): asserts `src_timeout` if `dst_clk` is
//      gated/stopped for `2^TIMEOUT_W - 1` `src_clk` cycles without breaking state.
// =============================================================================
module cdcforge_req_resp #(
    parameter int    REQ_W     = 32,
    parameter int    RESP_W    = 32,
    parameter int    STAGES    = 2,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0,
    parameter int    TIMEOUT_W = 0
) (
    input  logic              src_clk,
    input  logic              src_rst_n,
    input  logic              src_req_valid,
    output logic              src_req_ready,
    input  logic [REQ_W-1:0]  src_req_data,
    output logic              src_resp_valid,
    input  logic              src_resp_ready,
    output logic [RESP_W-1:0] src_resp_data,
    output logic              src_timeout,

    input  logic              dst_clk,
    input  logic              dst_rst_n,
    output logic              dst_req_valid,
    input  logic              dst_req_ready,
    output logic [REQ_W-1:0]  dst_req_data,
    input  logic              dst_resp_valid,
    output logic              dst_resp_ready,
    input  logic [RESP_W-1:0] dst_resp_data
);
    localparam int EFF_TO_W = (TIMEOUT_W > 0) ? TIMEOUT_W : 1;

    logic              int_src_rst_n;
    logic              int_dst_rst_n;
    logic              src_rst_busy_i;
    logic              dst_rst_busy_i;

    logic [REQ_W-1:0]  req_hold;
    logic [RESP_W-1:0] resp_hold;

    logic              src_req_tog;
    logic              src_ack_sync;
    logic              src_wait_ack;

    logic              dst_req_sync;
    logic              dst_ack_tog;
    logic              dst_req_pending;

    typedef enum logic [1:0] {
        DST_IDLE      = 2'b00,
        DST_WAIT_REQ  = 2'b01,
        DST_WAIT_RESP = 2'b10
    } dst_state_e;
    dst_state_e dst_state;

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
            assign src_req_ready = int_src_rst_n && !src_rst_busy_i &&
                                   !src_wait_ack && !src_resp_valid &&
                                   !(src_req_tog ^ src_ack_sync);
        end else begin : gen_direct_rst
            assign int_src_rst_n  = src_rst_n;
            assign int_dst_rst_n  = dst_rst_n;
            assign src_rst_busy_i = 1'b0;
            assign dst_rst_busy_i = 1'b0;
            assign src_req_ready  = src_rst_n && !src_wait_ack && !src_resp_valid &&
                                    !(src_req_tog ^ src_ack_sync);
        end
    endgenerate

`ifdef FORMAL
    initial begin
        src_req_tog    = 1'b0;
        src_wait_ack   = 1'b0;
        src_resp_valid = 1'b0;
        src_resp_data  = '0;
        src_timeout    = 1'b0;
        req_hold       = '0;
        resp_hold      = '0;
        dst_state      = DST_IDLE;
        dst_req_valid  = 1'b0;
        dst_req_data   = '0;
        dst_ack_tog    = 1'b0;
    end
`endif

    // Holding registers intentionally have NO async reset (handshake-qualified).
    always_ff @(posedge src_clk) begin
        if (src_req_valid && src_req_ready) begin
            req_hold <= src_req_data;
        end
    end

    generate
        if (TIMEOUT_W > 0) begin : gen_timeout
            logic [EFF_TO_W-1:0] to_cnt;
            always_ff @(posedge src_clk or negedge int_src_rst_n) begin
                if (!int_src_rst_n) begin
                    to_cnt      <= '0;
                    src_timeout <= 1'b0;
                end else if (src_req_valid && src_req_ready) begin
                    to_cnt      <= '0;
                    src_timeout <= 1'b0;
                end else if (src_wait_ack && (src_req_tog ^ src_ack_sync)) begin
                    if (to_cnt == {EFF_TO_W{1'b1}}) begin
                        src_timeout <= 1'b1;
                    end else begin
                        to_cnt <= to_cnt + EFF_TO_W'(1);
                    end
                end else begin
                    to_cnt <= '0;
                end
            end
        end else begin : gen_no_timeout
            assign src_timeout = 1'b0;
        end
    endgenerate

    always_ff @(posedge src_clk or negedge int_src_rst_n) begin
        if (!int_src_rst_n) begin
            src_req_tog    <= 1'b0;
            src_wait_ack   <= 1'b0;
            src_resp_valid <= 1'b0;
            src_resp_data  <= '0;
        end else begin
            if (src_req_valid && src_req_ready) begin
                src_req_tog  <= ~src_req_tog;
                src_wait_ack <= 1'b1;
            end else if (src_wait_ack && !(src_req_tog ^ src_ack_sync)) begin
                src_wait_ack   <= 1'b0;
                src_resp_valid <= 1'b1;
                src_resp_data  <= resp_hold;
            end else if (src_resp_valid && src_resp_ready) begin
                src_resp_valid <= 1'b0;
            end
        end
    end

    // Forward request toggle: src_clk -> dst_clk
    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_req_sync (
        .dst_clk   (dst_clk),
        .dst_rst_n (int_dst_rst_n),
        .d_async   (src_req_tog),
        .q_sync    (dst_req_sync)
    );

    assign dst_req_pending = dst_req_sync ^ dst_ack_tog;
    assign dst_resp_ready  = (dst_state == DST_WAIT_RESP) && int_dst_rst_n;

    always_ff @(posedge dst_clk) begin
        if ((dst_state == DST_WAIT_RESP) && dst_resp_valid) begin
            resp_hold <= dst_resp_data;
        end
    end

    always_ff @(posedge dst_clk or negedge int_dst_rst_n) begin
        if (!int_dst_rst_n) begin
            dst_state     <= DST_IDLE;
            dst_req_valid <= 1'b0;
            dst_req_data  <= '0;
            dst_ack_tog   <= 1'b0;
        end else begin
            unique case (dst_state)
                DST_IDLE: begin
                    dst_req_valid <= 1'b0;
                    if (dst_req_pending) begin
                        dst_req_valid <= 1'b1;
                        dst_req_data  <= req_hold;
                        dst_state     <= DST_WAIT_REQ;
                    end
                end
                DST_WAIT_REQ: begin
                    if (dst_req_valid && dst_req_ready) begin
                        dst_req_valid <= 1'b0;
                        dst_state     <= DST_WAIT_RESP;
                    end
                end
                DST_WAIT_RESP: begin
                    if (dst_resp_valid) begin
                        dst_ack_tog <= dst_req_sync;
                        dst_state   <= DST_IDLE;
                    end
                end
                default: dst_state <= DST_IDLE;
            endcase
        end
    end

    // Feedback acknowledge toggle: dst_clk -> src_clk
    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_ack_sync (
        .dst_clk   (src_clk),
        .dst_rst_n (int_src_rst_n),
        .d_async   (dst_ack_tog),
        .q_sync    (src_ack_sync)
    );
endmodule
