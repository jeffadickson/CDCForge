// =============================================================================
// CDCForge — AXI4-Lite Master/Slave Clock Domain Crossing Bridge (`cdcforge_axil_cdc`)
// =============================================================================
// Serializes AXI4-Lite read & write transactions cleanly across asynchronous
// clock domains using `cdcforge_req_resp`:
//   - Slave interface accepts AW+W write or AR read when bridge is idle.
//   - Issues full atomic AXI4-Lite AW+W+B (write) or AR+R (read) sequence on
//     the destination clock domain (`m_axil_*`).
//   - Returns BRESP or {RDATA, RRESP} cleanly to `s_axil_*` with strict
//     AXI4-Lite VALID/DATA stability under `BREADY`/`RREADY` backpressure.
//   - Supports optional `TIMEOUT_W > 0` watchdog (`s_axil_timeout`) & `COORD_RST`.
// =============================================================================
module cdcforge_axil_cdc #(
    parameter int    ADDR_W    = 16,
    parameter int    DATA_W    = 32,
    parameter int    STAGES    = 2,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0,
    parameter int    TIMEOUT_W = 0,
    parameter int    STRB_W    = (DATA_W / 8 > 0) ? (DATA_W / 8) : 1
) (
    // Slave side (CPU / Upstream domain)
    input  logic                  s_axil_aclk,
    input  logic                  s_axil_aresetn,
    input  logic [ADDR_W-1:0]     s_axil_awaddr,
    input  logic                  s_axil_awvalid,
    output logic                  s_axil_awready,
    input  logic [DATA_W-1:0]     s_axil_wdata,
    input  logic [STRB_W-1:0]     s_axil_wstrb,
    input  logic                  s_axil_wvalid,
    output logic                  s_axil_wready,
    output logic [1:0]            s_axil_bresp,
    output logic                  s_axil_bvalid,
    input  logic                  s_axil_bready,
    input  logic [ADDR_W-1:0]     s_axil_araddr,
    input  logic                  s_axil_arvalid,
    output logic                  s_axil_arready,
    output logic [DATA_W-1:0]     s_axil_rdata,
    output logic [1:0]            s_axil_rresp,
    output logic                  s_axil_rvalid,
    input  logic                  s_axil_rready,
    output logic                  s_axil_timeout,

    // Master side (Remote Peripheral domain)
    input  logic                  m_axil_aclk,
    input  logic                  m_axil_aresetn,
    output logic [ADDR_W-1:0]     m_axil_awaddr,
    output logic                  m_axil_awvalid,
    input  logic                  m_axil_awready,
    output logic [DATA_W-1:0]     m_axil_wdata,
    output logic [STRB_W-1:0]     m_axil_wstrb,
    output logic                  m_axil_wvalid,
    input  logic                  m_axil_wready,
    input  logic [1:0]            m_axil_bresp,
    input  logic                  m_axil_bvalid,
    output logic                  m_axil_bready,
    output logic [ADDR_W-1:0]     m_axil_araddr,
    output logic                  m_axil_arvalid,
    input  logic                  m_axil_arready,
    input  logic [DATA_W-1:0]     m_axil_rdata,
    input  logic [1:0]            m_axil_rresp,
    input  logic                  m_axil_rvalid,
    output logic                  m_axil_rready
);
    // Request payload: {is_write, addr, wdata, wstrb}
    localparam int REQ_W  = 1 + ADDR_W + DATA_W + STRB_W;
    // Response payload: {rdata, resp}
    localparam int RESP_W = DATA_W + 2;

    logic              int_s_rst_n;
    logic              int_m_rst_n;
    logic              s_rst_busy_i;
    logic              m_rst_busy_i;

    logic              br_src_req_valid;
    logic              br_src_req_ready;
    logic [REQ_W-1:0]  br_src_req_data;
    logic              br_src_resp_valid;
    logic              br_src_resp_ready;
    logic [RESP_W-1:0] br_src_resp_data;

    logic              br_dst_req_valid;
    logic              br_dst_req_ready;
    logic [REQ_W-1:0]  br_dst_req_data;
    logic              br_dst_resp_valid;
    logic              br_dst_resp_ready;
    logic [RESP_W-1:0] br_dst_resp_data;

    generate
        if (COORD_RST) begin : gen_coord_rst
            cdcforge_dual_reset_sync #(
                .STAGES (STAGES),
                .VENDOR (VENDOR)
            ) u_coord_rst (
                .src_clk      (s_axil_aclk),
                .src_arst_n   (s_axil_aresetn),
                .src_srst_n   (int_s_rst_n),
                .src_rst_busy (s_rst_busy_i),
                .dst_clk      (m_axil_aclk),
                .dst_arst_n   (m_axil_aresetn),
                .dst_srst_n   (int_m_rst_n),
                .dst_rst_busy (m_rst_busy_i)
            );
        end else begin : gen_direct_rst
            assign int_s_rst_n  = s_axil_aresetn;
            assign int_m_rst_n  = m_axil_aresetn;
            assign s_rst_busy_i = 1'b0;
            assign m_rst_busy_i = 1'b0;
        end
    endgenerate

    // -------------------------------------------------------------------------
    // Source-domain AXI4-Lite Slave FSM (decoupled AW / W / AR buffers)
    // -------------------------------------------------------------------------
    typedef enum logic [1:0] {
        S_IDLE      = 2'b00,
        S_WAIT_WR   = 2'b01,
        S_WAIT_RD   = 2'b10,
        S_DRAIN_TO  = 2'b11
    } src_state_e;
    src_state_e s_state;

    logic              aw_held;
    logic [ADDR_W-1:0] aw_addr_reg;
    logic              w_held;
    logic [DATA_W-1:0] w_data_reg;
    logic [STRB_W-1:0] w_strb_reg;
    logic              rd_held;
    logic [ADDR_W-1:0] ar_addr_reg;
    logic              last_was_wr;

    logic can_launch;
    logic launch_wr;
    logic launch_rd;

    // Decoupled registered READY signals (no combinational VALID -> READY paths;
    // AW and W may arrive in either order on any clock cycle).
    assign s_axil_awready = int_s_rst_n && !(COORD_RST && s_rst_busy_i) && !aw_held;
    assign s_axil_wready  = int_s_rst_n && !(COORD_RST && s_rst_busy_i) && !w_held;
    assign s_axil_arready = int_s_rst_n && !(COORD_RST && s_rst_busy_i) && !rd_held;

    assign can_launch = (s_state == S_IDLE) && br_src_req_ready && !s_axil_bvalid && !s_axil_rvalid &&
                        !(COORD_RST && s_rst_busy_i);
    // Round-robin fairness between pending complete writes (AW+W) and pending reads (AR)
    assign launch_wr  = can_launch && aw_held && w_held && (!rd_held || !last_was_wr);
    assign launch_rd  = can_launch && rd_held && (!(aw_held && w_held) || last_was_wr);

    assign br_src_req_valid = launch_wr || launch_rd;
    assign br_src_req_data  = launch_wr ?
        {1'b1, aw_addr_reg, w_data_reg, w_strb_reg} :
        {1'b0, ar_addr_reg, {DATA_W{1'b0}}, {STRB_W{1'b0}}};

    assign br_src_resp_ready = (s_state == S_DRAIN_TO) ||
                               (((s_state == S_WAIT_WR) || (s_state == S_WAIT_RD)) &&
                                !s_axil_bvalid && !s_axil_rvalid);

`ifdef FORMAL
    initial begin
        s_state       = S_IDLE;
        aw_held       = 1'b0;
        aw_addr_reg   = '0;
        w_held        = 1'b0;
        w_data_reg    = '0;
        w_strb_reg    = '0;
        rd_held       = 1'b0;
        ar_addr_reg   = '0;
        last_was_wr   = 1'b0;
        s_axil_bvalid = 1'b0;
        s_axil_bresp  = 2'b00;
        s_axil_rvalid = 1'b0;
        s_axil_rdata  = '0;
        s_axil_rresp  = 2'b00;
    end
`endif

    always_ff @(posedge s_axil_aclk or negedge int_s_rst_n) begin
        if (!int_s_rst_n) begin
            s_state       <= S_IDLE;
            aw_held       <= 1'b0;
            aw_addr_reg   <= '0;
            w_held        <= 1'b0;
            w_data_reg    <= '0;
            w_strb_reg    <= '0;
            rd_held       <= 1'b0;
            ar_addr_reg   <= '0;
            last_was_wr   <= 1'b0;
            s_axil_bvalid <= 1'b0;
            s_axil_bresp  <= 2'b00;
            s_axil_rvalid <= 1'b0;
            s_axil_rdata  <= '0;
            s_axil_rresp  <= 2'b00;
        end else if (COORD_RST && s_rst_busy_i) begin
            s_state       <= S_IDLE;
            aw_held       <= 1'b0;
            aw_addr_reg   <= '0;
            w_held        <= 1'b0;
            w_data_reg    <= '0;
            w_strb_reg    <= '0;
            rd_held       <= 1'b0;
            ar_addr_reg   <= '0;
            last_was_wr   <= 1'b0;
            s_axil_bvalid <= 1'b0;
            s_axil_bresp  <= 2'b00;
            s_axil_rvalid <= 1'b0;
            s_axil_rdata  <= '0;
            s_axil_rresp  <= 2'b00;
        end else begin
            if (launch_wr)      last_was_wr <= 1'b1;
            else if (launch_rd) last_was_wr <= 1'b0;
            if (s_axil_awvalid && s_axil_awready) begin
                aw_held     <= 1'b1;
                aw_addr_reg <= s_axil_awaddr;
            end else if (launch_wr) begin
                aw_held <= 1'b0;
            end

            if (s_axil_wvalid && s_axil_wready) begin
                w_held     <= 1'b1;
                w_data_reg <= s_axil_wdata;
                w_strb_reg <= s_axil_wstrb;
            end else if (launch_wr) begin
                w_held <= 1'b0;
            end

            if (s_axil_arvalid && s_axil_arready) begin
                rd_held     <= 1'b1;
                ar_addr_reg <= s_axil_araddr;
            end else if (launch_rd) begin
                rd_held <= 1'b0;
            end

            if (s_axil_bvalid && s_axil_bready) s_axil_bvalid <= 1'b0;
            if (s_axil_rvalid && s_axil_rready) s_axil_rvalid <= 1'b0;

            unique case (s_state)
                S_IDLE: begin
                    if (launch_wr)      s_state <= S_WAIT_WR;
                    else if (launch_rd) s_state <= S_WAIT_RD;
                end
                S_WAIT_WR: begin
                    if (br_src_resp_valid && br_src_resp_ready) begin
                        s_axil_bvalid <= 1'b1;
                        s_axil_bresp  <= br_src_resp_data[1:0];
                        s_state       <= S_IDLE;
                    end else if (s_axil_timeout && !s_axil_bvalid && !s_axil_rvalid) begin
                        // Emit SLVERR and transition to S_DRAIN_TO so upstream CPU never hangs.
                        s_axil_bvalid <= 1'b1;
                        s_axil_bresp  <= 2'b10;
                        s_state       <= S_DRAIN_TO;
                    end
                end
                S_WAIT_RD: begin
                    if (br_src_resp_valid && br_src_resp_ready) begin
                        s_axil_rvalid <= 1'b1;
                        s_axil_rdata  <= br_src_resp_data[2 +: DATA_W];
                        s_axil_rresp  <= br_src_resp_data[1:0];
                        s_state       <= S_IDLE;
                    end else if (s_axil_timeout && !s_axil_bvalid && !s_axil_rvalid) begin
                        s_axil_rvalid <= 1'b1;
                        s_axil_rdata  <= '0;
                        s_axil_rresp  <= 2'b10;
                        s_state       <= S_DRAIN_TO;
                    end
                end
                S_DRAIN_TO: begin
                    // Discard any late destination response for the timed-out transaction.
                    if (br_src_resp_valid && br_src_resp_ready) begin
                        s_state <= S_IDLE;
                    end
                end
                default: s_state <= S_IDLE;
            endcase
        end
    end

    // -------------------------------------------------------------------------
    // Underlying Formally Verified Bidirectional CDC Request/Response Bridge
    // (COORD_RST handled once at top level so slave, master, & bridge reset atomically.)
    // -------------------------------------------------------------------------
    cdcforge_req_resp #(
        .REQ_W     (REQ_W),
        .RESP_W    (RESP_W),
        .STAGES    (STAGES),
        .VENDOR    (VENDOR),
        .COORD_RST (1'b0),
        .TIMEOUT_W (TIMEOUT_W)
    ) u_req_resp (
        .src_clk        (s_axil_aclk),
        .src_rst_n      (int_s_rst_n),
        .src_req_valid  (br_src_req_valid),
        .src_req_ready  (br_src_req_ready),
        .src_req_data   (br_src_req_data),
        .src_resp_valid (br_src_resp_valid),
        .src_resp_ready (br_src_resp_ready),
        .src_resp_data  (br_src_resp_data),
        .src_timeout    (s_axil_timeout),

        .dst_clk        (m_axil_aclk),
        .dst_rst_n      (int_m_rst_n),
        .dst_req_valid  (br_dst_req_valid),
        .dst_req_ready  (br_dst_req_ready),
        .dst_req_data   (br_dst_req_data),
        .dst_resp_valid (br_dst_resp_valid),
        .dst_resp_ready (br_dst_resp_ready),
        .dst_resp_data  (br_dst_resp_data)
    );

    // -------------------------------------------------------------------------
    // Destination-domain AXI4-Lite Master FSM
    // -------------------------------------------------------------------------
    typedef enum logic [1:0] {
        M_IDLE       = 2'b00,
        M_WRITE      = 2'b01,
        M_READ       = 2'b10,
        M_SEND_RESP  = 2'b11
    } dst_state_e;
    dst_state_e m_state;

    logic               req_is_write;
    logic [ADDR_W-1:0]  req_addr;
    logic [DATA_W-1:0]  req_wdata;
    logic [STRB_W-1:0]  req_wstrb;

    assign {req_is_write, req_addr, req_wdata, req_wstrb} = br_dst_req_data;
    assign br_dst_req_ready = (m_state == M_IDLE) && int_m_rst_n && !(COORD_RST && m_rst_busy_i);

    assign m_axil_awaddr = req_addr;
    assign m_axil_wdata  = req_wdata;
    assign m_axil_wstrb  = req_wstrb;
    assign m_axil_araddr = req_addr;

    assign m_axil_bready = (m_state == M_WRITE) && !m_axil_awvalid && !m_axil_wvalid;
    assign m_axil_rready = (m_state == M_READ)  && !m_axil_arvalid;

`ifdef FORMAL
    initial begin
        m_state           = M_IDLE;
        m_axil_awvalid    = 1'b0;
        m_axil_wvalid     = 1'b0;
        m_axil_arvalid    = 1'b0;
        br_dst_resp_valid = 1'b0;
        br_dst_resp_data  = '0;
    end
`endif

    always_ff @(posedge m_axil_aclk or negedge int_m_rst_n) begin
        if (!int_m_rst_n) begin
            m_state           <= M_IDLE;
            m_axil_awvalid    <= 1'b0;
            m_axil_wvalid     <= 1'b0;
            m_axil_arvalid    <= 1'b0;
            br_dst_resp_valid <= 1'b0;
            br_dst_resp_data  <= '0;
        end else if (COORD_RST && m_rst_busy_i) begin
            m_state           <= M_IDLE;
            m_axil_awvalid    <= 1'b0;
            m_axil_wvalid     <= 1'b0;
            m_axil_arvalid    <= 1'b0;
            br_dst_resp_valid <= 1'b0;
            br_dst_resp_data  <= '0;
        end else begin
            unique case (m_state)
                M_IDLE: begin
                    br_dst_resp_valid <= 1'b0;
                    if (br_dst_req_valid && br_dst_req_ready) begin
                        if (req_is_write) begin
                            m_axil_awvalid <= 1'b1;
                            m_axil_wvalid  <= 1'b1;
                            m_state        <= M_WRITE;
                        end else begin
                            m_axil_arvalid <= 1'b1;
                            m_state        <= M_READ;
                        end
                    end
                end
                M_WRITE: begin
                    if (m_axil_awvalid && m_axil_awready) m_axil_awvalid <= 1'b0;
                    if (m_axil_wvalid  && m_axil_wready)  m_axil_wvalid  <= 1'b0;
                    if (!m_axil_awvalid && !m_axil_wvalid && m_axil_bvalid && m_axil_bready) begin
                        br_dst_resp_data  <= {{DATA_W{1'b0}}, m_axil_bresp};
                        br_dst_resp_valid <= 1'b1;
                        m_state           <= M_SEND_RESP;
                    end
                end
                M_READ: begin
                    if (m_axil_arvalid && m_axil_arready) m_axil_arvalid <= 1'b0;
                    if (!m_axil_arvalid && m_axil_rvalid && m_axil_rready) begin
                        br_dst_resp_data  <= {m_axil_rdata, m_axil_rresp};
                        br_dst_resp_valid <= 1'b1;
                        m_state           <= M_SEND_RESP;
                    end
                end
                M_SEND_RESP: begin
                    if (br_dst_resp_valid && br_dst_resp_ready) begin
                        br_dst_resp_valid <= 1'b0;
                        m_state           <= M_IDLE;
                    end
                end
                default: m_state <= M_IDLE;
            endcase
        end
    end
endmodule
