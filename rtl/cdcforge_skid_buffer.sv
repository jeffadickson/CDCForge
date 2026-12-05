// =============================================================================
// CDCForge — 2-Entry Registered CDC Skid Buffer (Ping-Pong Gray Slice)
// =============================================================================
// Why a CDC Skid Buffer?
//   - A 1-entry MCP mailbox (`cdcforge_bus_mailbox`) pays a full round-trip
//     sync latency per word (~1 word per 5-6 cycles).
//   - A 2-entry CDC Skid Buffer (depth = 2, 2-bit Gray pointers `00->01->11->10`,
//     zero BRAM, just 2 flip-flop data slots `slot[0:1]`) delivers:
//       * Registered `src_ready` (no combinational path from dst to src)
//       * Registered `dst_valid` and `dst_data` (full timing isolation)
//       * Zero-BRAM footprint (ideal for Gowin GW1N, Lattice iCE40, Actel IGLOO2)
//       * Strict AXI-Stream / ready-valid stability under backpressure
// =============================================================================
module cdcforge_skid_buffer #(
    parameter int    DATA_W    = 16,
    parameter int    STAGES    = 2,
    parameter string VENDOR    = "GENERIC",
    parameter bit    COORD_RST = 1'b0
) (
    input  logic              src_clk,
    input  logic              src_rst_n,
    input  logic              src_valid,
    output logic              src_ready,
    input  logic [DATA_W-1:0] src_data,

    input  logic              dst_clk,
    input  logic              dst_rst_n,
    output logic              dst_valid,
    input  logic              dst_ready,
    output logic [DATA_W-1:0] dst_data
);
    logic              int_src_rst_n;
    logic              int_dst_rst_n;
    logic              src_rst_busy_i;
    logic              dst_rst_busy_i;

    logic [DATA_W-1:0] slot [0:1];

    logic [1:0] wbin, wbin_next;
    logic [1:0] wptr, wgray_next;
    logic [1:0] wq2_rptr;
    logic       wfull, wfull_val;

    logic [1:0] rbin, rbin_next;
    logic [1:0] rptr, rgray_next;
    logic [1:0] rq2_wptr;
    logic       rempty, rempty_val;

    logic       winc, rinc;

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

    assign src_ready = ~wfull;
    assign winc      = src_valid && src_ready;
    assign rinc      = ~rempty && (~dst_valid || dst_ready);

`ifdef FORMAL
    initial begin
        wbin      = 2'b00;
        wptr      = 2'b00;
        wfull     = 1'b1;
        rbin      = 2'b00;
        rptr      = 2'b00;
        rempty    = 1'b1;
        dst_valid = 1'b0;
        dst_data  = '0;
    end
`endif

    // 2-slot flip-flop storage (zero BRAM)
    always_ff @(posedge src_clk) begin
        if (winc) begin
            slot[wbin[0]] <= src_data;
        end
    end

    // Source-domain 2-bit Gray write pointer
    assign wbin_next  = wbin + {1'b0, winc};
    assign wgray_next = {wbin_next[1], wbin_next[1] ^ wbin_next[0]};
    assign wfull_val  = (wgray_next == ~wq2_rptr);

    always_ff @(posedge src_clk or negedge int_src_rst_n) begin
        if (!int_src_rst_n) begin
            wbin  <= 2'b00;
            wptr  <= 2'b00;
            wfull <= 1'b1; // Backpressure upstream (src_ready=0) during reset
        end else if (COORD_RST && src_rst_busy_i) begin
            wbin  <= 2'b00;
            wptr  <= 2'b00;
            wfull <= 1'b1;
        end else begin
            wbin  <= wbin_next;
            wptr  <= wgray_next;
            wfull <= wfull_val;
        end
    end

    // Destination-domain 2-bit Gray read pointer & registered output slice
    assign rbin_next  = rbin + {1'b0, rinc};
    assign rgray_next = {rbin_next[1], rbin_next[1] ^ rbin_next[0]};
    assign rempty_val = (rgray_next == rq2_wptr);

    always_ff @(posedge dst_clk or negedge int_dst_rst_n) begin
        if (!int_dst_rst_n) begin
            rbin      <= 2'b00;
            rptr      <= 2'b00;
            rempty    <= 1'b1;
            dst_valid <= 1'b0;
            dst_data  <= '0;
        end else if (COORD_RST && dst_rst_busy_i) begin
            rbin      <= 2'b00;
            rptr      <= 2'b00;
            rempty    <= 1'b1;
            dst_valid <= 1'b0;
        end else begin
            rbin   <= rbin_next;
            rptr   <= rgray_next;
            rempty <= rempty_val;
            if (rinc) begin
                dst_valid <= 1'b1;
                dst_data  <= slot[rbin[0]];
            end else if (dst_ready) begin
                dst_valid <= 1'b0;
            end
        end
    end

    // Synchronize 2-bit Gray pointers across clock domains
    cdcforge_sync_ff #(
        .WIDTH    (2),
        .STAGES   (STAGES),
        .INIT_VAL (2'b00),
        .VENDOR   (VENDOR)
    ) u_sync_w2r (
        .dst_clk   (dst_clk),
        .dst_rst_n (int_dst_rst_n),
        .d_async   (wptr),
        .q_sync    (rq2_wptr)
    );

    cdcforge_sync_ff #(
        .WIDTH    (2),
        .STAGES   (STAGES),
        .INIT_VAL (2'b00),
        .VENDOR   (VENDOR)
    ) u_sync_r2w (
        .dst_clk   (src_clk),
        .dst_rst_n (int_src_rst_n),
        .d_async   (rptr),
        .q_sync    (wq2_rptr)
    );
endmodule
