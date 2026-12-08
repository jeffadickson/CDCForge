// =============================================================================
// CDCForge — BRAM-Inferable Sync-Read Dual-Clock Async FIFO with Levels
// =============================================================================
// Extends Cummings Style #1 (`cdcforge_async_fifo`) for deep FPGA Block RAM:
//   - Synchronous read (`bram_q <= mem[raddr]`) maps cleanly to true dual-port
//     BRAM (`(* ram_style = "block", syn_ramstyle = "block_ram" *)`).
//   - Built-in 1-entry FWFT output prefetch stage (`out_valid` + `bram_q`)
//     delivers zero-bubble First-Word-Fall-Through `rdata` / `!rempty`.
//   - Exposes synchronized occupancy levels (`wlevel`, `rlevel`) and
//     programmable `walmost_full` / `ralmost_empty` flags.
//   - Supports `COORD_RST = 0` (shared root reset) or `COORD_RST = 1`.
//   - Note for VENDOR = "RTG4": Block-RAM contents do not have silicon TMR;
//     enable CoreECC / SECDED wrappers at system level for spaceflight SEU.
// =============================================================================
module cdcforge_bram_fifo #(
    parameter int    DATA_W              = 16,
    parameter int    ADDR_W              = 4,   // Depth = 2^ADDR_W
    parameter int    STAGES              = 2,
    parameter int    ALMOST_FULL_THRESH  = (1 << ADDR_W) - ((ADDR_W >= 2) ? (1 << (ADDR_W - 2)) : 1),
    parameter int    ALMOST_EMPTY_THRESH = (ADDR_W >= 2) ? (1 << (ADDR_W - 2)) : 1,
    parameter string VENDOR              = "GENERIC",
    parameter bit    COORD_RST           = 1'b0
) (
    // Write clock domain
    input  logic              wclk,
    input  logic              wrst_n,
    input  logic              winc,
    input  logic [DATA_W-1:0] wdata,
    output logic              wfull,
    output logic              walmost_full,
    output logic [ADDR_W:0]   wlevel,

    // Read clock domain
    input  logic              rclk,
    input  logic              rrst_n,
    input  logic              rinc,
    output logic [DATA_W-1:0] rdata,
    output logic              rempty,
    output logic              ralmost_empty,
    output logic [ADDR_W:0]   rlevel
);
    localparam int DEPTH = 1 << ADDR_W;

    logic              int_wrst_n;
    logic              int_rrst_n;
    logic              wrst_busy_i;
    logic              rrst_busy_i;

    logic [ADDR_W:0]   wbin, wbin_next;
    logic [ADDR_W:0]   wptr, wgray_next;
    logic [ADDR_W:0]   wq2_rptr;
    logic [ADDR_W:0]   wq2_rbin;
    logic              wfull_val;

    logic [ADDR_W:0]   rbin, rbin_next;
    logic [ADDR_W:0]   rptr, rgray_next;
    logic [ADDR_W:0]   rq2_wptr;
    logic [ADDR_W:0]   rq2_wbin;
    logic              bram_empty_val;
    logic              bram_empty;
    logic              bram_rd_en;
    logic              out_valid;

    logic [ADDR_W-1:0] waddr;
    logic [ADDR_W-1:0] raddr;

    (* ram_style = "block", syn_ramstyle = "block_ram" *)
    logic [DATA_W-1:0] mem [0:DEPTH-1];
    logic [DATA_W-1:0] bram_q;

    generate
        if (COORD_RST) begin : gen_coord_rst
            cdcforge_dual_reset_sync #(
                .STAGES (STAGES),
                .VENDOR (VENDOR)
            ) u_coord_rst (
                .src_clk      (wclk),
                .src_arst_n   (wrst_n),
                .src_srst_n   (int_wrst_n),
                .src_rst_busy (wrst_busy_i),
                .dst_clk      (rclk),
                .dst_arst_n   (rrst_n),
                .dst_srst_n   (int_rrst_n),
                .dst_rst_busy (rrst_busy_i)
            );
        end else begin : gen_direct_rst
            assign int_wrst_n  = wrst_n;
            assign int_rrst_n  = rrst_n;
            assign wrst_busy_i = 1'b0;
            assign rrst_busy_i = 1'b0;
        end
    endgenerate

    assign waddr = wbin[ADDR_W-1:0];
    assign raddr = rbin[ADDR_W-1:0];

`ifdef FORMAL
    initial begin
        wbin       = '0;
        wptr       = '0;
        wfull      = 1'b1;
        rbin       = '0;
        rptr       = '0;
        bram_empty = 1'b1;
        out_valid  = 1'b0;
        bram_q     = '0;
    end
`endif

    // Write port
    always_ff @(posedge wclk) begin
        if (winc && !wfull) begin
            mem[waddr] <= wdata;
        end
    end

    assign wbin_next  = wbin + {{ADDR_W{1'b0}}, (winc && !wfull)};
    assign wgray_next = (wbin_next >> 1) ^ wbin_next;

    generate
        if (ADDR_W == 1) begin : gen_full_aw1
            assign wfull_val = (wgray_next == ~wq2_rptr);
        end else begin : gen_full_awn
            assign wfull_val = (wgray_next == {~wq2_rptr[ADDR_W:ADDR_W-1], wq2_rptr[ADDR_W-2:0]});
        end
    endgenerate

    always_ff @(posedge wclk or negedge int_wrst_n) begin
        if (!int_wrst_n) begin
            wbin  <= '0;
            wptr  <= '0;
            wfull <= 1'b1;
        end else if (COORD_RST && wrst_busy_i) begin
            wbin  <= '0;
            wptr  <= '0;
            wfull <= 1'b1;
        end else begin
            wbin  <= wbin_next;
            wptr  <= wgray_next;
            wfull <= wfull_val;
        end
    end

    // Synchronous BRAM read + 1-entry FWFT output stage (`bram_q` == `rdata`)
    assign bram_rd_en     = !bram_empty && (!out_valid || rinc) && !(COORD_RST && rrst_busy_i);
    assign rbin_next      = rbin + {{ADDR_W{1'b0}}, bram_rd_en};
    assign rgray_next     = (rbin_next >> 1) ^ rbin_next;
    assign bram_empty_val = (rgray_next == rq2_wptr);

    always_ff @(posedge rclk) begin
        if (bram_rd_en) begin
            bram_q <= mem[raddr];
        end
    end

    always_ff @(posedge rclk or negedge int_rrst_n) begin
        if (!int_rrst_n) begin
            rbin       <= '0;
            rptr       <= '0;
            bram_empty <= 1'b1;
            out_valid  <= 1'b0;
        end else if (COORD_RST && rrst_busy_i) begin
            rbin       <= '0;
            rptr       <= '0;
            bram_empty <= 1'b1;
            out_valid  <= 1'b0;
        end else begin
            rbin       <= rbin_next;
            rptr       <= rgray_next;
            bram_empty <= bram_empty_val;
            if (bram_rd_en) begin
                out_valid <= 1'b1;
            end else if (rinc) begin
                out_valid <= 1'b0;
            end
        end
    end

    assign rdata  = bram_q;
    assign rempty = !out_valid || (COORD_RST && rrst_busy_i);

    // Gray pointer synchronizers
    cdcforge_sync_ff #(
        .WIDTH    (ADDR_W + 1),
        .STAGES   (STAGES),
        .INIT_VAL ('0),
        .VENDOR   (VENDOR)
    ) u_sync_w2r (
        .dst_clk   (rclk),
        .dst_rst_n (int_rrst_n),
        .d_async   (wptr),
        .q_sync    (rq2_wptr)
    );

    cdcforge_sync_ff #(
        .WIDTH    (ADDR_W + 1),
        .STAGES   (STAGES),
        .INIT_VAL ('0),
        .VENDOR   (VENDOR)
    ) u_sync_r2w (
        .dst_clk   (wclk),
        .dst_rst_n (int_wrst_n),
        .d_async   (rptr),
        .q_sync    (wq2_rptr)
    );

    // Gray -> binary conversions for occupancy telemetry
    always_comb begin
        wq2_rbin[ADDR_W] = wq2_rptr[ADDR_W];
        rq2_wbin[ADDR_W] = rq2_wptr[ADDR_W];
        for (int i = ADDR_W - 1; i >= 0; i--) begin
            wq2_rbin[i] = wq2_rbin[i+1] ^ wq2_rptr[i];
            rq2_wbin[i] = rq2_wbin[i+1] ^ rq2_wptr[i];
        end
    end

    assign wlevel        = wbin - wq2_rbin;
    assign walmost_full  = wfull || (int'(wlevel) >= ALMOST_FULL_THRESH);
    assign rlevel        = (rq2_wbin - rbin) + {{ADDR_W{1'b0}}, out_valid};
    assign ralmost_empty = rempty || (int'(rlevel) <= ALMOST_EMPTY_THRESH);
endmodule
