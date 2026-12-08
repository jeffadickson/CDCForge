// =============================================================================
// CDCForge — Glitch-Free Dual-Clock Multiplexer (`cdcforge_clk_mux`)
// =============================================================================
// Closed-loop break-before-make glitch-free clock switch:
//   - Synchronized reset bridges (`u_rst_a`, `u_rst_b`) ensure async assert and
//     glitch-free synchronous deassertion into both `clk_a` and `clk_b` domains,
//     eliminating async reset recovery/removal timing hazards.
//   - Positive-edge `cdcforge_sync_ff` chains synchronize `sel_a_in` / `sel_b_in`
//     (cross-interlocked with BOTH opposing `en_*_neg` and `en_*_pos`).
//   - Negative-edge gating FFs (`en_a_neg`, `en_b_neg`) update strictly when
//     their respective clock is LOW (`ASYNC_RST_GATE = 1'b0` default): even
//     unilateral `!rst_a_n` / `!rst_b_n` assertion disables the clock leg cleanly
//     on its next falling edge without chopping an active high pulse.
//     (Set `ASYNC_RST_GATE = 1'b1` only when stopped-clock async clear is
//     needed AND downstream consumers of `clk_out` are already held in reset;
//     in default `ASYNC_RST_GATE = 1'b0`, toggle each clock at least 1 cycle
//     under reset before deasserting reset in ASIC simulation.)
//   - When `USE_VENDOR_BUF = 1` and `VENDOR == "XILINX"`, `BUFGCTRL` is driven
//     directly by the mutually exclusive negedge-qualified `en_a_neg` /
//     `en_b_neg` enables (`IGNORE0 = 0`, `IGNORE1 = 0`, `PRESELECT = FALSE`),
//     keeping `en_a_out`, `en_b_out`, and `switch_busy` cycle-accurate with
//     the dedicated clock buffer and glitch-free on global clock routing.
// =============================================================================
module cdcforge_clk_mux #(
    parameter int    STAGES         = 2,
    parameter string VENDOR         = "GENERIC",
    parameter bit    USE_VENDOR_BUF = 1'b0,
    parameter bit    ASYNC_RST_GATE = 1'b0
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
    localparam int EFF_STAGES = (STAGES < 2) ? 2 : STAGES;

    logic rst_a_pos_n;
    logic rst_b_pos_n;
    logic sel_a_in;
    logic sel_b_in;
    logic en_a_pos;
    logic en_b_pos;
    logic en_a_neg;
    logic en_b_neg;

    // Synchronize async reset deassertion onto positive clock edges
    cdcforge_reset_sync #(
        .STAGES (EFF_STAGES),
        .VENDOR (VENDOR)
    ) u_rst_a (
        .dst_clk (clk_a),
        .arst_n  (rst_a_n),
        .srst_n  (rst_a_pos_n)
    );

    cdcforge_reset_sync #(
        .STAGES (EFF_STAGES),
        .VENDOR (VENDOR)
    ) u_rst_b (
        .dst_clk (clk_b),
        .arst_n  (rst_b_n),
        .srst_n  (rst_b_pos_n)
    );

    // Cross-interlock both negedge AND posedge states of the opposing leg so
    // an active high half-cycle transition cannot overlap if `sel` changes early.
    assign sel_a_in = rst_a_pos_n && !sel && !en_b_neg && !en_b_pos;
    assign sel_b_in = rst_b_pos_n &&  sel && !en_a_neg && !en_a_pos;

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (EFF_STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_sync_a (
        .dst_clk   (clk_a),
        .dst_rst_n (rst_a_pos_n),
        .d_async   (sel_a_in),
        .q_sync    (en_a_pos)
    );

    cdcforge_sync_ff #(
        .WIDTH    (1),
        .STAGES   (EFF_STAGES),
        .INIT_VAL (1'b0),
        .VENDOR   (VENDOR)
    ) u_sync_b (
        .dst_clk   (clk_b),
        .dst_rst_n (rst_b_pos_n),
        .d_async   (sel_b_in),
        .q_sync    (en_b_pos)
    );

`ifdef FORMAL
    initial begin
        en_a_neg = 1'b0;
        en_b_neg = 1'b0;
    end
`endif

    generate
        if (ASYNC_RST_GATE) begin : gen_async_en_rst
            // Synchronized negedge reset release avoids async recovery hazards
            (* ASYNC_REG = (VENDOR == "XILINX") ? "TRUE" : "FALSE",
               SHREG_EXTRACT = "NO",
               syn_preserve = 1 *)
            logic [EFF_STAGES-1:0] rst_a_neg_pipe;
            (* ASYNC_REG = (VENDOR == "XILINX") ? "TRUE" : "FALSE",
               SHREG_EXTRACT = "NO",
               syn_preserve = 1 *)
            logic [EFF_STAGES-1:0] rst_b_neg_pipe;
            logic rst_a_neg_n;
            logic rst_b_neg_n;

`ifdef FORMAL
            initial begin
                rst_a_neg_pipe = '0;
                rst_b_neg_pipe = '0;
            end
`endif

            always_ff @(negedge clk_a or negedge rst_a_n) begin
                if (!rst_a_n) rst_a_neg_pipe <= '0;
                else          rst_a_neg_pipe <= {rst_a_neg_pipe[EFF_STAGES-2:0], 1'b1};
            end

            always_ff @(negedge clk_b or negedge rst_b_n) begin
                if (!rst_b_n) rst_b_neg_pipe <= '0;
                else          rst_b_neg_pipe <= {rst_b_neg_pipe[EFF_STAGES-2:0], 1'b1};
            end

            assign rst_a_neg_n = rst_a_neg_pipe[EFF_STAGES-1];
            assign rst_b_neg_n = rst_b_neg_pipe[EFF_STAGES-1];

            always_ff @(negedge clk_a or negedge rst_a_neg_n) begin
                if (!rst_a_neg_n) en_a_neg <= 1'b0;
                else              en_a_neg <= en_a_pos;
            end

            always_ff @(negedge clk_b or negedge rst_b_neg_n) begin
                if (!rst_b_neg_n) en_b_neg <= 1'b0;
                else              en_b_neg <= en_b_pos;
            end
        end else begin : gen_sync_en_rst
            // Glitch-free synchronous negedge shutdown: unilateral `!rst_*_n`
            // clears `en_*_pos` immediately and deasserts `en_*_neg` cleanly on
            // the next falling edge of `clk_*` with zero runt pulses on `clk_out`.
            always_ff @(negedge clk_a) begin
                if (!rst_a_pos_n) en_a_neg <= 1'b0;
                else              en_a_neg <= en_a_pos;
            end

            always_ff @(negedge clk_b) begin
                if (!rst_b_pos_n) en_b_neg <= 1'b0;
                else              en_b_neg <= en_b_pos;
            end
        end
    endgenerate

    assign en_a_out    = en_a_neg;
    assign en_b_out    = en_b_neg;
    assign switch_busy = sel ? (!en_b_neg || en_a_neg || en_a_pos)
                             : (!en_a_neg || en_b_neg || en_b_pos);

    generate
        if (USE_VENDOR_BUF && (VENDOR == "XILINX")) begin : gen_xilinx_bufgctrl
            BUFGCTRL #(
                .INIT_OUT     (0),
                .PRESELECT_I0 ("FALSE"),
                .PRESELECT_I1 ("FALSE")
            ) u_bufgmux (
                .I0      (clk_a),
                .I1      (clk_b),
                .S0      (en_a_neg),
                .S1      (en_b_neg),
                .CE0     (1'b1),
                .CE1     (1'b1),
                .IGNORE0 (1'b0),
                .IGNORE1 (1'b0),
                .O       (clk_out)
            );
        end else begin : gen_rtl_clk_mux
            assign clk_out = (clk_a & en_a_neg) | (clk_b & en_b_neg);
        end
    endgenerate
endmodule
