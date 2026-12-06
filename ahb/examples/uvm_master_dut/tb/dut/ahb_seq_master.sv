//------------------------------------------------------------------------------
// ahb_seq_master: a small pipelined AHB-Lite requester used as a DUT.
//
// On `start` it writes `count` 32-bit words of pattern(addr) from `base`, then
// reads them back and compares.  It counts ERROR responses (err_cnt) and read
// data that does not match (mismatch_cnt); errored reads are not compared.
//
// Knobs:
//   burst_en : 16-byte aligned groups of four words go out as INCR4 bursts,
//              everything else as SINGLE.
//   busy_en  : one BUSY cycle before the third beat of every INCR4 burst.
//   idle_gap : IDLE cycles after every burst or single (0 = back to back).
//
// Address and data phases overlap as AHB requires: the next address phase is
// on the bus while the previous transfer's data phase completes, and both
// stall together while HREADY is low.  On an ERROR response the master goes
// on with the next transfer, which AHB-Lite allows.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module ahb_seq_master #(
  parameter int ADDR_W = 16,
  parameter int DATA_W = 32
) (
  input  logic              HCLK,
  input  logic              HRESETn,

  // Control and status
  input  logic              start,
  input  logic [ADDR_W-1:0] base,
  input  logic [7:0]        count,
  input  logic              burst_en,
  input  logic              busy_en,
  input  logic [3:0]        idle_gap,
  output logic              busy,
  output logic              done,
  output logic [15:0]       err_cnt,
  output logic [15:0]       mismatch_cnt,

  // AHB-Lite requester
  output logic [ADDR_W-1:0] HADDR,
  output logic [1:0]        HTRANS,
  output logic              HWRITE,
  output logic [2:0]        HSIZE,
  output logic [2:0]        HBURST,
  output logic [3:0]        HPROT,
  output logic [DATA_W-1:0] HWDATA,
  input  logic [DATA_W-1:0] HRDATA,
  input  logic              HREADY,
  input  logic [1:0]        HRESP
);

  localparam logic [1:0] T_IDLE   = 2'b00;
  localparam logic [1:0] T_BUSY   = 2'b01;
  localparam logic [1:0] T_NONSEQ = 2'b10;
  localparam logic [1:0] T_SEQ    = 2'b11;
  localparam logic [2:0] B_SINGLE = 3'b000;
  localparam logic [2:0] B_INCR4  = 3'b011;

  logic              running;
  logic [ADDR_W-1:0] base_q;
  logic [9:0]        count_q;
  logic [9:0]        issue_i;     // next beat not yet issued as NONSEQ/SEQ
  logic [1:0]        burst_left;  // beats of the current INCR4 still to issue
  logic              busy_done;   // the BUSY of this burst already went out
  logic [3:0]        gap;
  logic [9:0]        ap_idx;      // beat in the address phase on the bus
  logic              dp_valid;
  logic              dp_write;
  logic [9:0]        dp_idx;

  function automatic logic [DATA_W-1:0] pattern(input logic [ADDR_W-1:0] a);
    logic [15:0] a16;
    a16 = 16'(a);
    return DATA_W'({~a16, a16});
  endfunction

  // Writes are beats 0..count-1, reads count..2*count-1, same addresses.
  function automatic logic [ADDR_W-1:0] addr_of(input logic [9:0] i);
    logic [9:0] w;
    w = (i < count_q) ? i : (i - count_q);
    return base_q + ADDR_W'({w, 2'b00});
  endfunction

  logic [9:0] total;
  assign total = {count_q[8:0], 1'b0};

  // Next address phase, from the current bus and state.
  logic [1:0]        n_trans;
  logic [ADDR_W-1:0] n_addr;
  logic              n_write;
  logic [2:0]        n_burst;
  logic [9:0]        n_ap_idx;
  logic [9:0]        n_issue;
  logic [1:0]        n_left;
  logic              n_busy_done;
  logic [3:0]        n_gap;
  logic [9:0]        rem_phase;

  always_comb begin
    n_trans     = T_IDLE;
    n_addr      = HADDR;
    n_write     = HWRITE;
    n_burst     = HBURST;
    n_ap_idx    = ap_idx;
    n_issue     = issue_i;
    n_left      = burst_left;
    n_busy_done = busy_done;
    n_gap       = gap;
    rem_phase   = (issue_i < count_q) ? (count_q - issue_i) : (total - issue_i);

    if ((HTRANS == T_BUSY) ||
        ((burst_left != 0) && !(busy_en && !busy_done && (burst_left == 2'd2)))) begin
      // Next beat of the burst (also the beat a BUSY cycle announced).
      n_trans  = T_SEQ;
      n_addr   = addr_of(issue_i);
      n_ap_idx = issue_i;
      n_issue  = issue_i + 10'd1;
      n_left   = burst_left - 2'd1;
      if (burst_left == 2'd1) n_gap = idle_gap;
    end else if (burst_left != 0) begin
      // BUSY before the third beat; it shows the address of that beat.
      n_trans     = T_BUSY;
      n_addr      = addr_of(issue_i);
      n_ap_idx    = issue_i;
      n_busy_done = 1'b1;
    end else if (gap != 0) begin
      n_gap = gap - 4'd1;
    end else if (issue_i < total) begin
      n_trans     = T_NONSEQ;
      n_addr      = addr_of(issue_i);
      n_write     = (issue_i < count_q);
      n_ap_idx    = issue_i;
      n_issue     = issue_i + 10'd1;
      n_busy_done = 1'b0;
      if (burst_en && (rem_phase >= 10'd4) && (addr_of(issue_i) % ADDR_W'(16) == '0)) begin
        n_burst = B_INCR4;
        n_left  = 2'd3;
      end else begin
        n_burst = B_SINGLE;
        n_left  = 2'd0;
        n_gap   = idle_gap;
      end
    end
  end

  always_ff @(posedge HCLK or negedge HRESETn) begin
    if (!HRESETn) begin
      running      <= 1'b0;
      busy         <= 1'b0;
      done         <= 1'b0;
      err_cnt      <= '0;
      mismatch_cnt <= '0;
      base_q       <= '0;
      count_q      <= '0;
      issue_i      <= '0;
      burst_left   <= '0;
      busy_done    <= 1'b0;
      gap          <= '0;
      ap_idx       <= '0;
      dp_valid     <= 1'b0;
      dp_write     <= 1'b0;
      dp_idx       <= '0;
      HADDR        <= '0;
      HTRANS       <= T_IDLE;
      HWRITE       <= 1'b0;
      HSIZE        <= 3'b010;
      HBURST       <= B_SINGLE;
      HPROT        <= 4'b0011;
      HWDATA       <= '0;
    end else if (!running) begin
      HTRANS <= T_IDLE;
      if (start) begin
        running      <= 1'b1;
        busy         <= 1'b1;
        done         <= 1'b0;
        err_cnt      <= '0;
        mismatch_cnt <= '0;
        base_q       <= base;
        count_q      <= {2'b00, count};
        issue_i      <= '0;
        burst_left   <= '0;
        gap          <= '0;
      end
    end else if (HREADY) begin
      // The data phase in progress completes at this edge.
      if (dp_valid) begin
        if (HRESP != 2'b00) begin  // any non-OKAY response
          err_cnt <= err_cnt + 16'd1;
        end else if (!dp_write && (HRDATA != pattern(addr_of(dp_idx)))) begin
          mismatch_cnt <= mismatch_cnt + 16'd1;
        end
      end
      // The address phase on the bus is accepted and starts its data phase.
      dp_valid <= HTRANS[1];
      dp_write <= HWRITE;
      dp_idx   <= ap_idx;
      if (HTRANS[1]) HWDATA <= HWRITE ? pattern(HADDR) : '0;

      if ((issue_i == total) && (burst_left == 0) && (HTRANS == T_IDLE)) begin
        // Nothing left to issue and the last data phase completes now.
        running <= 1'b0;
        busy    <= 1'b0;
        done    <= 1'b1;
        HTRANS  <= T_IDLE;
      end else begin
        HTRANS     <= n_trans;
        HADDR      <= n_addr;
        HWRITE     <= n_write;
        HBURST     <= n_burst;
        ap_idx     <= n_ap_idx;
        issue_i    <= n_issue;
        burst_left <= n_left;
        busy_done  <= n_busy_done;
        gap        <= n_gap;
      end
    end
  end

endmodule
