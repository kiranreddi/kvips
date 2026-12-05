//------------------------------------------------------------------------------
// axi4_seq_master: a small AXI4 manager used as a DUT.
//
// On `start` it writes `count` full-width words of pattern(addr) from `base`
// as INCR bursts, waits for every write response, then reads the words back
// as INCR bursts and compares.  It counts non-OKAY responses (one per write
// burst, one per read beat) in err_cnt and read data that does not match in
// mismatch_cnt; errored read beats are not compared.
//
// Knobs:
//   blen     : beats per burst, 1-16 (0 counts as 1).  A burst is cut short
//              at the end of the block and at every 4 KB boundary.
//   max_out  : bursts in flight per direction, 1-4.  Burst k uses ID
//              k mod max_out, and an ID is reused only after its response,
//              so responses may come back in any order across IDs and read
//              data may interleave between IDs.
//   throttle : BREADY and RREADY are high only every other cycle.
//   wgap     : WVALID drops for a cycle after every W beat.
//
// AW, W, B, AR and R run independently.  Every VALID stays high with its
// payload unchanged until the matching READY, as AXI requires.  The W data of
// a burst starts after its AW handshake, in AW order.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module axi4_seq_master #(
  parameter int ADDR_W = 32,
  parameter int DATA_W = 64,
  parameter int ID_W   = 4,
  parameter int USER_W = 1
) (
  input  logic              aclk,
  input  logic              areset_n,

  // Control and status
  input  logic              start,
  input  logic [ADDR_W-1:0] base,
  input  logic [9:0]        count,
  input  logic [4:0]        blen,
  input  logic [2:0]        max_out,
  input  logic              throttle,
  input  logic              wgap,
  output logic              busy,
  output logic              done,
  output logic [15:0]       err_cnt,
  output logic [15:0]       mismatch_cnt,

  // AW
  output logic [ID_W-1:0]     awid,
  output logic [ADDR_W-1:0]   awaddr,
  output logic [7:0]          awlen,
  output logic [2:0]          awsize,
  output logic [1:0]          awburst,
  output logic                awlock,
  output logic [3:0]          awcache,
  output logic [2:0]          awprot,
  output logic [3:0]          awqos,
  output logic [3:0]          awregion,
  output logic [USER_W-1:0]   awuser,
  output logic                awvalid,
  input  logic                awready,
  // W
  output logic [DATA_W-1:0]   wdata,
  output logic [DATA_W/8-1:0] wstrb,
  output logic                wlast,
  output logic [USER_W-1:0]   wuser,
  output logic                wvalid,
  input  logic                wready,
  // B
  input  logic [ID_W-1:0]     bid,
  input  logic [1:0]          bresp,
  output logic                bready,
  input  logic                bvalid,
  // AR
  output logic [ID_W-1:0]     arid,
  output logic [ADDR_W-1:0]   araddr,
  output logic [7:0]          arlen,
  output logic [2:0]          arsize,
  output logic [1:0]          arburst,
  output logic                arlock,
  output logic [3:0]          arcache,
  output logic [2:0]          arprot,
  output logic [3:0]          arqos,
  output logic [3:0]          arregion,
  output logic [USER_W-1:0]   aruser,
  output logic                arvalid,
  input  logic                arready,
  // R
  input  logic [ID_W-1:0]     rid,
  input  logic [DATA_W-1:0]   rdata,
  input  logic [1:0]          rresp,
  input  logic                rlast,
  output logic                rready,
  input  logic                rvalid
);

  localparam int BPB  = DATA_W / 8;           // bytes per beat
  localparam int SIZE = $clog2(BPB);
  localparam int NID  = 4;

  typedef enum logic [1:0] { P_IDLE, P_WRITE, P_READ } phase_e;
  phase_e phase;

  logic [ADDR_W-1:0] base_q;
  logic [9:0]        count_q;
  logic [4:0]        blen_q;
  logic [2:0]        nout_q;
  logic              throttle_q, wgap_q;
  logic              tog;                    // for BREADY/RREADY throttling

  function automatic logic [DATA_W-1:0] pattern(input logic [ADDR_W-1:0] a);
    logic [31:0] a32;
    a32 = 32'(a);
    return DATA_W'({~a32, a32});
  endfunction

  // Beats of the next burst starting at word `w`.
  function automatic logic [4:0] burst_beats(input logic [9:0] w);
    logic [11:0]       a12;                // offset inside the 4 KB page
    logic [12:0]       to4k;
    logic [9:0]        rem;
    logic [4:0]        n;
    a12  = 12'(base_q + ADDR_W'(w) * ADDR_W'(BPB));
    to4k = (13'h1000 - {1'b0, a12}) >> SIZE;
    rem  = count_q - w;
    n    = blen_q;
    if (10'(n) > rem)  n = 5'(rem);
    if (13'(n) > to4k) n = 5'(to4k);
    return n;
  endfunction

  function automatic logic [1:0] next_id(input logic [1:0] id);
    return (3'(id) + 3'd1 >= nout_q) ? 2'd0 : (id + 2'd1);
  endfunction

  // ---------------------------------------------------------------- write side
  logic [9:0]        aw_word;               // words already put on AW
  logic [1:0]        aw_nid;                // ID for the next AW
  logic [NID-1:0]    b_pending;             // ID has an AW without its B yet
  // AW-accepted bursts waiting for (or sending) their W data, in AW order.
  logic [ADDR_W-1:0] wf_addr [NID];
  logic [4:0]        wf_len  [NID];
  logic [1:0]        wf_wr, wf_rd;
  logic [2:0]        wf_cnt;
  logic              w_active;
  logic [ADDR_W-1:0] w_addr;
  logic [4:0]        w_left;

  // ----------------------------------------------------------------- read side
  logic [9:0]        ar_word;
  logic [1:0]        ar_nid;
  logic [NID-1:0]    r_pending;
  logic [ADDR_W-1:0] r_addr [NID];          // next beat address per ID

  // Fixed AXI attributes.
  assign awsize   = 3'(SIZE);
  assign awburst  = 2'b01;                  // INCR
  assign awlock   = 1'b0;
  assign awcache  = 4'b0000;
  assign awprot   = 3'b000;
  assign awqos    = 4'b0000;
  assign awregion = 4'b0000;
  assign awuser   = '0;
  assign wstrb    = '1;
  assign wuser    = '0;
  assign arsize   = 3'(SIZE);
  assign arburst  = 2'b01;
  assign arlock   = 1'b0;
  assign arcache  = 4'b0000;
  assign arprot   = 3'b000;
  assign arqos    = 4'b0000;
  assign arregion = 4'b0000;
  assign aruser   = '0;

  assign bready = (phase == P_WRITE) && (!throttle_q || tog);
  assign rready = (phase == P_READ)  && (!throttle_q || tog);

  logic aw_hs, w_hs, b_hs, ar_hs, r_hs;
  assign aw_hs = awvalid && awready;
  assign w_hs  = wvalid && wready;
  assign b_hs  = bvalid && bready;
  assign ar_hs = arvalid && arready;
  assign r_hs  = rvalid && rready;

  logic [4:0] aw_n, ar_n;
  assign aw_n = burst_beats(aw_word);
  assign ar_n = burst_beats(ar_word);

  always_ff @(posedge aclk or negedge areset_n) begin
    if (!areset_n) begin
      phase        <= P_IDLE;
      busy         <= 1'b0;
      done         <= 1'b0;
      err_cnt      <= '0;
      mismatch_cnt <= '0;
      base_q       <= '0;
      count_q      <= '0;
      blen_q       <= 5'd1;
      nout_q       <= 3'd1;
      throttle_q   <= 1'b0;
      wgap_q       <= 1'b0;
      tog          <= 1'b0;
      aw_word      <= '0;
      aw_nid       <= '0;
      b_pending    <= '0;
      wf_wr        <= '0;
      wf_rd        <= '0;
      wf_cnt       <= '0;
      w_active     <= 1'b0;
      w_addr       <= '0;
      w_left       <= '0;
      ar_word      <= '0;
      ar_nid       <= '0;
      r_pending    <= '0;
      awvalid      <= 1'b0;
      awid         <= '0;
      awaddr       <= '0;
      awlen        <= '0;
      wvalid       <= 1'b0;
      wdata        <= '0;
      wlast        <= 1'b0;
      arvalid      <= 1'b0;
      arid         <= '0;
      araddr       <= '0;
      arlen        <= '0;
      for (int i = 0; i < NID; i++) begin
        wf_addr[i] <= '0;
        wf_len[i]  <= '0;
        r_addr[i]  <= '0;
      end
    end else begin
      tog <= ~tog;

      case (phase)
        P_IDLE: begin
          if (start) begin
            phase        <= P_WRITE;
            busy         <= 1'b1;
            done         <= 1'b0;
            err_cnt      <= '0;
            mismatch_cnt <= '0;
            base_q       <= base;
            count_q      <= count;
            blen_q       <= (blen == 0) ? 5'd1 : ((blen > 5'd16) ? 5'd16 : blen);
            nout_q       <= (max_out == 0) ? 3'd1 : ((max_out > 3'd4) ? 3'd4 : max_out);
            throttle_q   <= throttle;
            wgap_q       <= wgap;
            aw_word      <= '0;
            aw_nid       <= '0;
            ar_word      <= '0;
            ar_nid       <= '0;
            if (count == 0) begin
              phase <= P_IDLE;
              busy  <= 1'b0;
              done  <= 1'b1;
            end
          end
        end

        P_WRITE: begin
          // AW: one burst at a time on the bus; its ID must be free.
          if (aw_hs) begin
            awvalid <= 1'b0;
            wf_addr[wf_wr] <= awaddr;
            wf_len[wf_wr]  <= 5'(awlen) + 5'd1;
            wf_wr <= wf_wr + 2'd1;
          end else if (!awvalid && (aw_word < count_q) && !b_pending[aw_nid]) begin
            awvalid <= 1'b1;
            awid    <= ID_W'(aw_nid);
            awaddr  <= base_q + ADDR_W'(aw_word) * ADDR_W'(BPB);
            awlen   <= 8'(aw_n) - 8'd1;
            b_pending[aw_nid] <= 1'b1;
            aw_word <= aw_word + 10'(aw_n);
            aw_nid  <= next_id(aw_nid);
          end

          // W: the bursts in AW order, one beat per handshake.
          if (w_active) begin
            if (w_hs) begin
              if (w_left == 5'd1) begin
                w_active <= 1'b0;
                wvalid   <= 1'b0;
                wlast    <= 1'b0;
              end else begin
                w_left <= w_left - 5'd1;
                w_addr <= w_addr + ADDR_W'(BPB);
                wdata  <= pattern(w_addr + ADDR_W'(BPB));
                wlast  <= (w_left == 5'd2);
                wvalid <= !wgap_q;
              end
            end else if (!wvalid) begin
              wvalid <= 1'b1;               // end of a wgap cycle
            end
          end else if (wf_cnt != 0) begin
            w_active <= 1'b1;
            w_addr   <= wf_addr[wf_rd];
            w_left   <= wf_len[wf_rd];
            wdata    <= pattern(wf_addr[wf_rd]);
            wlast    <= (wf_len[wf_rd] == 5'd1);
            wvalid   <= 1'b1;
            wf_rd    <= wf_rd + 2'd1;
          end
          wf_cnt <= wf_cnt + {2'b00, aw_hs} - {2'b00, (!w_active && (wf_cnt != 0))};

          // B: one response per burst, in any order across IDs.
          // A BID this master never used counts as an error.
          if (b_hs) begin
            if (((bid >> 2) != '0) || (bresp != 2'b00)) err_cnt <= err_cnt + 16'd1;
            b_pending[bid[1:0]] <= 1'b0;
          end

          if ((aw_word == count_q) && !awvalid && (wf_cnt == 0) && !w_active &&
              ((b_pending & ~(b_hs ? (NID'(1) << bid[1:0]) : '0)) == '0)) begin
            phase <= P_READ;
          end
        end

        P_READ: begin
          // AR
          if (ar_hs) begin
            arvalid <= 1'b0;
          end else if (!arvalid && (ar_word < count_q) && !r_pending[ar_nid]) begin
            arvalid <= 1'b1;
            arid    <= ID_W'(ar_nid);
            araddr  <= base_q + ADDR_W'(ar_word) * ADDR_W'(BPB);
            arlen   <= 8'(ar_n) - 8'd1;
            r_pending[ar_nid] <= 1'b1;
            r_addr[ar_nid]    <= base_q + ADDR_W'(ar_word) * ADDR_W'(BPB);
            ar_word <= ar_word + 10'(ar_n);
            ar_nid  <= next_id(ar_nid);
          end

          // R: beats may interleave between IDs; each ID tracks its address.
          if (r_hs) begin
            if (((rid >> 2) != '0) || (rresp != 2'b00)) begin
              err_cnt <= err_cnt + 16'd1;
            end else if (rdata != pattern(r_addr[rid[1:0]])) begin
              mismatch_cnt <= mismatch_cnt + 16'd1;
            end
            r_addr[rid[1:0]] <= r_addr[rid[1:0]] + ADDR_W'(BPB);
            if (rlast) r_pending[rid[1:0]] <= 1'b0;
          end

          if ((ar_word == count_q) && !arvalid &&
              ((r_pending & ~((r_hs && rlast) ? (NID'(1) << rid[1:0]) : '0)) == '0)) begin
            phase <= P_IDLE;
            busy  <= 1'b0;
            done  <= 1'b1;
          end
        end

        default: phase <= P_IDLE;
      endcase
    end
  end

endmodule
