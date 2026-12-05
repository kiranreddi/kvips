//------------------------------------------------------------------------------
// AHB-Lite / AHB Assertions (interface-bound)
//------------------------------------------------------------------------------
// Rule numbers (H1..H14) refer to ahb/docs/vplan.yaml.  They run on every
// simulator, Verilator included (compile with --assert).
//
// Runtime switches (plusargs, or set through the virtual interface in a
// test's build phase):
//   +KVIPS_AHB_ASSERT_OFF          disable all
//   +KVIPS_AHB_ASSERT_KNOWN_OFF    disable the X/Z check (H12)
//   +KVIPS_AHB_ASSERT_STRICT_ON    enable the profile rule H13 (no BUSY)
//   +KVIPS_AHB_BUSY_ON             with STRICT_ON: BUSY is allowed after all
//   +KVIPS_AHB_EXPECT_RULE=<n>     negative tests: count rule Hn instead of
//                                  reporting $error
//
// Mode selection:
//   +AHB_MODE=AHB_LITE|AHB_FULL (defaults to AHB_LITE if not specified)
//
// The rules sample the bus at the rising edge of HCLK.  The data phase of a
// transfer is the cycle after its address phase is accepted (HREADY high).
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_IF_SVA_SVH
`define KVIPS_AHB_IF_SVA_SVH

  bit          kvips_ahb_assert_en = 1'b1;
  bit          kvips_ahb_known_en  = 1'b1;
  bit          kvips_ahb_strict_en = 1'b0;
  bit          kvips_ahb_full_en   = 1'b0;
  bit          kvips_ahb_busy_en   = 1'b0;
  int unsigned kvips_ahb_expect_rule = 0;
  int unsigned kvips_ahb_hits [0:15] = '{default: 0};

  function automatic void kvips_ahb_fail(int unsigned rule, string msg);
    if (rule < 16) kvips_ahb_hits[rule]++;
    if ((kvips_ahb_expect_rule != 0) && (rule == kvips_ahb_expect_rule))
      $display("KVIPS_EXPECTED_FAIL AHB_SVA H%0d @%0t: %s", rule, $time, msg);
    else
      $error("AHB_SVA H%0d: %s", rule, msg);
  endfunction

  initial begin
    string s;
    if ($test$plusargs("KVIPS_AHB_ASSERT_OFF")) kvips_ahb_assert_en = 1'b0;
    if ($test$plusargs("KVIPS_AHB_ASSERT_KNOWN_OFF")) kvips_ahb_known_en = 1'b0;
    if ($test$plusargs("KVIPS_AHB_ASSERT_STRICT_ON")) kvips_ahb_strict_en = 1'b1;
    if ($test$plusargs("KVIPS_AHB_ASSERT_STRICT_OFF")) kvips_ahb_strict_en = 1'b0;
    if ($test$plusargs("KVIPS_AHB_BUSY_ON")) kvips_ahb_busy_en = 1'b1;
    void'($value$plusargs("KVIPS_AHB_EXPECT_RULE=%d", kvips_ahb_expect_rule));
    if ($value$plusargs("AHB_MODE=%s", s)) begin
      if ((s == "AHB_FULL") || (s == "ahb_full") || (s == "FULL") || (s == "full")) kvips_ahb_full_en = 1'b1;
      if ((s == "AHB_LITE") || (s == "ahb_lite") || (s == "LITE") || (s == "lite")) kvips_ahb_full_en = 1'b0;
    end
  end

`ifdef VERILATOR
  `define AHB_SIG(s) s
  `define AHB_CLK posedge HCLK
`else
  `define AHB_SIG(s) cb_mon.s
  `define AHB_CLK cb_mon
`endif

  // Address-phase decode.
  wire kvips_ahb_xfer_valid = (`AHB_SIG(HTRANS[1]) == 1'b1);      // NONSEQ or SEQ
  wire kvips_ahb_is_nonseq  = (`AHB_SIG(HTRANS) == 2'b10);
  wire kvips_ahb_is_seq     = (`AHB_SIG(HTRANS) == 2'b11);
  wire kvips_ahb_is_idle    = (`AHB_SIG(HTRANS) == 2'b00);
  wire kvips_ahb_selected   = (`AHB_SIG(HSEL) == 1'b1);
  wire kvips_ahb_ready      = (`AHB_SIG(HREADY) == 1'b1);
  wire kvips_ahb_resp_bad   = (`AHB_SIG(HRESP) != '0);           // ERROR, RETRY or SPLIT
  wire kvips_ahb_accept     = kvips_ahb_ready && kvips_ahb_selected && kvips_ahb_xfer_valid;

  // Bus state reconstructed from the sampled signals.
  bit                kvips_ahb_dph_valid;   // a transfer is in its data phase
  bit                kvips_ahb_dph_write;
  logic [ADDR_W-1:0] kvips_ahb_last_addr;   // last accepted NONSEQ/SEQ
  logic [2:0]        kvips_ahb_last_size;
  logic [2:0]        kvips_ahb_last_burst;
  logic              kvips_ahb_last_write;
  logic [3:0]        kvips_ahb_last_prot;
  int unsigned       kvips_ahb_beats_left;  // remaining beats of a fixed burst
  bit                kvips_ahb_in_fixed;
  bit                kvips_ahb_in_incr;     // an undefined-length INCR burst is open
  bit                kvips_ahb_err_seen;    // an error response arrived in this burst

  function automatic int unsigned kvips_ahb_burst_beats(logic [2:0] burst);
    case (burst)
      3'd2, 3'd3: return 4;
      3'd4, 3'd5: return 8;
      3'd6, 3'd7: return 16;
      default:    return 1;
    endcase
  endfunction

  function automatic bit kvips_ahb_is_wrap(logic [2:0] burst);
    return (burst == 3'd2) || (burst == 3'd4) || (burst == 3'd6);
  endfunction

  function automatic logic [ADDR_W-1:0] kvips_ahb_next_addr(
    input logic [ADDR_W-1:0] addr,
    input logic [2:0]        size,
    input logic [2:0]        burst
  );
    longint unsigned bytes, boundary, a;
    bytes = 64'd1 << size;
    a = longint'(addr);
    if (kvips_ahb_is_wrap(burst)) begin
      boundary = bytes * kvips_ahb_burst_beats(burst);
      return ADDR_W'((a & ~(boundary - 1)) | ((a + bytes) & (boundary - 1)));
    end
    return ADDR_W'(a + bytes);
  endfunction

  always @(`AHB_CLK) begin
    if (!HRESETn) begin
      kvips_ahb_dph_valid  <= 1'b0;
      kvips_ahb_dph_write  <= 1'b0;
      kvips_ahb_beats_left <= 0;
      kvips_ahb_in_fixed   <= 1'b0;
      kvips_ahb_in_incr    <= 1'b0;
      kvips_ahb_err_seen   <= 1'b0;
    end else begin
      if (kvips_ahb_resp_bad) kvips_ahb_err_seen <= 1'b1;
      if (kvips_ahb_ready) begin
        kvips_ahb_dph_valid <= kvips_ahb_selected && kvips_ahb_xfer_valid;
        kvips_ahb_dph_write <= `AHB_SIG(HWRITE);
        if (kvips_ahb_selected && kvips_ahb_is_idle) begin
          kvips_ahb_in_incr <= 1'b0;
        end
        if (kvips_ahb_accept) begin
          kvips_ahb_last_addr  <= `AHB_SIG(HADDR);
          kvips_ahb_last_size  <= `AHB_SIG(HSIZE);
          kvips_ahb_last_burst <= `AHB_SIG(HBURST);
          kvips_ahb_last_write <= `AHB_SIG(HWRITE);
          kvips_ahb_last_prot  <= `AHB_SIG(HPROT);
          if (kvips_ahb_is_nonseq) begin
            kvips_ahb_beats_left <= kvips_ahb_burst_beats(`AHB_SIG(HBURST)) - 1;
            kvips_ahb_in_fixed   <= (`AHB_SIG(HBURST) > 3'd1);
            kvips_ahb_in_incr    <= (`AHB_SIG(HBURST) == 3'd1);
            kvips_ahb_err_seen   <= 1'b0;
          end else if (kvips_ahb_beats_left != 0) begin
            kvips_ahb_beats_left <= kvips_ahb_beats_left - 1;
          end
        end
      end
    end
  end

  // H1: address and control are held while the slave inserts wait states.
  // A master may change them during the first cycle of an error response.
  a_addr_hold_in_wait: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_selected && kvips_ahb_xfer_valid && !kvips_ahb_ready && !kvips_ahb_resp_bad) |=>
      ($stable(`AHB_SIG(HADDR)) && $stable(`AHB_SIG(HTRANS)) && $stable(`AHB_SIG(HWRITE)) &&
       $stable(`AHB_SIG(HSIZE)) && $stable(`AHB_SIG(HBURST)) && $stable(`AHB_SIG(HPROT))))
    else kvips_ahb_fail(1, "address/control changed during a wait state");

  // H2: write data is held while the slave inserts wait states.
  a_wdata_hold_in_wait: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_dph_valid && kvips_ahb_dph_write && !kvips_ahb_ready) |=> $stable(`AHB_SIG(HWDATA)))
    else kvips_ahb_fail(2, "HWDATA changed during a wait state");

  // H3: an error response has HREADY low in its first cycle and high, with the
  // same response, in its second.
  a_error_two_cycle_first: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_resp_bad && !kvips_ahb_ready) |=> (kvips_ahb_ready && $stable(`AHB_SIG(HRESP))))
    else kvips_ahb_fail(3, "error response not completed in its second cycle");

  // H4: HREADY high with an error response only in the second cycle.
  a_error_two_cycle_second: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_resp_bad && kvips_ahb_ready) |-> $past(kvips_ahb_resp_bad && !kvips_ahb_ready))
    else kvips_ahb_fail(4, "single-cycle error response (HREADY high in the first cycle)");

  // H5: the data phase of IDLE or BUSY gets a zero-wait OKAY response.
  a_idle_okay_response: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    !kvips_ahb_dph_valid |-> (kvips_ahb_ready && !kvips_ahb_resp_bad))
    else kvips_ahb_fail(5, "wait state or error response to an IDLE/BUSY transfer");

  // H6: SEQ only continues a burst (after NONSEQ, SEQ or BUSY).
  a_seq_continues_burst: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_selected && kvips_ahb_is_seq) |-> ($past(`AHB_SIG(HTRANS)) != 2'b00))
    else kvips_ahb_fail(6, "SEQ after IDLE");

  // H7: a SEQ beat keeps the control of the burst.
  a_seq_ctrl_matches: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_selected && kvips_ahb_is_seq) |->
      ((`AHB_SIG(HWRITE) == kvips_ahb_last_write) && (`AHB_SIG(HSIZE) == kvips_ahb_last_size) &&
       (`AHB_SIG(HBURST) == kvips_ahb_last_burst) && (`AHB_SIG(HPROT) == kvips_ahb_last_prot)))
    else kvips_ahb_fail(7, "SEQ beat changed HWRITE/HSIZE/HBURST/HPROT");

  // H8: a SEQ beat's address follows from the previous beat (increment or wrap).
  a_seq_addr_next: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_selected && kvips_ahb_is_seq) |->
      (`AHB_SIG(HADDR) == kvips_ahb_next_addr(kvips_ahb_last_addr, kvips_ahb_last_size, kvips_ahb_last_burst)))
    else kvips_ahb_fail(8, "SEQ address does not follow the previous beat");

  // H9: an incrementing burst does not cross a 1KB boundary.
  a_incr_no_1kb_cross: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_selected && kvips_ahb_is_seq && !kvips_ahb_is_wrap(`AHB_SIG(HBURST))) |->
      ((longint'(`AHB_SIG(HADDR)) & 64'h3FF) != 0))
    else kvips_ahb_fail(9, "incrementing burst crossed a 1KB boundary");

  // H10: transfers are aligned to their size, which fits the data bus.
  function automatic bit kvips_ahb_transfer_legal(
    input logic [ADDR_W-1:0] addr,
    input logic [2:0]        size
  );
    longint unsigned bytes;
    bytes = 64'd1 << size;
    return (bytes <= (DATA_W / 8)) && ((longint'(addr) % bytes) == 0);
  endfunction

  a_transfer_alignment_width: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    kvips_ahb_accept |-> kvips_ahb_transfer_legal(`AHB_SIG(HADDR), `AHB_SIG(HSIZE)))
    else kvips_ahb_fail(10, "unaligned transfer or HSIZE wider than the data bus");

  // H11: AHB-Lite slaves respond OKAY or ERROR only (no RETRY/SPLIT).
  generate
    if (HRESP_W == 2) begin : g_hresp2
      a_lite_hresp_legal: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en || kvips_ahb_full_en)
        (`AHB_SIG(HRESP) inside {2'b00, 2'b01}))
        else kvips_ahb_fail(11, "RETRY/SPLIT response in AHB-Lite mode");
    end
  endgenerate

  // H12: no X/Z on address and control during a transfer.
  a_known_controls: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en || !kvips_ahb_known_en)
    kvips_ahb_xfer_valid |->
      (!$isunknown(`AHB_SIG(HADDR)) && !$isunknown(`AHB_SIG(HTRANS)) && !$isunknown(`AHB_SIG(HWRITE)) &&
       !$isunknown(`AHB_SIG(HSIZE)) && !$isunknown(`AHB_SIG(HBURST)) && !$isunknown(`AHB_SIG(HPROT))))
    else kvips_ahb_fail(12, "X/Z on address/control during a transfer");

  // H13 (profile, off unless +KVIPS_AHB_ASSERT_STRICT_ON): no BUSY transfers.
  a_no_busy_by_default: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en || !kvips_ahb_strict_en || kvips_ahb_busy_en)
    (`AHB_SIG(HTRANS) != 2'b01))
    else kvips_ahb_fail(13, "BUSY transfer while the no-BUSY profile is on");

  // H14: a fixed-length burst has exactly its number of beats, unless an
  // error response ends it early; SEQ appears only inside a burst.
  a_fixed_burst_length: assert property (@(`AHB_CLK) disable iff (!HRESETn || !kvips_ahb_assert_en)
    (kvips_ahb_ready && kvips_ahb_selected) |->
      !(((kvips_ahb_is_nonseq || kvips_ahb_is_idle) && kvips_ahb_in_fixed &&
         (kvips_ahb_beats_left != 0) && !kvips_ahb_err_seen && !kvips_ahb_resp_bad) ||
        (kvips_ahb_is_seq && !kvips_ahb_in_incr && (kvips_ahb_beats_left == 0))))
    else kvips_ahb_fail(14, "fixed-length burst ended early or ran past its length");

  
`undef AHB_SIG
`undef AHB_CLK

`endif // KVIPS_AHB_IF_SVA_SVH
