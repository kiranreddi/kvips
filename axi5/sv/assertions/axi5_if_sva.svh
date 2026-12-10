//------------------------------------------------------------------------------
// AXI5 SVA (included inside axi5_if)
//------------------------------------------------------------------------------
// This file is `include`'d from `axi5_if.sv` to avoid simulator limitations
// around parameterized-interface ports on standalone assertion modules.
//
// Rule numbers (A1..A46) refer to axi5/docs/vplan.yaml.  They run on every
// simulator, Verilator included (compile with --assert).  A1..A22 are the
// AXI4 rules; A23..A46 cover the AXI5 features (AMBA AXI Issue L).
//
// Runtime switches (plusargs, or the matching variable set through the
// virtual interface in a test's build phase):
//   +KVIPS_AXI5_ASSERT_OFF           disable all
//   +KVIPS_AXI5_ASSERT_KNOWN         enable the X/Z checks (A14)
//   +KVIPS_AXI5_ASSERT_BURST_OFF     disable the burst legality rules (A8-A12)
//   +KVIPS_AXI5_ASSERT_EXCL_OFF      disable the exclusive-access rules (A13, A18)
//   +KVIPS_AXI5_ASSERT_MAX_OUTS_W=n  A21: at most n outstanding writes
//   +KVIPS_AXI5_ASSERT_MAX_OUTS_R=n  A21: at most n outstanding reads
//   +KVIPS_AXI5_EXPECT_RULE=<n>      negative tests: count rule An instead of
//                                    reporting $error
//
// AXI5 interface properties.  The agent copies them from axi5_agent_cfg in
// its connect phase (cfg.push_props_to_vif); a test can also set them here.
//   kvips_axi5_atomic_en      Atomic_Transactions
//   kvips_axi5_unq_en         Unique_ID_Support
//   kvips_axi5_datachk_en     Check_Type = Odd_Parity_Byte_Data
//   kvips_axi5_wakeup_en      Wakeup_Signals
//   kvips_axi5_loop_w_width   LOOP_W_WIDTH (0 turns the BLOOP check off)
//   kvips_axi5_loop_r_width   LOOP_R_WIDTH (0 turns the RLOOP check off)
//   kvips_axi5_trace_checks_on  A33, the A12.3 trace-echo recommendation
//                               (off by default: it is not a requirement)
//   kvips_axi5_rme_en         RME_Support
//   kvips_axi5_mec_en         MEC_Support
//   kvips_axi5_nsaid_en       NSAccess_Identifiers
//   kvips_axi5_pbha_en        PBHA_Support
//   kvips_axi5_subsysid_w     SUBSYSID_WIDTH (0..8)
//   kvips_axi5_mpam_w         MPAM_WIDTH (0, 11, 12, 14 or 15)
//   kvips_axi5_untr_ver       Untranslated_Transactions: 0 False, 1..4 = v1..v4
//   kvips_axi5_sid_w          SID_WIDTH (0..32)
//   kvips_axi5_ssid_w         SSID_WIDTH (0..20)
//   kvips_axi5_mmuflow_en     MMUFLOW_Present
//   kvips_axi5_busy_en        Busy_Support
//   kvips_axi5_qosacc_en      QoS_Accept
//   kvips_axi5_parity_all     Check_Type = Odd_Parity_Byte_All (A47..A52)
//   kvips_axi5_poison_en      Poison (decides whether xPOISONCHK exists)
//   kvips_axi5_trace_en       Trace_Signals (decides whether xTRACECHK exists)
//------------------------------------------------------------------------------

bit          kvips_axi5_assertions_on   = 1'b1;
bit          kvips_axi5_known_checks_on = 1'b0;
bit          kvips_axi5_burst_checks_on = 1'b1;
bit          kvips_axi5_excl_checks_on  = 1'b1;
int unsigned kvips_axi5_max_outs_w = 0;
int unsigned kvips_axi5_max_outs_r = 0;
int unsigned kvips_axi5_expect_rule = 0;
int unsigned kvips_axi5_hits [0:63] = '{default: 0};

bit          kvips_axi5_atomic_en       = 1'b0;
bit          kvips_axi5_unq_en          = 1'b0;
bit          kvips_axi5_datachk_en      = 1'b0;
bit          kvips_axi5_wakeup_en       = 1'b0;
int unsigned kvips_axi5_loop_w_width    = 0;
int unsigned kvips_axi5_loop_r_width    = 0;
bit          kvips_axi5_trace_checks_on = 1'b0;
bit          kvips_axi5_rme_en          = 1'b0;
bit          kvips_axi5_mec_en          = 1'b0;
bit          kvips_axi5_nsaid_en        = 1'b0;
bit          kvips_axi5_pbha_en         = 1'b0;
int unsigned kvips_axi5_subsysid_w      = 0;
int unsigned kvips_axi5_mpam_w          = 0;
int unsigned kvips_axi5_untr_ver        = 0;
int unsigned kvips_axi5_sid_w           = 0;
int unsigned kvips_axi5_ssid_w          = 0;
bit          kvips_axi5_mmuflow_en      = 1'b0;
bit          kvips_axi5_busy_en         = 1'b0;
bit          kvips_axi5_qosacc_en       = 1'b0;
bit          kvips_axi5_parity_all      = 1'b0;
bit          kvips_axi5_poison_en       = 1'b0;
bit          kvips_axi5_trace_en        = 1'b0;

localparam logic [2:0] KVIPS_AXI5_RESP_EXOKAY = 3'b001;

function automatic void kvips_axi5_fail(int unsigned rule, string msg);
  if (rule < 64) kvips_axi5_hits[rule]++;
  if ((kvips_axi5_expect_rule != 0) && (rule == kvips_axi5_expect_rule))
    $display("KVIPS_EXPECTED_FAIL AXI5_SVA A%0d @%0t: %s", rule, $time, msg);
  else
    $error("AXI5_SVA A%0d: %s", rule, msg);
endfunction

initial begin
  if ($test$plusargs("KVIPS_AXI5_ASSERT_OFF"))       kvips_axi5_assertions_on   = 1'b0;
  if ($test$plusargs("KVIPS_AXI5_ASSERT_KNOWN"))     kvips_axi5_known_checks_on = 1'b1;
  if ($test$plusargs("KVIPS_AXI5_ASSERT_BURST_OFF")) kvips_axi5_burst_checks_on = 1'b0;
  if ($test$plusargs("KVIPS_AXI5_ASSERT_EXCL_OFF"))  kvips_axi5_excl_checks_on  = 1'b0;
  void'($value$plusargs("KVIPS_AXI5_ASSERT_MAX_OUTS_W=%d", kvips_axi5_max_outs_w));
  void'($value$plusargs("KVIPS_AXI5_ASSERT_MAX_OUTS_R=%d", kvips_axi5_max_outs_r));
  void'($value$plusargs("KVIPS_AXI5_EXPECT_RULE=%d", kvips_axi5_expect_rule));
end

`ifdef VERILATOR
  `define AXI5_CLK posedge aclk
`else
  `define AXI5_CLK mon_cb
`endif

function automatic longint unsigned kvips_bytes_per_beat(input logic [2:0] size);
  return (longint'(1) << size);
endfunction

function automatic longint unsigned kvips_total_bytes(input logic [7:0] len, input logic [2:0] size);
  return (longint'(len) + 1) * kvips_bytes_per_beat(size);
endfunction

function automatic bit kvips_transaction_size_legal(input logic [7:0] len, input logic [2:0] size);
  return (kvips_total_bytes(len, size) <= 4096);
endfunction

function automatic bit kvips_wrap_len_legal(input logic [7:0] len);
  return (len == 8'd1) || (len == 8'd3) || (len == 8'd7) || (len == 8'd15);
endfunction

function automatic bit kvips_crosses_4kb(
  input logic [ADDR_W-1:0] addr,
  input logic [7:0]        len,
  input logic [2:0]        size,
  input logic [1:0]        burst
);
  longint unsigned start_b;
  longint unsigned end_b;
  longint unsigned total;
  if (burst == 2'b00) return 1'b0; // FIXED does not advance address
  if (burst == 2'b10) return 1'b0; // WRAP wraps within container, never crosses 4KB
  total   = kvips_total_bytes(len, size);
  start_b = 64'(addr);  // zero-extend (addr is unsigned)
  end_b   = (total == 0) ? start_b : (start_b + total - 1);
  return ((start_b >> 12) != (end_b >> 12));
endfunction

function automatic bit kvips_wrap_addr_aligned(
  input logic [ADDR_W-1:0] addr,
  input logic [7:0]        len,
  input logic [2:0]        size
);
  // The spec requires a WRAP start address aligned to the size of each
  // transfer (the wrap boundary itself need not be aligned).
  return ((64'(addr) % kvips_bytes_per_beat(size)) == 0);
endfunction

// VALID/payload stability while stalled (VALID && !READY)
property kvips_p_aw_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    (awvalid && !awready)
      |=> (awvalid &&
           $stable({awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser,
                    awatop, awidunq, awtrace, awloop, aw_ext}));
`else
    (mon_cb.awvalid && !mon_cb.awready)
      |=> (mon_cb.awvalid &&
           $stable({mon_cb.awid, mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst, mon_cb.awlock, mon_cb.awcache, mon_cb.awprot, mon_cb.awqos, mon_cb.awregion, mon_cb.awuser,
                    mon_cb.awatop, mon_cb.awidunq, mon_cb.awtrace, mon_cb.awloop, mon_cb.aw_ext}));
`endif
endproperty
a_kvips_aw_hold: assert property (kvips_p_aw_hold)
  else kvips_axi5_fail(1, "AW payload changed or AWVALID dropped before AWREADY");

property kvips_p_w_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    (wvalid && !wready)
      |=> (wvalid && $stable({wdata, wstrb, wlast, wuser, wpoison, wdatachk, wtrace}));
`else
    (mon_cb.wvalid && !mon_cb.wready)
      |=> (mon_cb.wvalid && $stable({mon_cb.wdata, mon_cb.wstrb, mon_cb.wlast, mon_cb.wuser, mon_cb.wpoison, mon_cb.wdatachk, mon_cb.wtrace}));
`endif
endproperty
a_kvips_w_hold: assert property (kvips_p_w_hold)
  else kvips_axi5_fail(2, "W payload changed or WVALID dropped before WREADY");

property kvips_p_b_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    (bvalid && !bready)
      |=> (bvalid && $stable({bid, bresp, buser, bidunq, btrace, bloop, bbusy}));
`else
    (mon_cb.bvalid && !mon_cb.bready)
      |=> (mon_cb.bvalid && $stable({mon_cb.bid, mon_cb.bresp, mon_cb.buser, mon_cb.bidunq, mon_cb.btrace, mon_cb.bloop, mon_cb.bbusy}));
`endif
endproperty
a_kvips_b_hold: assert property (kvips_p_b_hold)
  else kvips_axi5_fail(3, "B payload changed or BVALID dropped before BREADY");

property kvips_p_ar_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    (arvalid && !arready)
      |=> (arvalid &&
           $stable({arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser,
                    aridunq, artrace, arloop, ar_ext}));
`else
    (mon_cb.arvalid && !mon_cb.arready)
      |=> (mon_cb.arvalid &&
           $stable({mon_cb.arid, mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst, mon_cb.arlock, mon_cb.arcache, mon_cb.arprot, mon_cb.arqos, mon_cb.arregion, mon_cb.aruser,
                    mon_cb.aridunq, mon_cb.artrace, mon_cb.arloop, mon_cb.ar_ext}));
`endif
endproperty
a_kvips_ar_hold: assert property (kvips_p_ar_hold)
  else kvips_axi5_fail(4, "AR payload changed or ARVALID dropped before ARREADY");

property kvips_p_r_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    (rvalid && !rready)
      |=> (rvalid && $stable({rid, rdata, rresp, rlast, ruser, ridunq, rpoison, rdatachk, rtrace, rloop, rbusy}));
`else
    (mon_cb.rvalid && !mon_cb.rready)
      |=> (mon_cb.rvalid && $stable({mon_cb.rid, mon_cb.rdata, mon_cb.rresp, mon_cb.rlast, mon_cb.ruser, mon_cb.ridunq, mon_cb.rpoison, mon_cb.rdatachk, mon_cb.rtrace, mon_cb.rloop, mon_cb.rbusy}));
`endif
endproperty
a_kvips_r_hold: assert property (kvips_p_r_hold)
  else kvips_axi5_fail(5, "R payload changed or RVALID dropped before RREADY");

// Basic legality checks: SIZE vs DATA_W
property kvips_p_aw_size_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    awvalid |-> ((1 << awsize) <= STRB_W);
`else
    mon_cb.awvalid |-> ((1 << mon_cb.awsize) <= STRB_W);
`endif
endproperty
a_kvips_aw_size_legal: assert property (kvips_p_aw_size_legal)
  else kvips_axi5_fail(6, "AWSIZE wider than the data bus");

property kvips_p_ar_size_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    arvalid |-> ((1 << arsize) <= STRB_W);
`else
    mon_cb.arvalid |-> ((1 << mon_cb.arsize) <= STRB_W);
`endif
endproperty
a_kvips_ar_size_legal: assert property (kvips_p_ar_size_legal)
  else kvips_axi5_fail(6, "ARSIZE wider than the data bus");

// Burst legality checks (AMBA4 AXI5 basics)
property kvips_p_aw_burst_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> (awburst inside {2'b00,2'b01,2'b10});
`else
    mon_cb.awvalid |-> (mon_cb.awburst inside {2'b00,2'b01,2'b10});
`endif
endproperty
a_kvips_aw_burst_legal: assert property (kvips_p_aw_burst_legal)
  else kvips_axi5_fail(7, "reserved AWBURST encoding");

property kvips_p_ar_burst_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> (arburst inside {2'b00,2'b01,2'b10});
`else
    mon_cb.arvalid |-> (mon_cb.arburst inside {2'b00,2'b01,2'b10});
`endif
endproperty
a_kvips_ar_burst_legal: assert property (kvips_p_ar_burst_legal)
  else kvips_axi5_fail(7, "reserved ARBURST encoding");

property kvips_p_aw_len_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    (awvalid && (awburst != 2'b01)) |-> (awlen <= 8'd15);  // INCR may be 1..256 beats
`else
    (mon_cb.awvalid && (mon_cb.awburst != 2'b01)) |-> (mon_cb.awlen <= 8'd15);  // INCR may be 1..256 beats
`endif
endproperty
a_kvips_aw_len_legal: assert property (kvips_p_aw_len_legal)
  else kvips_axi5_fail(8, "AWLEN illegal for the burst type");

property kvips_p_ar_len_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    (arvalid && (arburst != 2'b01)) |-> (arlen <= 8'd15);  // INCR may be 1..256 beats
`else
    (mon_cb.arvalid && (mon_cb.arburst != 2'b01)) |-> (mon_cb.arlen <= 8'd15);  // INCR may be 1..256 beats
`endif
endproperty
a_kvips_ar_len_legal: assert property (kvips_p_ar_len_legal)
  else kvips_axi5_fail(8, "ARLEN illegal for the burst type");

property kvips_p_aw_transaction_size_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> kvips_transaction_size_legal(awlen, awsize);
`else
    mon_cb.awvalid |-> kvips_transaction_size_legal(mon_cb.awlen, mon_cb.awsize);
`endif
endproperty
a_kvips_aw_transaction_size_legal: assert property (kvips_p_aw_transaction_size_legal)
  else kvips_axi5_fail(9, "write burst larger than 4KB");

property kvips_p_ar_transaction_size_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> kvips_transaction_size_legal(arlen, arsize);
`else
    mon_cb.arvalid |-> kvips_transaction_size_legal(mon_cb.arlen, mon_cb.arsize);
`endif
endproperty
a_kvips_ar_transaction_size_legal: assert property (kvips_p_ar_transaction_size_legal)
  else kvips_axi5_fail(9, "read burst larger than 4KB");

property kvips_p_aw_wrap_len_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    // AtomicCompare may be a WRAP of one transfer (A6.4.3).
    (awvalid && (awatop != 6'b110001)) |-> ((awburst == 2'b10) ? kvips_wrap_len_legal(awlen) : 1'b1);
`else
    (mon_cb.awvalid && (mon_cb.awatop != 6'b110001)) |-> ((mon_cb.awburst == 2'b10) ? kvips_wrap_len_legal(mon_cb.awlen) : 1'b1);
`endif
endproperty
a_kvips_aw_wrap_len_legal: assert property (kvips_p_aw_wrap_len_legal)
  else kvips_axi5_fail(10, "WRAP write burst length not 2, 4, 8 or 16");

property kvips_p_ar_wrap_len_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> ((arburst == 2'b10) ? kvips_wrap_len_legal(arlen) : 1'b1);
`else
    mon_cb.arvalid |-> ((mon_cb.arburst == 2'b10) ? kvips_wrap_len_legal(mon_cb.arlen) : 1'b1);
`endif
endproperty
a_kvips_ar_wrap_len_legal: assert property (kvips_p_ar_wrap_len_legal)
  else kvips_axi5_fail(10, "WRAP read burst length not 2, 4, 8 or 16");

property kvips_p_aw_wrap_addr_aligned;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    // AtomicCompare WRAP need not be aligned to the transfer size (A6.4.3).
    (awvalid && (awatop != 6'b110001)) |-> ((awburst == 2'b10) ? kvips_wrap_addr_aligned(awaddr, awlen, awsize) : 1'b1);
`else
    (mon_cb.awvalid && (mon_cb.awatop != 6'b110001)) |-> ((mon_cb.awburst == 2'b10) ? kvips_wrap_addr_aligned(mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize) : 1'b1);
`endif
endproperty
a_kvips_aw_wrap_addr_aligned: assert property (kvips_p_aw_wrap_addr_aligned)
  else kvips_axi5_fail(11, "WRAP write address not aligned to the transfer size");

property kvips_p_ar_wrap_addr_aligned;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> ((arburst == 2'b10) ? kvips_wrap_addr_aligned(araddr, arlen, arsize) : 1'b1);
`else
    mon_cb.arvalid |-> ((mon_cb.arburst == 2'b10) ? kvips_wrap_addr_aligned(mon_cb.araddr, mon_cb.arlen, mon_cb.arsize) : 1'b1);
`endif
endproperty
a_kvips_ar_wrap_addr_aligned: assert property (kvips_p_ar_wrap_addr_aligned)
  else kvips_axi5_fail(11, "WRAP read address not aligned to the transfer size");

property kvips_p_aw_no_4kb_cross;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> (!kvips_crosses_4kb(awaddr, awlen, awsize, awburst));
`else
    mon_cb.awvalid |-> (!kvips_crosses_4kb(mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst));
`endif
endproperty
a_kvips_aw_no_4kb_cross: assert property (kvips_p_aw_no_4kb_cross)
  else kvips_axi5_fail(12, "write burst crosses a 4KB boundary");

property kvips_p_ar_no_4kb_cross;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> (!kvips_crosses_4kb(araddr, arlen, arsize, arburst));
`else
    mon_cb.arvalid |-> (!kvips_crosses_4kb(mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst));
`endif
endproperty
a_kvips_ar_no_4kb_cross: assert property (kvips_p_ar_no_4kb_cross)
  else kvips_axi5_fail(12, "read burst crosses a 4KB boundary");

// Exclusive access restrictions (AXI5, conservative checks)
property kvips_p_aw_excl_restrictions;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_excl_checks_on)
`ifdef VERILATOR
    (awvalid && awlock) |->
      (awburst == 2'b01) &&
      (awlen <= 8'd15) &&
      (kvips_total_bytes(awlen, awsize) <= 128) &&
      ((longint'(awaddr) % kvips_bytes_per_beat(awsize)) == 0) &&
      (!kvips_crosses_4kb(awaddr, awlen, awsize, awburst));
`else
    (mon_cb.awvalid && mon_cb.awlock) |->
      (mon_cb.awburst == 2'b01) &&
      (mon_cb.awlen <= 8'd15) &&
      (kvips_total_bytes(mon_cb.awlen, mon_cb.awsize) <= 128) &&
      ((longint'(mon_cb.awaddr) % kvips_bytes_per_beat(mon_cb.awsize)) == 0) &&
      (!kvips_crosses_4kb(mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst));
`endif
endproperty
a_kvips_aw_excl_restrictions: assert property (kvips_p_aw_excl_restrictions)
  else kvips_axi5_fail(13, "exclusive write breaks the exclusive-access restrictions");

property kvips_p_ar_excl_restrictions;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_excl_checks_on)
`ifdef VERILATOR
    (arvalid && arlock) |->
      (arburst == 2'b01) &&
      (arlen <= 8'd15) &&
      (kvips_total_bytes(arlen, arsize) <= 128) &&
      ((longint'(araddr) % kvips_bytes_per_beat(arsize)) == 0) &&
      (!kvips_crosses_4kb(araddr, arlen, arsize, arburst));
`else
    (mon_cb.arvalid && mon_cb.arlock) |->
      (mon_cb.arburst == 2'b01) &&
      (mon_cb.arlen <= 8'd15) &&
      (kvips_total_bytes(mon_cb.arlen, mon_cb.arsize) <= 128) &&
      ((longint'(mon_cb.araddr) % kvips_bytes_per_beat(mon_cb.arsize)) == 0) &&
      (!kvips_crosses_4kb(mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst));
`endif
endproperty
a_kvips_ar_excl_restrictions: assert property (kvips_p_ar_excl_restrictions)
  else kvips_axi5_fail(13, "exclusive read breaks the exclusive-access restrictions");

// Optional X/Z checks
property kvips_p_known_aw;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_known_checks_on)
`ifdef VERILATOR
    awvalid |-> (!$isunknown({awid, awaddr, awlen, awsize, awburst}));
`else
    mon_cb.awvalid |-> (!$isunknown({mon_cb.awid, mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst}));
`endif
endproperty
a_kvips_known_aw: assert property (kvips_p_known_aw)
  else kvips_axi5_fail(14, "X/Z on AW while AWVALID");

property kvips_p_known_w;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_known_checks_on)
`ifdef VERILATOR
    wvalid |-> (!$isunknown({wdata, wstrb, wlast}));
`else
    mon_cb.wvalid |-> (!$isunknown({mon_cb.wdata, mon_cb.wstrb, mon_cb.wlast}));
`endif
endproperty
a_kvips_known_w: assert property (kvips_p_known_w)
  else kvips_axi5_fail(14, "X/Z on W while WVALID");

property kvips_p_known_ar;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_known_checks_on)
`ifdef VERILATOR
    arvalid |-> (!$isunknown({arid, araddr, arlen, arsize, arburst}));
`else
    mon_cb.arvalid |-> (!$isunknown({mon_cb.arid, mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst}));
`endif
endproperty
a_kvips_known_ar: assert property (kvips_p_known_ar)
  else kvips_axi5_fail(14, "X/Z on AR while ARVALID");

property kvips_p_known_r;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_known_checks_on)
`ifdef VERILATOR
    rvalid |-> (!$isunknown({rid, rdata, rlast, rresp}));
`else
    mon_cb.rvalid |-> (!$isunknown({mon_cb.rid, mon_cb.rdata, mon_cb.rlast, mon_cb.rresp}));
`endif
endproperty
a_kvips_known_r: assert property (kvips_p_known_r)
  else kvips_axi5_fail(14, "X/Z on R while RVALID");

property kvips_p_known_b;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_known_checks_on)
`ifdef VERILATOR
    bvalid |-> (!$isunknown({bid, bresp}));
`else
    mon_cb.bvalid |-> (!$isunknown({mon_cb.bid, mon_cb.bresp}));
`endif
endproperty
a_kvips_known_b: assert property (kvips_p_known_b)
  else kvips_axi5_fail(14, "X/Z on B while BVALID");

// -----------------------------------------------------------------------------
// Stateful protocol checks (portable "compliance" starter set)
// -----------------------------------------------------------------------------

typedef struct packed {
  logic [ID_W-1:0] id;
  int unsigned     beats_left;
  bit              lock;
  logic [5:0]      atop;
  logic [ADDR_W-1:0] addr;
  logic [2:0]      size;
  logic [7:0]      len;
} kvips_wr_ctx_t;

kvips_wr_ctx_t kvips_wr_fifo[$];
bit kvips_wr_done_lock_q[logic [ID_W-1:0]][$];
int unsigned kvips_outs_w;

int unsigned kvips_rd_beats_q[logic [ID_W-1:0]][$];
bit kvips_rd_lock_q[logic [ID_W-1:0]][$];
int unsigned kvips_outs_r;

always_ff @(posedge aclk) begin
  if (!areset_n || !kvips_axi5_assertions_on) begin
    kvips_wr_fifo.delete();
    foreach (kvips_wr_done_lock_q[id]) kvips_wr_done_lock_q[id].delete();
    kvips_outs_w <= 0;

    foreach (kvips_rd_beats_q[id]) kvips_rd_beats_q[id].delete();
    foreach (kvips_rd_lock_q[id])  kvips_rd_lock_q[id].delete();
    kvips_outs_r <= 0;
  end else begin
    // -----------------
    // AW -> W tracking (W has no ID; must follow AW order)
    // -----------------
    if (awvalid && awready) begin
      kvips_wr_ctx_t ctx;
      ctx.id = awid;
      ctx.beats_left = int'(awlen) + 1;
      ctx.lock = awlock;
      ctx.atop = awatop;
      ctx.addr = awaddr;
      ctx.size = awsize;
      ctx.len  = awlen;
      kvips_wr_fifo.push_back(ctx);
      kvips_outs_w <= kvips_outs_w + 1;
      // An AtomicLoad, AtomicSwap or AtomicCompare also gets read data, under
      // the AWID (A6.4.4).  Track it like a read so A19/A20 cover its beats.
      if (kvips_atop_r_beats(awatop, awlen) != 0) begin
        kvips_rd_beats_q[awid].push_back(kvips_atop_r_beats(awatop, awlen));
        kvips_rd_lock_q[awid].push_back(1'b0);
        kvips_outs_r <= kvips_outs_r + 1;
      end
    end

    if (wvalid && wready) begin
      if (kvips_wr_fifo.size() == 0) begin
        kvips_axi5_fail(15, "W beat with no outstanding AW");
      end else begin
        kvips_wr_ctx_t ctx;
        ctx = kvips_wr_fifo[0];
        if (ctx.beats_left == 0) begin
          kvips_axi5_fail(15, "more W beats than AWLEN+1");
        end else begin
          if ((ctx.beats_left == 1) && !wlast) begin
            kvips_axi5_fail(16, "WLAST missing on the final W beat");
          end
          if ((ctx.beats_left != 1) && wlast) begin
            kvips_axi5_fail(16, "WLAST before the final W beat");
          end
          // A25: an atomic's strobes cover exactly its data window (A6.4.3).
          if ((kvips_atop_kind(ctx.atop) inside {1, 2, 3, 4}) && kvips_axi5_assertions_on &&
              (wstrb !== kvips_atomic_wstrb(ctx.addr, ctx.size, ctx.len))) begin
            kvips_axi5_fail(25, $sformatf("atomic write strobes 0x%0h, data window needs 0x%0h",
                                          wstrb, kvips_atomic_wstrb(ctx.addr, ctx.size, ctx.len)));
          end
          ctx.beats_left--;
          // verilator lint_off BLKSEQ
          kvips_wr_fifo[0] = ctx;
          // verilator lint_on BLKSEQ
        end
        // The burst ends on WLAST or, if WLAST is missing, on its last
        // counted beat, so one fault does not cascade into later bursts.
        if (wlast || (kvips_wr_fifo[0].beats_left == 0)) begin
          // Require the FIFO front to complete.
          if (kvips_wr_fifo[0].beats_left != 0) begin
            kvips_axi5_fail(16, "WLAST with beats still to come");
          end
          // Mark this write as "data complete" for BID matching.
          kvips_wr_done_lock_q[kvips_wr_fifo[0].id].push_back(kvips_wr_fifo[0].lock);
          void'(kvips_wr_fifo.pop_front());
        end
      end
    end

    // -----------------
    // B must only come after WLAST for the matching ID
    // -----------------
    if (bvalid && bready) begin
      if (!(kvips_wr_done_lock_q.exists(bid)) || (kvips_wr_done_lock_q[bid].size() == 0)) begin
        kvips_axi5_fail(17, "B response before the write data completed (or unknown BID)");
      end else begin
        bit lock_seen;
        lock_seen = kvips_wr_done_lock_q[bid].pop_front();
        if ((bresp == KVIPS_AXI5_RESP_EXOKAY) && !lock_seen) begin
          kvips_axi5_fail(18, "EXOKAY on a write that was not exclusive");
        end
      end
      if (kvips_outs_w != 0) kvips_outs_w <= kvips_outs_w - 1;
    end

    // -----------------
    // AR -> R tracking (per-ID)
    // -----------------
    if (arvalid && arready) begin
      kvips_rd_beats_q[arid].push_back(int'(arlen) + 1);
      kvips_rd_lock_q[arid].push_back(arlock);
      kvips_outs_r <= kvips_outs_r + 1;
    end

    if (rvalid && rready) begin
      if (!(kvips_rd_beats_q.exists(rid)) || (kvips_rd_beats_q[rid].size() == 0)) begin
        kvips_axi5_fail(19, "R beat with no outstanding AR for its RID");
      end else begin
        int unsigned beats_left;
        bit lock_seen;
        beats_left = kvips_rd_beats_q[rid][0];
        lock_seen  = kvips_rd_lock_q[rid][0];
        if ((beats_left == 1) && !rlast) begin
          kvips_axi5_fail(20, "RLAST missing on the final R beat");
        end
        if ((beats_left != 1) && rlast) begin
          kvips_axi5_fail(20, "RLAST before the final R beat");
        end
        if (kvips_axi5_excl_checks_on && (rresp == KVIPS_AXI5_RESP_EXOKAY) && !lock_seen) begin
          kvips_axi5_fail(18, "EXOKAY on a read that was not exclusive");
        end
        if (beats_left == 0) begin
          kvips_axi5_fail(19, "more R beats than ARLEN+1");
        end else begin
          // verilator lint_off BLKSEQ
          kvips_rd_beats_q[rid][0] = beats_left - 1;
          // verilator lint_on BLKSEQ
        end
        if (rlast || (beats_left == 1)) begin  // RLAST, or its last counted beat
          void'(kvips_rd_beats_q[rid].pop_front());
          void'(kvips_rd_lock_q[rid].pop_front());
          if (kvips_outs_r != 0) kvips_outs_r <= kvips_outs_r - 1;
        end
      end
    end
  end
end

// Optional outstanding-limit checks (set via plusargs).
property kvips_p_outs_w_limit;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
    ((kvips_axi5_max_outs_w == 0) || (kvips_outs_w <= kvips_axi5_max_outs_w));
endproperty
a_kvips_outs_w_limit: assert property (kvips_p_outs_w_limit)
  else kvips_axi5_fail(21, "outstanding writes above +KVIPS_AXI5_ASSERT_MAX_OUTS_W");

property kvips_p_outs_r_limit;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
    ((kvips_axi5_max_outs_r == 0) || (kvips_outs_r <= kvips_axi5_max_outs_r));
endproperty
a_kvips_outs_r_limit: assert property (kvips_p_outs_r_limit)
  else kvips_axi5_fail(21, "outstanding reads above +KVIPS_AXI5_ASSERT_MAX_OUTS_R");

// A22: VALIDs are low while reset is held, and none rises before the first
// rising edge with ARESETn high.  Synchronous logic needs one edge to see
// reset, so the check starts with the second cycle of reset.
bit kvips_axi5_in_reset_q;
initial kvips_axi5_in_reset_q = 1'b1;  // treat time 0 as in reset
always @(posedge aclk) kvips_axi5_in_reset_q <= !areset_n;
a_kvips_valid_low_in_reset: assert property (@(posedge aclk) disable iff (!kvips_axi5_assertions_on)
  kvips_axi5_in_reset_q |-> !(awvalid || wvalid || arvalid || bvalid || rvalid))
  else kvips_axi5_fail(22, "a VALID signal is high during reset or on the edge it ends");

// =============================================================================
// AXI5 rules (A23..A33), AMBA AXI Issue L.  The helpers below are written
// separately from axi5_types_pkg on purpose, so the assertions do not share
// code with the BFMs they check.
// =============================================================================

// AWATOP kind: 0 none, 1 AtomicStore, 2 AtomicLoad, 3 AtomicSwap,
// 4 AtomicCompare, 5 reserved (Table A6.8).
function automatic int unsigned kvips_atop_kind(input logic [5:0] a);
  case (a[5:4])
    2'b00: return (a[3:0] == 4'b0000) ? 0 : 5;
    2'b01: return 1;
    2'b10: return 2;
    default: return (a[3:0] == 4'b0000) ? 3 : ((a[3:0] == 4'b0001) ? 4 : 5);
  endcase
endfunction

// R transfers an atomic gets back (A6.4.7).
function automatic int unsigned kvips_atop_r_beats(input logic [5:0] a, input logic [7:0] len);
  int unsigned k;
  k = kvips_atop_kind(a);
  if (!(k inside {2, 3, 4})) return 0;
  if ((k == 4) && (len != 0)) return (int'(len) + 1) >> 1;
  return int'(len) + 1;
endfunction

// A24: the attribute rules of A6.4.3 and A6.4.5.
function automatic bit kvips_atomic_shape_ok(
  input logic [5:0]        a,
  input logic [ADDR_W-1:0] addr,
  input logic [7:0]        len,
  input logic [2:0]        size,
  input logic [1:0]        burst,
  input logic              lock
);
  int unsigned k;
  longint unsigned total;
  longint unsigned offs;
  k = kvips_atop_kind(a);
  if ((k == 0) || (k == 5)) return 1'b1;  // A23 reports reserved encodings
  if (lock) return 1'b0;
  total = (longint'(len) + 1) << size;
  if ((len != 0) && ((longint'(1) << size) != 64'(STRB_W))) return 1'b0;
  if (!(len inside {8'd0, 8'd1, 8'd3, 8'd7, 8'd15})) return 1'b0;
  if (k == 4) begin
    if (!(total inside {2, 4, 8, 16, 32})) return 1'b0;
    offs = 64'(addr) % total;
    if (offs == 0)               return (burst == 2'b01);
    if (offs == (total >> 1))    return (burst == 2'b10);
    return 1'b0;
  end
  if (!(total inside {1, 2, 4, 8})) return 1'b0;
  if ((64'(addr) % total) != 0) return 1'b0;
  return (burst == 2'b01);
endfunction

// A25: an atomic's strobe pattern.  A single transfer strobes the container
// of (AWLEN+1)<<AWSIZE bytes that holds AWADDR; more than one transfer means
// AWSIZE is the bus width, so every lane is strobed.
function automatic logic [STRB_W-1:0] kvips_atomic_wstrb(
  input logic [ADDR_W-1:0] addr,
  input logic [2:0]        size,
  input logic [7:0]        len
);
  logic [STRB_W-1:0] m;
  longint unsigned total;
  longint unsigned first;
  if (len != 0) return '1;
  total = longint'(1) << size;
  first = (64'(addr) & ~(total - 1)) % 64'(STRB_W);
  m = '0;
  for (int unsigned i = 0; i < STRB_W; i++)
    if ((64'(i) >= first) && (64'(i) < first + total)) m[i] = 1'b1;
  return m;
endfunction

function automatic logic [7:0] kvips_loop_mask(input int unsigned w);
  return (w >= 8) ? 8'hff : 8'((1 << w) - 1);
endfunction

// A23: AWATOP holds a defined encoding, and is zero unless the link supports
// atomics (A6.4.6, A6.4.10).
property kvips_p_awatop_legal;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    awvalid |-> ((kvips_atop_kind(awatop) != 5) && (kvips_axi5_atomic_en || (awatop == 6'b000000)));
`else
    mon_cb.awvalid |-> ((kvips_atop_kind(mon_cb.awatop) != 5) && (kvips_axi5_atomic_en || (mon_cb.awatop == 6'b000000)));
`endif
endproperty
a_kvips_awatop_legal: assert property (kvips_p_awatop_legal)
  else kvips_axi5_fail(23, "AWATOP reserved, or non-zero on a link without Atomic_Transactions");

// A24: atomic size, length, burst, alignment and AWLOCK (A6.4.3, A6.4.5).
property kvips_p_atomic_shape;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
`ifdef VERILATOR
    awvalid |-> kvips_atomic_shape_ok(awatop, awaddr, awlen, awsize, awburst, awlock);
`else
    mon_cb.awvalid |-> kvips_atomic_shape_ok(mon_cb.awatop, mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst, mon_cb.awlock);
`endif
endproperty
a_kvips_atomic_shape: assert property (kvips_p_atomic_shape)
  else kvips_axi5_fail(24, "atomic request breaks the size, length, burst, alignment or AWLOCK rules");

// A31: odd parity on WDATA and RDATA, one check bit per byte (A16.2.3).
property kvips_p_wdatachk;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_datachk_en)
`ifdef VERILATOR
    wvalid |-> (wdatachk == data_parity(wdata));
`else
    mon_cb.wvalid |-> (mon_cb.wdatachk == data_parity(mon_cb.wdata));
`endif
endproperty
a_kvips_wdatachk: assert property (kvips_p_wdatachk)
  else kvips_axi5_fail(31, "WDATACHK is not the odd parity of WDATA");

property kvips_p_rdatachk;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_datachk_en)
`ifdef VERILATOR
    rvalid |-> (rdatachk == data_parity(rdata));
`else
    mon_cb.rvalid |-> (mon_cb.rdatachk == data_parity(mon_cb.rdata));
`endif
endproperty
a_kvips_rdatachk: assert property (kvips_p_rdatachk)
  else kvips_axi5_fail(31, "RDATACHK is not the odd parity of RDATA");

// A32: once AWAKEUP is high while a request waits for READY, it stays high
// until READY (A14.1.1).
property kvips_p_wakeup_aw_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_wakeup_en)
`ifdef VERILATOR
    (awakeup && awvalid && !awready) |=> awakeup;
`else
    (mon_cb.awakeup && mon_cb.awvalid && !mon_cb.awready) |=> mon_cb.awakeup;
`endif
endproperty
a_kvips_wakeup_aw_hold: assert property (kvips_p_wakeup_aw_hold)
  else kvips_axi5_fail(32, "AWAKEUP dropped while AWVALID waited for AWREADY");

property kvips_p_wakeup_ar_hold;
  @(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on || !kvips_axi5_wakeup_en)
`ifdef VERILATOR
    (awakeup && arvalid && !arready) |=> awakeup;
`else
    (mon_cb.awakeup && mon_cb.arvalid && !mon_cb.arready) |=> mon_cb.awakeup;
`endif
endproperty
a_kvips_wakeup_ar_hold: assert property (kvips_p_wakeup_ar_hold)
  else kvips_axi5_fail(32, "AWAKEUP dropped while ARVALID waited for ARREADY");

// -----------------------------------------------------------------------------
// A34..A46: request attributes, untranslated transactions, responses, Busy
// and QoS accept.  The field layout is axi5_if's aw_ext/ar_ext, declared here
// again so these checks do not lean on axi5_types_pkg.
// -----------------------------------------------------------------------------
typedef struct packed {
  logic        nse;
  logic        mmuvalid;
  logic [1:0]  secsid;
  logic [31:0] sid;
  logic        ssidv;
  logic [19:0] ssid;
  logic        atst;
  logic [1:0]  flow;
  logic [3:0]  pbha;
  logic [15:0] mecid;
  logic [3:0]  nsaid;
  logic [7:0]  subsysid;
  logic [14:0] mpam;
} kvips_ext_t;

// Physical address space (Table A4.7): 0 Secure, 1 Non-secure, 2 Root, 3 Realm.
function automatic logic [1:0] kvips_pas(input logic [2:0] prot, input kvips_ext_t e);
  return {e.nse, prot[1]};
endfunction

// Does the request need translation?  v1 and v2 have no AxMMUVALID: every
// request on such a link is untranslated.  From v3, AxMMUVALID says (A13.7).
function automatic bit kvips_x5_untr(input kvips_ext_t e);
  if (kvips_axi5_untr_ver == 0) return 1'b0;
  if (kvips_axi5_untr_ver <= 2) return 1'b1;
  return e.mmuvalid;
endfunction

function automatic bit kvips_x5_pri(input kvips_ext_t e);
  return kvips_x5_untr(e) && (kvips_axi5_untr_ver >= 2) && (e.flow == 2'b11);
endfunction

function automatic logic [31:0] kvips_hi_bits32(input logic [31:0] v, input int unsigned w);
  return (w >= 32) ? 32'h0 : (v >> w);
endfunction

// A34: AxNSE only with RME_Support.
function automatic bit kvips_a34_ok(input kvips_ext_t e);
  return kvips_axi5_rme_en || !e.nse;
endfunction

// A35: AxMECID zero without MEC; non-zero only for the Realm PAS (Table A4.14).
function automatic bit kvips_a35_ok(input logic [2:0] prot, input kvips_ext_t e);
  if (!kvips_axi5_mec_en) return (e.mecid == 16'h0);
  return (e.mecid == 16'h0) || (kvips_pas(prot, e) == 2'b11);
endfunction

// A36: AxNSAID zero without support; non-zero only for the Non-secure PAS (A10.1.1).
function automatic bit kvips_a36_ok(input logic [2:0] prot, input kvips_ext_t e);
  if (!kvips_axi5_nsaid_en) return (e.nsaid == 4'h0);
  return (e.nsaid == 4'h0) || (kvips_pas(prot, e) == 2'b01);
endfunction

// A37: AxPBHA zero without PBHA_Support; AxSUBSYSID inside SUBSYSID_WIDTH.
function automatic bit kvips_a37_ok(input kvips_ext_t e);
  return (kvips_axi5_pbha_en || (e.pbha == 4'h0)) &&
         (kvips_hi_bits32(32'(e.subsysid), kvips_axi5_subsysid_w) == 32'h0);
endfunction

// A38: AxMPAM inside MPAM_WIDTH (zero without MPAM_Support).
function automatic bit kvips_a38_ok(input kvips_ext_t e);
  return kvips_hi_bits32(32'(e.mpam), kvips_axi5_mpam_w) == 32'h0;
endfunction

// A39: the MMU signals the configured version leaves out stay at their
// defaults, and SID/SSID stay inside SID_WIDTH/SSID_WIDTH (A13.3, A13.4).
function automatic bit kvips_a39_ok(input kvips_ext_t e);
  if (kvips_axi5_untr_ver == 0)
    return (e.secsid == 2'b00) && (e.sid == 32'h0) && !e.ssidv && (e.ssid == 20'h0) &&
           !e.atst && (e.flow == 2'b00);
  if (kvips_hi_bits32(e.sid, kvips_axi5_sid_w) != 32'h0) return 1'b0;
  if (kvips_hi_bits32(32'(e.ssid), kvips_axi5_ssid_w) != 32'h0) return 1'b0;
  if ((kvips_axi5_ssid_w == 0) && e.ssidv) return 1'b0;
  if (!kvips_axi5_rme_en && e.secsid[1]) return 1'b0;
  if (e.atst && !((kvips_axi5_untr_ver == 1) && kvips_axi5_mmuflow_en)) return 1'b0;
  if ((e.flow != 2'b00) && !((kvips_axi5_untr_ver >= 2) && kvips_axi5_mmuflow_en)) return 1'b0;
  return 1'b1;
endfunction

// A40: AxMMUSSIDV low means AxMMUSSID is zero (A13.4.3).
function automatic bit kvips_a40_ok(input kvips_ext_t e);
  return !kvips_x5_untr(e) || e.ssidv || (e.ssid == 20'h0);
endfunction

// A41: AxMMUSECSID and the PAS form a legal pair, and the ATST flow keeps its
// constraints (A13.4.1, A13.6.2, Table A13.14).
function automatic bit kvips_a41_ok(input logic [2:0] prot, input kvips_ext_t e);
  logic [1:0] pas;
  bit atst_flow;
  if (!kvips_x5_untr(e)) return 1'b1;
  pas = kvips_pas(prot, e);
  case (e.secsid)
    2'b00: if (pas != 2'b01) return 1'b0;                          // Non-secure
    2'b01: if (!(pas inside {2'b00, 2'b01})) return 1'b0;           // Secure
    2'b10: if (!(pas inside {2'b01, 2'b11})) return 1'b0;           // Realm
    default: return 1'b0;                                           // reserved
  endcase
  atst_flow = (kvips_axi5_untr_ver == 1) ? e.atst : (e.flow == 2'b01);
  if (atst_flow) begin
    if (e.secsid == 2'b01) return 1'b0;
    if ((kvips_axi5_untr_ver <= 2) && e.ssidv) return 1'b0;
  end
  return 1'b1;
endfunction


`ifdef VERILATOR
  `define AXI5_S(x) x
`else
  `define AXI5_S(x) mon_cb.x
`endif

// One assertion per rule and channel.
a_kvips_aw_nse: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a34_ok(kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(34, "AWNSE high on a link without RME_Support");
a_kvips_ar_nse: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a34_ok(kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(34, "ARNSE high on a link without RME_Support");
a_kvips_aw_mecid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a35_ok(`AXI5_S(awprot), kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(35, "AWMECID non-zero without MEC_Support or outside the Realm PAS");
a_kvips_ar_mecid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a35_ok(`AXI5_S(arprot), kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(35, "ARMECID non-zero without MEC_Support or outside the Realm PAS");
a_kvips_aw_nsaid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a36_ok(`AXI5_S(awprot), kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(36, "AWNSAID non-zero without NSAccess_Identifiers or outside the Non-secure PAS");
a_kvips_ar_nsaid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a36_ok(`AXI5_S(arprot), kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(36, "ARNSAID non-zero without NSAccess_Identifiers or outside the Non-secure PAS");
a_kvips_aw_pbha_sub: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a37_ok(kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(37, "AWPBHA without PBHA_Support, or AWSUBSYSID wider than SUBSYSID_WIDTH");
a_kvips_ar_pbha_sub: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a37_ok(kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(37, "ARPBHA without PBHA_Support, or ARSUBSYSID wider than SUBSYSID_WIDTH");
a_kvips_aw_mpam: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a38_ok(kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(38, "AWMPAM wider than MPAM_WIDTH");
a_kvips_ar_mpam: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a38_ok(kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(38, "ARMPAM wider than MPAM_WIDTH");
a_kvips_aw_mmu_present: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a39_ok(kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(39, "AWMMU signals not allowed by Untranslated_Transactions, MMUFLOW_Present or their widths");
a_kvips_ar_mmu_present: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a39_ok(kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(39, "ARMMU signals not allowed by Untranslated_Transactions, MMUFLOW_Present or their widths");
a_kvips_aw_ssid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a40_ok(kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(40, "AWMMUSSID non-zero with AWMMUSSIDV low");
a_kvips_ar_ssid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a40_ok(kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(40, "ARMMUSSID non-zero with ARMMUSSIDV low");
a_kvips_aw_secsid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(awvalid) |-> (kvips_a41_ok(`AXI5_S(awprot), kvips_ext_t'(`AXI5_S(aw_ext)))))
  else kvips_axi5_fail(41, "AWMMUSECSID, PAS and flow form a combination Table A13.14 does not allow");
a_kvips_ar_secsid: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(arvalid) |-> (kvips_a41_ok(`AXI5_S(arprot), kvips_ext_t'(`AXI5_S(ar_ext)))))
  else kvips_axi5_fail(41, "ARMMUSECSID, PAS and flow form a combination Table A13.14 does not allow");
a_kvips_bresp_code: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(bvalid) |-> ((!(`AXI5_S(bresp) inside {3'b100, 3'b110, 3'b111}) && ((`AXI5_S(bresp) != 3'b101) || (kvips_axi5_untr_ver >= 2)))))
  else kvips_axi5_fail(43, "BRESP is DEFER, UNSUPPORTED, reserved, or needs BRESP_WIDTH 3");
a_kvips_rresp_code: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(rvalid) |-> ((!(`AXI5_S(rresp) inside {3'b100, 3'b110, 3'b111}) && ((`AXI5_S(rresp) != 3'b101) || (kvips_axi5_untr_ver >= 2)))))
  else kvips_axi5_fail(43, "RRESP is PREFETCHED, OKAYDIRTY, reserved, or needs RRESP_WIDTH 3");
a_kvips_bbusy: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(bvalid) |-> ((kvips_axi5_busy_en || (`AXI5_S(bbusy) == 2'b00))))
  else kvips_axi5_fail(45, "BBUSY non-zero on a link without Busy_Support");
a_kvips_rbusy: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  `AXI5_S(rvalid) |-> ((kvips_axi5_busy_en || (`AXI5_S(rbusy) == 2'b00))))
  else kvips_axi5_fail(45, "RBUSY non-zero on a link without Busy_Support");

// A46: VAxQOSACCEPT stays at its default (0) without QoS_Accept (A4.8.2).
a_kvips_qos_accept: assert property (@(`AXI5_CLK) disable iff (!areset_n || !kvips_axi5_assertions_on)
  kvips_axi5_qosacc_en || ((`AXI5_S(vawqosaccept) == 4'h0) && (`AXI5_S(varqosaccept) == 4'h0)))
  else kvips_axi5_fail(46, "VAWQOSACCEPT or VARQOSACCEPT non-zero on a link without QoS_Accept");

`undef AXI5_S

// -----------------------------------------------------------------------------
// A47..A52: Check_Type = Odd_Parity_Byte_All (A16.2.3, Table A16.4).  Odd
// parity: a check bit makes its group's count of ones odd.  Control signals
// are checked while ARESETn is high, payload while the channel's VALID is
// high.  A check signal whose covered signals the link does not have is not
// part of the interface (A16.2.3) and is not checked.  Several signals in one
// group are concatenated with the first listed in Table A16.4 at the LSB.
// -----------------------------------------------------------------------------
function automatic logic kvips_op1(input logic [255:0] v);
  return ~(^v);
endfunction

// Do check bits [n-1:0] equal the per-byte odd parity of v?
function automatic bit kvips_op8_ok(input logic [31:0] chk, input logic [255:0] v, input int unsigned n);
  for (int unsigned i = 0; i < n; i++)
    if (chk[i] !== ~(^v[8*i +: 8])) return 1'b0;
  return 1'b1;
endfunction

function automatic int unsigned kvips_nbytes(input int unsigned bits);
  return (bits + 7) / 8;
endfunction

function automatic void kvips_par_note(inout string bad, input bit ok, input string name);
  if (!ok) bad = (bad == "") ? name : {bad, " ", name};
endfunction

int unsigned kvips_idchk_n;
assign kvips_idchk_n = kvips_nbytes(ID_W + (kvips_axi5_unq_en ? 1 : 0));

always_ff @(posedge aclk) begin
  if (areset_n && kvips_axi5_assertions_on && kvips_axi5_parity_all) begin
    string bad;
    // A47: control signals.
    bad = "";
    kvips_par_note(bad, awvalidchk === ~awvalid, "AWVALIDCHK");
    kvips_par_note(bad, awreadychk === ~awready, "AWREADYCHK");
    kvips_par_note(bad, wvalidchk  === ~wvalid,  "WVALIDCHK");
    kvips_par_note(bad, wreadychk  === ~wready,  "WREADYCHK");
    kvips_par_note(bad, bvalidchk  === ~bvalid,  "BVALIDCHK");
    kvips_par_note(bad, breadychk  === ~bready,  "BREADYCHK");
    kvips_par_note(bad, arvalidchk === ~arvalid, "ARVALIDCHK");
    kvips_par_note(bad, arreadychk === ~arready, "ARREADYCHK");
    kvips_par_note(bad, rvalidchk  === ~rvalid,  "RVALIDCHK");
    kvips_par_note(bad, rreadychk  === ~rready,  "RREADYCHK");
    if (kvips_axi5_wakeup_en) kvips_par_note(bad, awakeupchk === ~awakeup, "AWAKEUPCHK");
    if (kvips_axi5_qosacc_en) begin
      kvips_par_note(bad, vawqosacceptchk === kvips_op1(256'(vawqosaccept)), "VAWQOSACCEPTCHK");
      kvips_par_note(bad, varqosacceptchk === kvips_op1(256'(varqosaccept)), "VARQOSACCEPTCHK");
    end
    if (bad != "") kvips_axi5_fail(47, {"control check signal(s) wrong: ", bad});

    // A48: AW payload.
    if (awvalid) begin
      bad = "";
      kvips_par_note(bad, kvips_op8_ok(32'(awidchk), 256'({awidunq, awid}), kvips_idchk_n), "AWIDCHK");
      kvips_par_note(bad, kvips_op8_ok(32'(awaddrchk), 256'(awaddr), ADDRCHK_W), "AWADDRCHK");
      kvips_par_note(bad, awlenchk  === kvips_op1(256'(awlen)), "AWLENCHK");
      kvips_par_note(bad, awctlchk0 === kvips_op1(256'({awnse, awprot, awlock, awburst, awsize})), "AWCTLCHK0");
      kvips_par_note(bad, awctlchk1 === kvips_op1(256'({awqos, awcache, awregion})), "AWCTLCHK1");
      if (kvips_axi5_atomic_en) kvips_par_note(bad, awctlchk3 === kvips_op1(256'(awatop)), "AWCTLCHK3");
      kvips_par_note(bad, kvips_op8_ok(32'(awuserchk), 256'(awuser), USERCHK_W), "AWUSERCHK");
      if (kvips_axi5_trace_en) kvips_par_note(bad, awtracechk === ~awtrace, "AWTRACECHK");
      if (kvips_axi5_loop_w_width != 0) kvips_par_note(bad, awloopchk === kvips_op1(256'(awloop)), "AWLOOPCHK");
      if (kvips_axi5_untr_ver != 0)
        kvips_par_note(bad, awmmuchk === kvips_op1(256'({awmmuvalid, awmmussidv, awmmusecsid, awmmuflow, awmmuatst})), "AWMMUCHK");
      if (kvips_axi5_sid_w != 0)
        kvips_par_note(bad, kvips_op8_ok(32'(awmmusidchk), 256'(awmmusid), kvips_nbytes(kvips_axi5_sid_w)), "AWMMUSIDCHK");
      if (kvips_axi5_ssid_w != 0)
        kvips_par_note(bad, kvips_op8_ok(32'(awmmussidchk), 256'(awmmussid), kvips_nbytes(kvips_axi5_ssid_w)), "AWMMUSSIDCHK");
      if (kvips_axi5_pbha_en) kvips_par_note(bad, awpbhachk === kvips_op1(256'(awpbha)), "AWPBHACHK");
      if (kvips_axi5_mec_en) kvips_par_note(bad, kvips_op8_ok(32'(awmecidchk), 256'(awmecid), 2), "AWMECIDCHK");
      if (kvips_axi5_nsaid_en) kvips_par_note(bad, awnsaidchk === kvips_op1(256'(awnsaid)), "AWNSAIDCHK");
      if (kvips_axi5_mpam_w != 0) kvips_par_note(bad, awmpamchk === kvips_op1(256'(awmpam)), "AWMPAMCHK");
      if (kvips_axi5_subsysid_w != 0) kvips_par_note(bad, awsubsysidchk === kvips_op1(256'(awsubsysid)), "AWSUBSYSIDCHK");
      if (bad != "") kvips_axi5_fail(48, {"AW check signal(s) wrong: ", bad});
    end

    // A49: W payload (WDATACHK is A31).
    if (wvalid) begin
      bad = "";
      kvips_par_note(bad, kvips_op8_ok(32'(wstrbchk), 256'(wstrb), STRBCHK_W), "WSTRBCHK");
      kvips_par_note(bad, wlastchk === ~wlast, "WLASTCHK");
      kvips_par_note(bad, kvips_op8_ok(32'(wuserchk), 256'(wuser), USERCHK_W), "WUSERCHK");
      if (kvips_axi5_poison_en) kvips_par_note(bad, kvips_op8_ok(32'(wpoisonchk), 256'(wpoison), POISONCHK_W), "WPOISONCHK");
      if (kvips_axi5_trace_en) kvips_par_note(bad, wtracechk === ~wtrace, "WTRACECHK");
      if (bad != "") kvips_axi5_fail(49, {"W check signal(s) wrong: ", bad});
    end

    // A50: B payload.
    if (bvalid) begin
      bad = "";
      kvips_par_note(bad, kvips_op8_ok(32'(bidchk), 256'({bidunq, bid}), kvips_idchk_n), "BIDCHK");
      kvips_par_note(bad, brespchk === kvips_op1(256'({bbusy, bresp})), "BRESPCHK");
      kvips_par_note(bad, kvips_op8_ok(32'(buserchk), 256'(buser), USERCHK_W), "BUSERCHK");
      if (kvips_axi5_trace_en) kvips_par_note(bad, btracechk === ~btrace, "BTRACECHK");
      if (kvips_axi5_loop_w_width != 0) kvips_par_note(bad, bloopchk === kvips_op1(256'(bloop)), "BLOOPCHK");
      if (bad != "") kvips_axi5_fail(50, {"B check signal(s) wrong: ", bad});
    end

    // A51: AR payload.
    if (arvalid) begin
      bad = "";
      kvips_par_note(bad, kvips_op8_ok(32'(aridchk), 256'({aridunq, arid}), kvips_idchk_n), "ARIDCHK");
      kvips_par_note(bad, kvips_op8_ok(32'(araddrchk), 256'(araddr), ADDRCHK_W), "ARADDRCHK");
      kvips_par_note(bad, arlenchk  === kvips_op1(256'(arlen)), "ARLENCHK");
      kvips_par_note(bad, arctlchk0 === kvips_op1(256'({arnse, arprot, arlock, arburst, arsize})), "ARCTLCHK0");
      kvips_par_note(bad, arctlchk1 === kvips_op1(256'({arqos, arcache, arregion})), "ARCTLCHK1");
      kvips_par_note(bad, kvips_op8_ok(32'(aruserchk), 256'(aruser), USERCHK_W), "ARUSERCHK");
      if (kvips_axi5_trace_en) kvips_par_note(bad, artracechk === ~artrace, "ARTRACECHK");
      if (kvips_axi5_loop_r_width != 0) kvips_par_note(bad, arloopchk === kvips_op1(256'(arloop)), "ARLOOPCHK");
      if (kvips_axi5_untr_ver != 0)
        kvips_par_note(bad, armmuchk === kvips_op1(256'({armmuvalid, armmussidv, armmusecsid, armmuflow, armmuatst})), "ARMMUCHK");
      if (kvips_axi5_sid_w != 0)
        kvips_par_note(bad, kvips_op8_ok(32'(armmusidchk), 256'(armmusid), kvips_nbytes(kvips_axi5_sid_w)), "ARMMUSIDCHK");
      if (kvips_axi5_ssid_w != 0)
        kvips_par_note(bad, kvips_op8_ok(32'(armmussidchk), 256'(armmussid), kvips_nbytes(kvips_axi5_ssid_w)), "ARMMUSSIDCHK");
      if (kvips_axi5_pbha_en) kvips_par_note(bad, arpbhachk === kvips_op1(256'(arpbha)), "ARPBHACHK");
      if (kvips_axi5_mec_en) kvips_par_note(bad, kvips_op8_ok(32'(armecidchk), 256'(armecid), 2), "ARMECIDCHK");
      if (kvips_axi5_nsaid_en) kvips_par_note(bad, arnsaidchk === kvips_op1(256'(arnsaid)), "ARNSAIDCHK");
      if (kvips_axi5_mpam_w != 0) kvips_par_note(bad, armpamchk === kvips_op1(256'(armpam)), "ARMPAMCHK");
      if (kvips_axi5_subsysid_w != 0) kvips_par_note(bad, arsubsysidchk === kvips_op1(256'(arsubsysid)), "ARSUBSYSIDCHK");
      if (bad != "") kvips_axi5_fail(51, {"AR check signal(s) wrong: ", bad});
    end

    // A52: R payload (RDATACHK is A31).
    if (rvalid) begin
      bad = "";
      kvips_par_note(bad, kvips_op8_ok(32'(ridchk), 256'({ridunq, rid}), kvips_idchk_n), "RIDCHK");
      kvips_par_note(bad, rrespchk === kvips_op1(256'({rbusy, rresp})), "RRESPCHK");
      kvips_par_note(bad, rlastchk === ~rlast, "RLASTCHK");
      kvips_par_note(bad, kvips_op8_ok(32'(ruserchk), 256'(ruser), USERCHK_W), "RUSERCHK");
      if (kvips_axi5_poison_en) kvips_par_note(bad, kvips_op8_ok(32'(rpoisonchk), 256'(rpoison), POISONCHK_W), "RPOISONCHK");
      if (kvips_axi5_trace_en) kvips_par_note(bad, rtracechk === ~rtrace, "RTRACECHK");
      if (kvips_axi5_loop_r_width != 0) kvips_par_note(bad, rloopchk === kvips_op1(256'(rloop)), "RLOOPCHK");
      if (bad != "") kvips_axi5_fail(52, {"R check signal(s) wrong: ", bad});
    end
  end
end

// -----------------------------------------------------------------------------
// Stateful AXI5 ID rules: A26 atomic ID unique in flight (A6.4.4), A28 unique
// ID indicator (A5.2), A29 BIDUNQ/RIDUNQ echo, A30 BLOOP/RLOOP echo (A12.4),
// A33 trace echo (A12.3, opt-in).
//
// A transaction is outstanding from its address handshake until its last
// response handshake (an atomic with read data: until both B and the last R).
// Responses in a cycle are retired before that cycle's requests are checked.
// -----------------------------------------------------------------------------
typedef struct packed {
  bit         idunq;
  bit         trace;
  logic [7:0] loop;
  logic [2:0] atomic;   // kvips_atop_kind, 0 for a plain write
  bit         pri;      // untranslated, PRI flow: TRANSFAULT allowed (A43)
  bit         mmuv;     // AWMMUVALID, for A42
} kvips_x5_wr_t;

typedef struct packed {
  bit          idunq;
  bit          trace;
  logic [7:0]  loop;
  int unsigned beats_left;
  bit          from_atomic;
  bit          pri;
  bit          mmuv;
  logic [1:0]  tf;      // A44: 0 no beat yet, 1 TRANSFAULT, 2 not TRANSFAULT
} kvips_x5_rd_t;

kvips_x5_wr_t kvips_x5_wr_q[logic [ID_W-1:0]][$];
kvips_x5_rd_t kvips_x5_rd_q[logic [ID_W-1:0]][$];

// A42: in-flight requests on one channel with one ID agree on AxMMUVALID.
function automatic bit kvips_x5_mmuv_mix(input logic [ID_W-1:0] id, input bit wr, input logic mmuv);
  if (wr) begin
    if (kvips_x5_wr_q.exists(id))
      foreach (kvips_x5_wr_q[id][i]) if (kvips_x5_wr_q[id][i].mmuv !== mmuv) return 1'b1;
  end else begin
    if (kvips_x5_rd_q.exists(id))
      foreach (kvips_x5_rd_q[id][i])
        if (!kvips_x5_rd_q[id][i].from_atomic && (kvips_x5_rd_q[id][i].mmuv !== mmuv)) return 1'b1;
  end
  return 1'b0;
endfunction

function automatic bit kvips_x5_atomic_open(input logic [ID_W-1:0] id, input bit rdata_only);
  if (kvips_x5_wr_q.exists(id))
    foreach (kvips_x5_wr_q[id][i])
      if ((kvips_x5_wr_q[id][i].atomic != 0) && (!rdata_only || (kvips_x5_wr_q[id][i].atomic != 1))) return 1'b1;
  if (kvips_x5_rd_q.exists(id))
    foreach (kvips_x5_rd_q[id][i])
      if (kvips_x5_rd_q[id][i].from_atomic) return 1'b1;
  return 1'b0;
endfunction

function automatic bit kvips_x5_unq_open_w(input logic [ID_W-1:0] id);
  if (kvips_x5_wr_q.exists(id))
    foreach (kvips_x5_wr_q[id][i]) if (kvips_x5_wr_q[id][i].idunq) return 1'b1;
  return 1'b0;
endfunction

function automatic bit kvips_x5_unq_open_r(input logic [ID_W-1:0] id);
  if (kvips_x5_rd_q.exists(id))
    foreach (kvips_x5_rd_q[id][i])
      if (kvips_x5_rd_q[id][i].idunq && !kvips_x5_rd_q[id][i].from_atomic) return 1'b1;
  return 1'b0;
endfunction

function automatic int unsigned kvips_x5_n(input logic [ID_W-1:0] id, input bit wr);
  if (wr) return kvips_x5_wr_q.exists(id) ? kvips_x5_wr_q[id].size() : 0;
  return kvips_x5_rd_q.exists(id) ? kvips_x5_rd_q[id].size() : 0;
endfunction

// verilator lint_off BLKSEQ
always_ff @(posedge aclk) begin
  if (!areset_n || !kvips_axi5_assertions_on) begin
    kvips_x5_wr_q.delete();
    kvips_x5_rd_q.delete();
  end else begin
    // ---- responses ----
    if (bvalid && bready && kvips_x5_wr_q.exists(bid) && (kvips_x5_wr_q[bid].size() != 0)) begin
      kvips_x5_wr_t w;
      w = kvips_x5_wr_q[bid].pop_front();
      if (kvips_axi5_unq_en && (bidunq !== w.idunq))
        kvips_axi5_fail(29, $sformatf("BIDUNQ=%0d for a write sent with AWIDUNQ=%0d (BID 0x%0h)", bidunq, w.idunq, bid));
      if ((kvips_axi5_loop_w_width != 0) &&
          ((bloop & kvips_loop_mask(kvips_axi5_loop_w_width)) !== (w.loop & kvips_loop_mask(kvips_axi5_loop_w_width))))
        kvips_axi5_fail(30, $sformatf("BLOOP=0x%0h, AWLOOP was 0x%0h (BID 0x%0h)", bloop, w.loop, bid));
      if (kvips_axi5_trace_checks_on && (btrace !== w.trace))
        kvips_axi5_fail(33, $sformatf("BTRACE=%0d for a write sent with AWTRACE=%0d", btrace, w.trace));
      if ((bresp == 3'b101) && !w.pri)
        kvips_axi5_fail(43, $sformatf("TRANSFAULT on B for a write that did not use the PRI flow (BID 0x%0h)", bid));
    end
    if (rvalid && rready && kvips_x5_rd_q.exists(rid) && (kvips_x5_rd_q[rid].size() != 0)) begin
      kvips_x5_rd_t r;
      int unsigned lw;
      r = kvips_x5_rd_q[rid][0];
      // RLOOP of an atomic echoes AWLOOP; only bits both widths carry count.
      lw = r.from_atomic ? ((kvips_axi5_loop_w_width < kvips_axi5_loop_r_width) ? kvips_axi5_loop_w_width
                                                                               : kvips_axi5_loop_r_width)
                         : kvips_axi5_loop_r_width;
      if (kvips_axi5_unq_en && (ridunq !== r.idunq))
        kvips_axi5_fail(29, $sformatf("RIDUNQ=%0d for a %s sent with %s=%0d (RID 0x%0h)", ridunq,
                                      r.from_atomic ? "atomic" : "read", r.from_atomic ? "AWIDUNQ" : "ARIDUNQ", r.idunq, rid));
      if ((lw != 0) && ((rloop & kvips_loop_mask(lw)) !== (r.loop & kvips_loop_mask(lw))))
        kvips_axi5_fail(30, $sformatf("RLOOP=0x%0h, request loop value was 0x%0h (RID 0x%0h)", rloop, r.loop, rid));
      if (kvips_axi5_trace_checks_on && (rtrace !== r.trace))
        kvips_axi5_fail(33, $sformatf("RTRACE=%0d for a request sent with trace=%0d", rtrace, r.trace));
      if ((rresp == 3'b101) && !r.pri)
        kvips_axi5_fail(43, $sformatf("TRANSFAULT on R for a request that did not use the PRI flow (RID 0x%0h)", rid));
      if ((r.tf != 0) && ((r.tf == 2'd1) != (rresp == 3'b101)))
        kvips_axi5_fail(44, $sformatf("TRANSFAULT on some R beats of a transaction but not all (RID 0x%0h)", rid));
      if (r.tf == 0) r.tf = (rresp == 3'b101) ? 2'd1 : 2'd2;
      if (rlast || (r.beats_left <= 1)) void'(kvips_x5_rd_q[rid].pop_front());
      else begin
        r.beats_left--;
        kvips_x5_rd_q[rid][0] = r;
      end
    end

    // ---- requests ----
    if (awvalid && awready) begin
      kvips_x5_wr_t w;
      int unsigned k;
      k = kvips_atop_kind(awatop);
      if (kvips_x5_atomic_open(awid, 1'b0))
        kvips_axi5_fail(26, $sformatf("write request uses AWID 0x%0h of an outstanding atomic", awid));
      else if ((k == 1) && (kvips_x5_n(awid, 1'b1) != 0))
        kvips_axi5_fail(26, $sformatf("AtomicStore with AWID 0x%0h while a write with that ID is outstanding", awid));
      else if ((k inside {2, 3, 4}) && ((kvips_x5_n(awid, 1'b1) != 0) || (kvips_x5_n(awid, 1'b0) != 0)))
        kvips_axi5_fail(26, $sformatf("atomic with read data uses AWID 0x%0h while a transaction with that ID is outstanding", awid));
      if (awidunq && !kvips_axi5_unq_en)
        kvips_axi5_fail(28, "AWIDUNQ asserted on a link without Unique_ID_Support");
      else if (awidunq && (kvips_x5_n(awid, 1'b1) != 0))
        kvips_axi5_fail(28, $sformatf("AWIDUNQ asserted while a write with AWID 0x%0h is outstanding", awid));
      else if (kvips_x5_unq_open_w(awid))
        kvips_axi5_fail(28, $sformatf("write reuses AWID 0x%0h of an outstanding AWIDUNQ write", awid));
      if ((kvips_axi5_untr_ver >= 3) && kvips_x5_mmuv_mix(awid, 1'b1, awmmuvalid))
        kvips_axi5_fail(42, $sformatf("AWMMUVALID=%0d while a write with AWID 0x%0h and the other value is outstanding",
                                      awmmuvalid, awid));
      w.idunq  = awidunq;
      w.trace  = awtrace;
      w.loop   = awloop;
      w.atomic = 3'(k);
      w.pri    = kvips_x5_pri(kvips_ext_t'(aw_ext));
      w.mmuv   = awmmuvalid;
      kvips_x5_wr_q[awid].push_back(w);
      if (k inside {2, 3, 4}) begin
        kvips_x5_rd_t r;
        r.idunq = awidunq;
        r.trace = awtrace;
        r.loop  = awloop;
        r.beats_left = kvips_atop_r_beats(awatop, awlen);
        r.from_atomic = 1'b1;
        r.pri   = w.pri;
        r.mmuv  = awmmuvalid;
        r.tf    = 2'd0;
        kvips_x5_rd_q[awid].push_back(r);
      end
    end
    if (arvalid && arready) begin
      kvips_x5_rd_t r;
      if (kvips_x5_atomic_open(arid, 1'b1))
        kvips_axi5_fail(26, $sformatf("read request uses ARID 0x%0h of an outstanding atomic", arid));
      if (aridunq && !kvips_axi5_unq_en)
        kvips_axi5_fail(28, "ARIDUNQ asserted on a link without Unique_ID_Support");
      else if (aridunq && (kvips_x5_n(arid, 1'b0) != 0))
        kvips_axi5_fail(28, $sformatf("ARIDUNQ asserted while a read with ARID 0x%0h is outstanding", arid));
      else if (kvips_x5_unq_open_r(arid))
        kvips_axi5_fail(28, $sformatf("read reuses ARID 0x%0h of an outstanding ARIDUNQ read", arid));
      if ((kvips_axi5_untr_ver >= 3) && kvips_x5_mmuv_mix(arid, 1'b0, armmuvalid))
        kvips_axi5_fail(42, $sformatf("ARMMUVALID=%0d while a read with ARID 0x%0h and the other value is outstanding",
                                      armmuvalid, arid));
      r.idunq = aridunq;
      r.trace = artrace;
      r.loop  = arloop;
      r.beats_left = int'(arlen) + 1;
      r.from_atomic = 1'b0;
      r.pri   = kvips_x5_pri(kvips_ext_t'(ar_ext));
      r.mmuv  = armmuvalid;
      r.tf    = 2'd0;
      kvips_x5_rd_q[arid].push_back(r);
    end
  end
end
// verilator lint_on BLKSEQ

`undef AXI5_CLK
