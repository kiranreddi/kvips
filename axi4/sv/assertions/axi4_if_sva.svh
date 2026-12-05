//------------------------------------------------------------------------------
// AXI4 SVA (included inside axi4_if)
//------------------------------------------------------------------------------
// This file is `include`'d from `axi4_if.sv` to avoid simulator limitations
// around parameterized-interface ports on standalone assertion modules.
//
// Rule numbers (A1..A22) refer to axi4/docs/vplan.yaml.  They run on every
// simulator, Verilator included (compile with --assert).
//
// Runtime switches (plusargs, or the matching variable set through the
// virtual interface in a test's build phase):
//   +KVIPS_AXI4_ASSERT_OFF           disable all
//   +KVIPS_AXI4_ASSERT_KNOWN         enable the X/Z checks (A14)
//   +KVIPS_AXI4_ASSERT_BURST_OFF     disable the burst legality rules (A8-A12)
//   +KVIPS_AXI4_ASSERT_EXCL_OFF      disable the exclusive-access rules (A13, A18)
//   +KVIPS_AXI4_ASSERT_MAX_OUTS_W=n  A21: at most n outstanding writes
//   +KVIPS_AXI4_ASSERT_MAX_OUTS_R=n  A21: at most n outstanding reads
//   +KVIPS_AXI4_EXPECT_RULE=<n>      negative tests: count rule An instead of
//                                    reporting $error
//------------------------------------------------------------------------------

bit          kvips_axi4_assertions_on   = 1'b1;
bit          kvips_axi4_known_checks_on = 1'b0;
bit          kvips_axi4_burst_checks_on = 1'b1;
bit          kvips_axi4_excl_checks_on  = 1'b1;
int unsigned kvips_axi4_max_outs_w = 0;
int unsigned kvips_axi4_max_outs_r = 0;
int unsigned kvips_axi4_expect_rule = 0;
int unsigned kvips_axi4_hits [0:31] = '{default: 0};

localparam logic [1:0] KVIPS_AXI4_RESP_EXOKAY = 2'b01;

function automatic void kvips_axi4_fail(int unsigned rule, string msg);
  if (rule < 32) kvips_axi4_hits[rule]++;
  if ((kvips_axi4_expect_rule != 0) && (rule == kvips_axi4_expect_rule))
    $display("KVIPS_EXPECTED_FAIL AXI4_SVA A%0d @%0t: %s", rule, $time, msg);
  else
    $error("AXI4_SVA A%0d: %s", rule, msg);
endfunction

initial begin
  if ($test$plusargs("KVIPS_AXI4_ASSERT_OFF"))       kvips_axi4_assertions_on   = 1'b0;
  if ($test$plusargs("KVIPS_AXI4_ASSERT_KNOWN"))     kvips_axi4_known_checks_on = 1'b1;
  if ($test$plusargs("KVIPS_AXI4_ASSERT_BURST_OFF")) kvips_axi4_burst_checks_on = 1'b0;
  if ($test$plusargs("KVIPS_AXI4_ASSERT_EXCL_OFF"))  kvips_axi4_excl_checks_on  = 1'b0;
  void'($value$plusargs("KVIPS_AXI4_ASSERT_MAX_OUTS_W=%d", kvips_axi4_max_outs_w));
  void'($value$plusargs("KVIPS_AXI4_ASSERT_MAX_OUTS_R=%d", kvips_axi4_max_outs_r));
  void'($value$plusargs("KVIPS_AXI4_EXPECT_RULE=%d", kvips_axi4_expect_rule));
end

`ifdef VERILATOR
  `define AXI4_CLK posedge aclk
`else
  `define AXI4_CLK mon_cb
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
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    (awvalid && !awready)
      |=> (awvalid &&
           $stable({awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser}));
`else
    (mon_cb.awvalid && !mon_cb.awready)
      |=> (mon_cb.awvalid &&
           $stable({mon_cb.awid, mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst, mon_cb.awlock, mon_cb.awcache, mon_cb.awprot, mon_cb.awqos, mon_cb.awregion, mon_cb.awuser}));
`endif
endproperty
a_kvips_aw_hold: assert property (kvips_p_aw_hold)
  else kvips_axi4_fail(1, "AW payload changed or AWVALID dropped before AWREADY");

property kvips_p_w_hold;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    (wvalid && !wready)
      |=> (wvalid && $stable({wdata, wstrb, wlast, wuser}));
`else
    (mon_cb.wvalid && !mon_cb.wready)
      |=> (mon_cb.wvalid && $stable({mon_cb.wdata, mon_cb.wstrb, mon_cb.wlast, mon_cb.wuser}));
`endif
endproperty
a_kvips_w_hold: assert property (kvips_p_w_hold)
  else kvips_axi4_fail(2, "W payload changed or WVALID dropped before WREADY");

property kvips_p_b_hold;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    (bvalid && !bready)
      |=> (bvalid && $stable({bid, bresp, buser}));
`else
    (mon_cb.bvalid && !mon_cb.bready)
      |=> (mon_cb.bvalid && $stable({mon_cb.bid, mon_cb.bresp, mon_cb.buser}));
`endif
endproperty
a_kvips_b_hold: assert property (kvips_p_b_hold)
  else kvips_axi4_fail(3, "B payload changed or BVALID dropped before BREADY");

property kvips_p_ar_hold;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    (arvalid && !arready)
      |=> (arvalid &&
           $stable({arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser}));
`else
    (mon_cb.arvalid && !mon_cb.arready)
      |=> (mon_cb.arvalid &&
           $stable({mon_cb.arid, mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst, mon_cb.arlock, mon_cb.arcache, mon_cb.arprot, mon_cb.arqos, mon_cb.arregion, mon_cb.aruser}));
`endif
endproperty
a_kvips_ar_hold: assert property (kvips_p_ar_hold)
  else kvips_axi4_fail(4, "AR payload changed or ARVALID dropped before ARREADY");

property kvips_p_r_hold;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    (rvalid && !rready)
      |=> (rvalid && $stable({rid, rdata, rresp, rlast, ruser}));
`else
    (mon_cb.rvalid && !mon_cb.rready)
      |=> (mon_cb.rvalid && $stable({mon_cb.rid, mon_cb.rdata, mon_cb.rresp, mon_cb.rlast, mon_cb.ruser}));
`endif
endproperty
a_kvips_r_hold: assert property (kvips_p_r_hold)
  else kvips_axi4_fail(5, "R payload changed or RVALID dropped before RREADY");

// Basic legality checks: SIZE vs DATA_W
property kvips_p_aw_size_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    awvalid |-> ((1 << awsize) <= STRB_W);
`else
    mon_cb.awvalid |-> ((1 << mon_cb.awsize) <= STRB_W);
`endif
endproperty
a_kvips_aw_size_legal: assert property (kvips_p_aw_size_legal)
  else kvips_axi4_fail(6, "AWSIZE wider than the data bus");

property kvips_p_ar_size_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
`ifdef VERILATOR
    arvalid |-> ((1 << arsize) <= STRB_W);
`else
    mon_cb.arvalid |-> ((1 << mon_cb.arsize) <= STRB_W);
`endif
endproperty
a_kvips_ar_size_legal: assert property (kvips_p_ar_size_legal)
  else kvips_axi4_fail(6, "ARSIZE wider than the data bus");

// Burst legality checks (AMBA4 AXI4 basics)
property kvips_p_aw_burst_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> (awburst inside {2'b00,2'b01,2'b10});
`else
    mon_cb.awvalid |-> (mon_cb.awburst inside {2'b00,2'b01,2'b10});
`endif
endproperty
a_kvips_aw_burst_legal: assert property (kvips_p_aw_burst_legal)
  else kvips_axi4_fail(7, "reserved AWBURST encoding");

property kvips_p_ar_burst_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> (arburst inside {2'b00,2'b01,2'b10});
`else
    mon_cb.arvalid |-> (mon_cb.arburst inside {2'b00,2'b01,2'b10});
`endif
endproperty
a_kvips_ar_burst_legal: assert property (kvips_p_ar_burst_legal)
  else kvips_axi4_fail(7, "reserved ARBURST encoding");

property kvips_p_aw_len_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    (awvalid && (awburst != 2'b01)) |-> (awlen <= 8'd15);  // INCR may be 1..256 beats
`else
    (mon_cb.awvalid && (mon_cb.awburst != 2'b01)) |-> (mon_cb.awlen <= 8'd15);  // INCR may be 1..256 beats
`endif
endproperty
a_kvips_aw_len_legal: assert property (kvips_p_aw_len_legal)
  else kvips_axi4_fail(8, "AWLEN illegal for the burst type");

property kvips_p_ar_len_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    (arvalid && (arburst != 2'b01)) |-> (arlen <= 8'd15);  // INCR may be 1..256 beats
`else
    (mon_cb.arvalid && (mon_cb.arburst != 2'b01)) |-> (mon_cb.arlen <= 8'd15);  // INCR may be 1..256 beats
`endif
endproperty
a_kvips_ar_len_legal: assert property (kvips_p_ar_len_legal)
  else kvips_axi4_fail(8, "ARLEN illegal for the burst type");

property kvips_p_aw_transaction_size_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> kvips_transaction_size_legal(awlen, awsize);
`else
    mon_cb.awvalid |-> kvips_transaction_size_legal(mon_cb.awlen, mon_cb.awsize);
`endif
endproperty
a_kvips_aw_transaction_size_legal: assert property (kvips_p_aw_transaction_size_legal)
  else kvips_axi4_fail(9, "write burst larger than 4KB");

property kvips_p_ar_transaction_size_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> kvips_transaction_size_legal(arlen, arsize);
`else
    mon_cb.arvalid |-> kvips_transaction_size_legal(mon_cb.arlen, mon_cb.arsize);
`endif
endproperty
a_kvips_ar_transaction_size_legal: assert property (kvips_p_ar_transaction_size_legal)
  else kvips_axi4_fail(9, "read burst larger than 4KB");

property kvips_p_aw_wrap_len_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> ((awburst == 2'b10) ? kvips_wrap_len_legal(awlen) : 1'b1);
`else
    mon_cb.awvalid |-> ((mon_cb.awburst == 2'b10) ? kvips_wrap_len_legal(mon_cb.awlen) : 1'b1);
`endif
endproperty
a_kvips_aw_wrap_len_legal: assert property (kvips_p_aw_wrap_len_legal)
  else kvips_axi4_fail(10, "WRAP write burst length not 2, 4, 8 or 16");

property kvips_p_ar_wrap_len_legal;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> ((arburst == 2'b10) ? kvips_wrap_len_legal(arlen) : 1'b1);
`else
    mon_cb.arvalid |-> ((mon_cb.arburst == 2'b10) ? kvips_wrap_len_legal(mon_cb.arlen) : 1'b1);
`endif
endproperty
a_kvips_ar_wrap_len_legal: assert property (kvips_p_ar_wrap_len_legal)
  else kvips_axi4_fail(10, "WRAP read burst length not 2, 4, 8 or 16");

property kvips_p_aw_wrap_addr_aligned;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> ((awburst == 2'b10) ? kvips_wrap_addr_aligned(awaddr, awlen, awsize) : 1'b1);
`else
    mon_cb.awvalid |-> ((mon_cb.awburst == 2'b10) ? kvips_wrap_addr_aligned(mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize) : 1'b1);
`endif
endproperty
a_kvips_aw_wrap_addr_aligned: assert property (kvips_p_aw_wrap_addr_aligned)
  else kvips_axi4_fail(11, "WRAP write address not aligned to the transfer size");

property kvips_p_ar_wrap_addr_aligned;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> ((arburst == 2'b10) ? kvips_wrap_addr_aligned(araddr, arlen, arsize) : 1'b1);
`else
    mon_cb.arvalid |-> ((mon_cb.arburst == 2'b10) ? kvips_wrap_addr_aligned(mon_cb.araddr, mon_cb.arlen, mon_cb.arsize) : 1'b1);
`endif
endproperty
a_kvips_ar_wrap_addr_aligned: assert property (kvips_p_ar_wrap_addr_aligned)
  else kvips_axi4_fail(11, "WRAP read address not aligned to the transfer size");

property kvips_p_aw_no_4kb_cross;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    awvalid |-> (!kvips_crosses_4kb(awaddr, awlen, awsize, awburst));
`else
    mon_cb.awvalid |-> (!kvips_crosses_4kb(mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst));
`endif
endproperty
a_kvips_aw_no_4kb_cross: assert property (kvips_p_aw_no_4kb_cross)
  else kvips_axi4_fail(12, "write burst crosses a 4KB boundary");

property kvips_p_ar_no_4kb_cross;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_burst_checks_on)
`ifdef VERILATOR
    arvalid |-> (!kvips_crosses_4kb(araddr, arlen, arsize, arburst));
`else
    mon_cb.arvalid |-> (!kvips_crosses_4kb(mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst));
`endif
endproperty
a_kvips_ar_no_4kb_cross: assert property (kvips_p_ar_no_4kb_cross)
  else kvips_axi4_fail(12, "read burst crosses a 4KB boundary");

// Exclusive access restrictions (AXI4, conservative checks)
property kvips_p_aw_excl_restrictions;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_excl_checks_on)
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
  else kvips_axi4_fail(13, "exclusive write breaks the exclusive-access restrictions");

property kvips_p_ar_excl_restrictions;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_excl_checks_on)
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
  else kvips_axi4_fail(13, "exclusive read breaks the exclusive-access restrictions");

// Optional X/Z checks
property kvips_p_known_aw;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_known_checks_on)
`ifdef VERILATOR
    awvalid |-> (!$isunknown({awid, awaddr, awlen, awsize, awburst}));
`else
    mon_cb.awvalid |-> (!$isunknown({mon_cb.awid, mon_cb.awaddr, mon_cb.awlen, mon_cb.awsize, mon_cb.awburst}));
`endif
endproperty
a_kvips_known_aw: assert property (kvips_p_known_aw)
  else kvips_axi4_fail(14, "X/Z on AW while AWVALID");

property kvips_p_known_w;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_known_checks_on)
`ifdef VERILATOR
    wvalid |-> (!$isunknown({wdata, wstrb, wlast}));
`else
    mon_cb.wvalid |-> (!$isunknown({mon_cb.wdata, mon_cb.wstrb, mon_cb.wlast}));
`endif
endproperty
a_kvips_known_w: assert property (kvips_p_known_w)
  else kvips_axi4_fail(14, "X/Z on W while WVALID");

property kvips_p_known_ar;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_known_checks_on)
`ifdef VERILATOR
    arvalid |-> (!$isunknown({arid, araddr, arlen, arsize, arburst}));
`else
    mon_cb.arvalid |-> (!$isunknown({mon_cb.arid, mon_cb.araddr, mon_cb.arlen, mon_cb.arsize, mon_cb.arburst}));
`endif
endproperty
a_kvips_known_ar: assert property (kvips_p_known_ar)
  else kvips_axi4_fail(14, "X/Z on AR while ARVALID");

property kvips_p_known_r;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_known_checks_on)
`ifdef VERILATOR
    rvalid |-> (!$isunknown({rid, rdata, rlast, rresp}));
`else
    mon_cb.rvalid |-> (!$isunknown({mon_cb.rid, mon_cb.rdata, mon_cb.rlast, mon_cb.rresp}));
`endif
endproperty
a_kvips_known_r: assert property (kvips_p_known_r)
  else kvips_axi4_fail(14, "X/Z on R while RVALID");

property kvips_p_known_b;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on || !kvips_axi4_known_checks_on)
`ifdef VERILATOR
    bvalid |-> (!$isunknown({bid, bresp}));
`else
    mon_cb.bvalid |-> (!$isunknown({mon_cb.bid, mon_cb.bresp}));
`endif
endproperty
a_kvips_known_b: assert property (kvips_p_known_b)
  else kvips_axi4_fail(14, "X/Z on B while BVALID");

// -----------------------------------------------------------------------------
// Stateful protocol checks (portable "compliance" starter set)
// -----------------------------------------------------------------------------

typedef struct packed {
  logic [ID_W-1:0] id;
  int unsigned     beats_left;
  bit              lock;
} kvips_wr_ctx_t;

kvips_wr_ctx_t kvips_wr_fifo[$];
bit kvips_wr_done_lock_q[logic [ID_W-1:0]][$];
int unsigned kvips_outs_w;

int unsigned kvips_rd_beats_q[logic [ID_W-1:0]][$];
bit kvips_rd_lock_q[logic [ID_W-1:0]][$];
int unsigned kvips_outs_r;

always_ff @(posedge aclk) begin
  if (!areset_n || !kvips_axi4_assertions_on) begin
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
      kvips_wr_fifo.push_back(ctx);
      kvips_outs_w <= kvips_outs_w + 1;
    end

    if (wvalid && wready) begin
      if (kvips_wr_fifo.size() == 0) begin
        kvips_axi4_fail(15, "W beat with no outstanding AW");
      end else begin
        kvips_wr_ctx_t ctx;
        ctx = kvips_wr_fifo[0];
        if (ctx.beats_left == 0) begin
          kvips_axi4_fail(15, "more W beats than AWLEN+1");
        end else begin
          if ((ctx.beats_left == 1) && !wlast) begin
            kvips_axi4_fail(16, "WLAST missing on the final W beat");
          end
          if ((ctx.beats_left != 1) && wlast) begin
            kvips_axi4_fail(16, "WLAST before the final W beat");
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
            kvips_axi4_fail(16, "WLAST with beats still to come");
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
        kvips_axi4_fail(17, "B response before the write data completed (or unknown BID)");
      end else begin
        bit lock_seen;
        lock_seen = kvips_wr_done_lock_q[bid].pop_front();
        if ((bresp == KVIPS_AXI4_RESP_EXOKAY) && !lock_seen) begin
          kvips_axi4_fail(18, "EXOKAY on a write that was not exclusive");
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
        kvips_axi4_fail(19, "R beat with no outstanding AR for its RID");
      end else begin
        int unsigned beats_left;
        bit lock_seen;
        beats_left = kvips_rd_beats_q[rid][0];
        lock_seen  = kvips_rd_lock_q[rid][0];
        if ((beats_left == 1) && !rlast) begin
          kvips_axi4_fail(20, "RLAST missing on the final R beat");
        end
        if ((beats_left != 1) && rlast) begin
          kvips_axi4_fail(20, "RLAST before the final R beat");
        end
        if (kvips_axi4_excl_checks_on && (rresp == KVIPS_AXI4_RESP_EXOKAY) && !lock_seen) begin
          kvips_axi4_fail(18, "EXOKAY on a read that was not exclusive");
        end
        if (beats_left == 0) begin
          kvips_axi4_fail(19, "more R beats than ARLEN+1");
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
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
    ((kvips_axi4_max_outs_w == 0) || (kvips_outs_w <= kvips_axi4_max_outs_w));
endproperty
a_kvips_outs_w_limit: assert property (kvips_p_outs_w_limit)
  else kvips_axi4_fail(21, "outstanding writes above +KVIPS_AXI4_ASSERT_MAX_OUTS_W");

property kvips_p_outs_r_limit;
  @(`AXI4_CLK) disable iff (!areset_n || !kvips_axi4_assertions_on)
    ((kvips_axi4_max_outs_r == 0) || (kvips_outs_r <= kvips_axi4_max_outs_r));
endproperty
a_kvips_outs_r_limit: assert property (kvips_p_outs_r_limit)
  else kvips_axi4_fail(21, "outstanding reads above +KVIPS_AXI4_ASSERT_MAX_OUTS_R");

// A22: VALIDs are low while reset is held, and none rises before the first
// rising edge with ARESETn high.  Synchronous logic needs one edge to see
// reset, so the check starts with the second cycle of reset.
bit kvips_axi4_in_reset_q;
initial kvips_axi4_in_reset_q = 1'b1;  // treat time 0 as in reset
always @(posedge aclk) kvips_axi4_in_reset_q <= !areset_n;
a_kvips_valid_low_in_reset: assert property (@(posedge aclk) disable iff (!kvips_axi4_assertions_on)
  kvips_axi4_in_reset_q |-> !(awvalid || wvalid || arvalid || bvalid || rvalid))
  else kvips_axi4_fail(22, "a VALID signal is high during reset or on the edge it ends");

`undef AXI4_CLK
