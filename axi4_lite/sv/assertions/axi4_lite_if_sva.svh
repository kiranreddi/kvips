//------------------------------------------------------------------------------
// AXI4-Lite SVA (included inside axi4_lite_if)
//------------------------------------------------------------------------------
// Rule numbers refer to axi4_lite/docs/vplan.yaml.
//
// Runtime switches (plusargs):
//   +KVIPS_AXI4L_ASSERT_OFF        disable every assertion below
//   +KVIPS_AXI4L_ASSERT_KNOWN_OFF  disable the X/Z checks on payloads
//   +KVIPS_AXI4L_MAX_OUTS=<n>      fail if more than n writes or reads are
//                                  outstanding (0 = no limit, the default)
//   +KVIPS_AXI4L_EXPECT_RULE=<n>   negative tests: rule Ln is expected to
//                                  fail.  Its failures are counted in
//                                  kvips_axi4l_hits[n] and printed as
//                                  "KVIPS_EXPECTED_FAIL" instead of $error.
//                                  Every other rule still reports $error.
//------------------------------------------------------------------------------

// These three may also be set through a virtual interface at time 0 by a
// test, so the initial block below only overrides them from plusargs.
bit          kvips_axi4l_assert_on = 1'b1;
int unsigned kvips_axi4l_max_outs = 0;
int unsigned kvips_axi4l_expect_rule = 0;
bit          kvips_axi4l_known_on = 1'b1;
int unsigned kvips_axi4l_hits [0:15] = '{default: 0};

// Every assertion reports through here so negative tests can count the
// failure they provoke while any other failure still stops the run.
function automatic void kvips_axi4l_fail(int unsigned rule, string msg);
  if (rule < 16) kvips_axi4l_hits[rule]++;
  if ((kvips_axi4l_expect_rule != 0) && (rule == kvips_axi4l_expect_rule))
    $display("KVIPS_EXPECTED_FAIL AXI4L_SVA L%0d @%0t: %s", rule, $time, msg);
  else
    $error("AXI4L_SVA L%0d: %s", rule, msg);
endfunction

initial begin
  if ($test$plusargs("KVIPS_AXI4L_ASSERT_OFF")) kvips_axi4l_assert_on = 1'b0;
  if ($test$plusargs("KVIPS_AXI4L_ASSERT_KNOWN_OFF")) kvips_axi4l_known_on = 1'b0;
  void'($value$plusargs("KVIPS_AXI4L_MAX_OUTS=%d", kvips_axi4l_max_outs));
  void'($value$plusargs("KVIPS_AXI4L_EXPECT_RULE=%d", kvips_axi4l_expect_rule));
  // AXI4-Lite allows a 32-bit or 64-bit data bus only.
  if (!((DATA_W == 32) || (DATA_W == 64)))
    $error("AXI4L_SVA: DATA_W=%0d is not legal for AXI4-Lite (32 or 64)", DATA_W);
end

// Handshake counters for response-ordering rules.  Counts saturate far above
// any realistic outstanding depth.
int unsigned kvips_axi4l_aw_cnt, kvips_axi4l_w_cnt, kvips_axi4l_b_cnt;
int unsigned kvips_axi4l_ar_cnt, kvips_axi4l_r_cnt;

always @(posedge aclk) begin
  if (!areset_n) begin
    kvips_axi4l_aw_cnt <= 0;
    kvips_axi4l_w_cnt  <= 0;
    kvips_axi4l_b_cnt  <= 0;
    kvips_axi4l_ar_cnt <= 0;
    kvips_axi4l_r_cnt  <= 0;
  end else begin
    if (awvalid && awready) kvips_axi4l_aw_cnt <= kvips_axi4l_aw_cnt + 1;
    if (wvalid  && wready)  kvips_axi4l_w_cnt  <= kvips_axi4l_w_cnt + 1;
    if (bvalid  && bready)  kvips_axi4l_b_cnt  <= kvips_axi4l_b_cnt + 1;
    if (arvalid && arready) kvips_axi4l_ar_cnt <= kvips_axi4l_ar_cnt + 1;
    if (rvalid  && rready)  kvips_axi4l_r_cnt  <= kvips_axi4l_r_cnt + 1;
  end
end

// L1-L5: once VALID is high it stays high, with a stable payload, until READY.
a_axi4l_aw_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  (awvalid && !awready) |=> (awvalid && $stable({awaddr, awprot})))
  else kvips_axi4l_fail(1, "AW VALID dropped or payload changed while stalled");

a_axi4l_w_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  (wvalid && !wready) |=> (wvalid && $stable({wdata, wstrb})))
  else kvips_axi4l_fail(2, "W VALID dropped or payload changed while stalled");

a_axi4l_b_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  (bvalid && !bready) |=> (bvalid && $stable(bresp)))
  else kvips_axi4l_fail(3, "B VALID dropped or BRESP changed while stalled");

a_axi4l_ar_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  (arvalid && !arready) |=> (arvalid && $stable({araddr, arprot})))
  else kvips_axi4l_fail(4, "AR VALID dropped or payload changed while stalled");

a_axi4l_r_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  (rvalid && !rready) |=> (rvalid && $stable({rdata, rresp})))
  else kvips_axi4l_fail(5, "R VALID dropped or payload changed while stalled");

// L6: every VALID is low while reset is asserted (checked from the second
// reset cycle so sources have one edge to respond).
a_axi4l_reset_valid_low: assert property (@(posedge aclk) disable iff (!kvips_axi4l_assert_on)
  (!areset_n && $past(!areset_n)) |-> (!awvalid && !wvalid && !bvalid && !arvalid && !rvalid))
  else kvips_axi4l_fail(6, "a VALID signal is high during reset");

// L7: no X/Z on VALID or READY out of reset.
a_axi4l_ctrl_known: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  !$isunknown({awvalid, awready, wvalid, wready, bvalid, bready, arvalid, arready, rvalid, rready}))
  else kvips_axi4l_fail(7, "X/Z on a VALID or READY signal");

// WDATA bytes whose strobe is low carry no data and may be X.
function automatic bit kvips_axi4l_wdata_known();
  if ($isunknown(wstrb)) return 1'b0;
  for (int b = 0; b < STRB_W; b++)
    if (wstrb[b] && $isunknown(wdata[b*8 +: 8])) return 1'b0;
  return 1'b1;
endfunction

// L8: payloads are known while VALID is high (WDATA only on strobed lanes).
a_axi4l_payload_known: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on || !kvips_axi4l_known_on)
  ((awvalid -> !$isunknown({awaddr, awprot})) &&
   (wvalid  -> kvips_axi4l_wdata_known()) &&
   (bvalid  -> !$isunknown(bresp)) &&
   (arvalid -> !$isunknown({araddr, arprot})) &&
   (rvalid  -> !$isunknown({rdata, rresp}))))
  else kvips_axi4l_fail(8, "X/Z on a payload while VALID is high");

// L9: AXI4-Lite has no exclusive access, so EXOKAY is never a legal response.
a_axi4l_no_exokay: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  ((bvalid -> (bresp != 2'b01)) && (rvalid -> (rresp != 2'b01))))
  else kvips_axi4l_fail(9, "EXOKAY response on AXI4-Lite");

// L10: a write response only after both its address and its data were accepted.
a_axi4l_b_after_aw_w: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  bvalid |-> ((kvips_axi4l_b_cnt < kvips_axi4l_aw_cnt) && (kvips_axi4l_b_cnt < kvips_axi4l_w_cnt)))
  else kvips_axi4l_fail(10, "BVALID without an accepted AW and W");

// L11: a read response only after its address was accepted.
a_axi4l_r_after_ar: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on)
  rvalid |-> (kvips_axi4l_r_cnt < kvips_axi4l_ar_cnt))
  else kvips_axi4l_fail(11, "RVALID without an accepted AR");

// L12: optional outstanding limit.
a_axi4l_max_outs: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axi4l_assert_on || (kvips_axi4l_max_outs == 0))
  (((kvips_axi4l_aw_cnt - kvips_axi4l_b_cnt) <= kvips_axi4l_max_outs) &&
   ((kvips_axi4l_ar_cnt - kvips_axi4l_r_cnt) <= kvips_axi4l_max_outs)))
  else kvips_axi4l_fail(12, "more than +KVIPS_AXI4L_MAX_OUTS transactions outstanding");
