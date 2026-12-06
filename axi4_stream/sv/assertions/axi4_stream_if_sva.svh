//------------------------------------------------------------------------------
// AXI4-Stream SVA (included inside axi4_stream_if)
//------------------------------------------------------------------------------
// Rule numbers refer to axi4_stream/docs/vplan.yaml.  S1-S5 are protocol
// rules; S6 and S7 are optional integration profiles, off until armed.
//
// Runtime switches (plusargs, or set through the virtual interface at time 0):
//   +KVIPS_AXIS_ASSERT_OFF         disable every assertion
//   +KVIPS_AXIS_ASSERT_KNOWN_OFF   disable the X/Z checks (S3, S4)
//   +KVIPS_AXIS_MAX_PKT=<n>        S6: a packet may not exceed n transfers
//   +KVIPS_AXIS_CONTIG_KEEP        S7: TKEEP all ones except a low-aligned
//                                  mask on TLAST (no null bytes mid-packet)
//   +KVIPS_AXIS_EXPECT_RULE=<n>    negative tests: count rule Sn instead of
//                                  reporting $error
//------------------------------------------------------------------------------

bit          kvips_axis_assert_on = 1'b1;
bit          kvips_axis_known_on  = 1'b1;
int unsigned kvips_axis_max_pkt   = 0;
bit          kvips_axis_contig_keep = 1'b0;
int unsigned kvips_axis_expect_rule = 0;
int unsigned kvips_axis_hits [0:15] = '{default: 0};

function automatic void kvips_axis_fail(int unsigned rule, string msg);
  if (rule < 16) kvips_axis_hits[rule]++;
  if ((kvips_axis_expect_rule != 0) && (rule == kvips_axis_expect_rule))
    $display("KVIPS_EXPECTED_FAIL AXIS_SVA S%0d @%0t: %s", rule, $time, msg);
  else
    $error("AXIS_SVA S%0d: %s", rule, msg);
endfunction

initial begin
  if ($test$plusargs("KVIPS_AXIS_ASSERT_OFF")) kvips_axis_assert_on = 1'b0;
  if ($test$plusargs("KVIPS_AXIS_ASSERT_KNOWN_OFF")) kvips_axis_known_on = 1'b0;
  if ($test$plusargs("KVIPS_AXIS_CONTIG_KEEP")) kvips_axis_contig_keep = 1'b1;
  void'($value$plusargs("KVIPS_AXIS_MAX_PKT=%d", kvips_axis_max_pkt));
  void'($value$plusargs("KVIPS_AXIS_EXPECT_RULE=%d", kvips_axis_expect_rule));
  if ((DATA_W % 8) != 0)
    $error("AXIS_SVA: DATA_W=%0d is not a whole number of bytes", DATA_W);
end

// Transfers in the current packet (any TID/TDEST; the length profile S6 is
// meant for single-stream links).
int unsigned kvips_axis_pkt_beats;
always @(posedge aclk) begin
  if (!areset_n) kvips_axis_pkt_beats <= 0;
  else if (tvalid && tready) kvips_axis_pkt_beats <= tlast ? 0 : kvips_axis_pkt_beats + 1;
end

// Data bytes (TKEEP and TSTRB high) must be known.
function automatic bit kvips_axis_data_known();
  if ($isunknown({tkeep, tstrb})) return 1'b0;
  for (int b = 0; b < BYTES; b++)
    if (tkeep[b] && tstrb[b] && $isunknown(tdata[b*8 +: 8])) return 1'b0;
  return 1'b1;
endfunction

// A low-aligned contiguous mask: 0...01...1.
function automatic bit kvips_axis_low_aligned(logic [BYTES-1:0] k);
  logic [BYTES:0] p;
  p = {1'b0, k} + 1'b1;
  return (k != '0) && ((p & {1'b0, k}) == '0);
endfunction

// S1: TVALID stays high, with every payload signal stable, until TREADY.
a_axis_hold: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on)
  (tvalid && !tready) |=> (tvalid && $stable({tdata, tstrb, tkeep, tlast, tid, tdest, tuser})))
  else kvips_axis_fail(1, "TVALID dropped or payload changed while stalled");

// S2: TVALID is low during reset (from the second reset cycle).
a_axis_reset_valid_low: assert property (@(posedge aclk) disable iff (!kvips_axis_assert_on)
  (!areset_n && $past(!areset_n)) |-> !tvalid)
  else kvips_axis_fail(2, "TVALID high during reset");

// S3: no X/Z on TVALID or TREADY out of reset.
a_axis_ctrl_known: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on || !kvips_axis_known_on)
  !$isunknown({tvalid, tready}))
  else kvips_axis_fail(3, "X/Z on TVALID or TREADY");

// S4: control payload and data bytes are known while TVALID is high.
a_axis_payload_known: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on || !kvips_axis_known_on)
  tvalid |-> (!$isunknown({tlast, tid, tdest, tuser}) && kvips_axis_data_known()))
  else kvips_axis_fail(4, "X/Z on TLAST/TID/TDEST/TUSER or a data byte while TVALID is high");

// S5: TKEEP low with TSTRB high is a reserved combination.
a_axis_strb_in_keep: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on)
  tvalid |-> ((tstrb & ~tkeep) == '0))
  else kvips_axis_fail(5, "TSTRB high on a byte whose TKEEP is low (reserved)");

// S6: optional packet length limit.
a_axis_max_pkt: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on || (kvips_axis_max_pkt == 0))
  (tvalid && tready) |-> (kvips_axis_pkt_beats < kvips_axis_max_pkt))
  else kvips_axis_fail(6, "packet longer than +KVIPS_AXIS_MAX_PKT transfers");

// S7: optional continuous aligned stream profile.
a_axis_contig_keep: assert property (@(posedge aclk) disable iff (!areset_n || !kvips_axis_assert_on || !kvips_axis_contig_keep)
  tvalid |-> (tlast ? kvips_axis_low_aligned(tkeep) : (tkeep == '1)))
  else kvips_axis_fail(7, "TKEEP not continuous-aligned (null byte mid-packet or sparse last transfer)");
