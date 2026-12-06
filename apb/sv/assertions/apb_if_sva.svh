//------------------------------------------------------------------------------
// APB3/APB4 Assertions (interface-bound)
//------------------------------------------------------------------------------
// Rule numbers (P1..P12) refer to apb/docs/vplan.yaml.  They run on every
// simulator, Verilator included (compile with --assert).
//
// Runtime switches (plusargs, or set through the virtual interface in a
// test's build phase):
//   +KVIPS_APB_ASSERT_OFF          disable all
//   +KVIPS_APB_ASSERT_KNOWN_OFF    disable the X/Z checks (P7, P10)
//   +KVIPS_APB_ASSERT_STRICT_OFF   disable the strict rules (P4, P8, P11)
//   +KVIPS_APB_PSTRB_ZERO_OK       allow writes with PSTRB all low (P11 off)
//   +KVIPS_APB_MAX_WAIT=<n>        P12: a transfer may wait at most n cycles
//   +KVIPS_APB_EXPECT_RULE=<n>     negative tests: count rule Pn instead of
//                                  reporting $error
//   +KVIPS_APB_WAKEUP_CHECK        P13 (APB5 profile): PWAKEUP high while PSEL is
//
// Protocol selection:
//   +APB_PROTOCOL=APB3|APB4|APB5 (defaults to APB4 if not specified).  P13 and
//   P14 check the APB5 signals and run only in APB5 mode.
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_IF_SVA_SVH
`define KVIPS_APB_IF_SVA_SVH

  bit          kvips_apb_assert_en = 1'b1;
  bit          kvips_apb_known_en  = 1'b1;
  bit          kvips_apb_strict_en = 1'b1;
  bit          kvips_apb_apb4_en   = 1'b1;
  bit          kvips_apb_zero_strb_ok = 1'b0;
  bit          kvips_apb_apb5_en   = 1'b0;
  bit          kvips_apb_wakeup_chk = 1'b0;
  int unsigned kvips_apb_max_wait  = 0;
  int unsigned kvips_apb_expect_rule = 0;
  int unsigned kvips_apb_hits [0:15] = '{default: 0};

  function automatic void kvips_apb_fail(int unsigned rule, string msg);
    if (rule < 16) kvips_apb_hits[rule]++;
    if ((kvips_apb_expect_rule != 0) && (rule == kvips_apb_expect_rule))
      $display("KVIPS_EXPECTED_FAIL APB_SVA P%0d @%0t: %s", rule, $time, msg);
    else
      $error("APB_SVA P%0d: %s", rule, msg);
  endfunction

  initial begin
    string s;
    if ($test$plusargs("KVIPS_APB_ASSERT_OFF")) kvips_apb_assert_en = 1'b0;
    if ($test$plusargs("KVIPS_APB_ASSERT_KNOWN_OFF")) kvips_apb_known_en = 1'b0;
    if ($test$plusargs("KVIPS_APB_ASSERT_STRICT_OFF")) kvips_apb_strict_en = 1'b0;
    if ($test$plusargs("KVIPS_APB_PSTRB_ZERO_OK")) kvips_apb_zero_strb_ok = 1'b1;
    if ($test$plusargs("KVIPS_APB_WAKEUP_CHECK")) kvips_apb_wakeup_chk = 1'b1;
    void'($value$plusargs("KVIPS_APB_MAX_WAIT=%d", kvips_apb_max_wait));
    void'($value$plusargs("KVIPS_APB_EXPECT_RULE=%d", kvips_apb_expect_rule));
    if ($value$plusargs("APB_PROTOCOL=%s", s)) begin
      if ((s == "APB3") || (s == "apb3")) kvips_apb_apb4_en = 1'b0;
      if ((s == "APB4") || (s == "apb4")) kvips_apb_apb4_en = 1'b1;
      if ((s == "APB5") || (s == "apb5")) begin
        kvips_apb_apb4_en = 1'b1;
        kvips_apb_apb5_en = 1'b1;
      end
    end
  end

`ifdef VERILATOR
  `define APB_SIG(s) s
  `define APB_CLK posedge PCLK
`else
  `define APB_SIG(s) cb_mon.s
  `define APB_CLK cb_mon
`endif

  wire kvips_xfer_setup  = (|`APB_SIG(PSEL)) && !`APB_SIG(PENABLE);
  wire kvips_xfer_access = (|`APB_SIG(PSEL)) &&  `APB_SIG(PENABLE);
  wire kvips_xfer_done   = (|`APB_SIG(PSEL)) &&  `APB_SIG(PENABLE) && `APB_SIG(PREADY);

  // Wait cycles in the current ACCESS phase (for P12).
  int unsigned kvips_apb_wait_cnt;
  always @(`APB_CLK) begin
    if (!PRESETn || !kvips_xfer_access || `APB_SIG(PREADY)) kvips_apb_wait_cnt <= 0;
    else kvips_apb_wait_cnt <= kvips_apb_wait_cnt + 1;
  end

  // P1: PENABLE is only asserted while PSEL is asserted.
  a_penable_only_with_psel: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en)
    `APB_SIG(PENABLE) |-> (|`APB_SIG(PSEL)))
    else kvips_apb_fail(1, "PENABLE high with PSEL low");

  // P2: an ACCESS phase is entered only from a SETUP phase.
  a_setup_precedes_access: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en)
    (kvips_xfer_access && !$past(kvips_xfer_access)) |-> $past(kvips_xfer_setup))
    else kvips_apb_fail(2, "ACCESS phase without a preceding SETUP phase");

  // P3: SETUP lasts one cycle and moves to ACCESS with the same PSEL.
  a_access_follows_setup: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en)
    kvips_xfer_setup |=> (`APB_SIG(PENABLE) && $stable(`APB_SIG(PSEL))))
    else kvips_apb_fail(3, "SETUP phase not followed by ACCESS with the same PSEL");

  // P4: address, control and data stay stable through ACCESS wait states.
  a_stable_during_wait: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_strict_en)
    (kvips_xfer_access && !`APB_SIG(PREADY)) |=>
      ($stable(`APB_SIG(PADDR)) && $stable(`APB_SIG(PWRITE)) && $stable(`APB_SIG(PWDATA)) &&
       $stable(`APB_SIG(PSEL)) && $stable(`APB_SIG(PPROT)) && $stable(`APB_SIG(PSTRB)) &&
       `APB_SIG(PENABLE)))
    else kvips_apb_fail(4, "address/control/data or PENABLE changed during a wait state");

  // P5: address, control and data do not change from SETUP into ACCESS.
  a_stable_into_access: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en)
    kvips_xfer_setup |=>
      ($stable(`APB_SIG(PADDR)) && $stable(`APB_SIG(PWRITE)) && $stable(`APB_SIG(PWDATA)) &&
       $stable(`APB_SIG(PPROT)) && $stable(`APB_SIG(PSTRB))))
    else kvips_apb_fail(5, "address/control/data changed between SETUP and ACCESS");

  // P6: PENABLE drops after the completing ACCESS cycle.
  a_penable_low_after_done: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en)
    kvips_xfer_done |=> !`APB_SIG(PENABLE))
    else kvips_apb_fail(6, "PENABLE still high after the transfer completed");

  // P7: no X/Z on PSEL, PENABLE, PWRITE or PADDR while selected.
  a_known_controls: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_known_en)
    (|`APB_SIG(PSEL)) |-> (!$isunknown(`APB_SIG(PENABLE)) && !$isunknown(`APB_SIG(PWRITE)) &&
                           !$isunknown(`APB_SIG(PADDR)) && !$isunknown(`APB_SIG(PSEL))))
    else kvips_apb_fail(7, "X/Z on PSEL/PENABLE/PWRITE/PADDR while selected");

  // P8: at most one PSEL at a time.
  a_onehot_psel: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_strict_en)
    $onehot0(`APB_SIG(PSEL)))
    else kvips_apb_fail(8, "more than one PSEL asserted");

  // P9 (APB4): write strobes are inactive during a read.
  a_pstrb_low_on_read: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_apb4_en)
    ((|`APB_SIG(PSEL)) && !`APB_SIG(PWRITE)) |-> (`APB_SIG(PSTRB) == '0))
    else kvips_apb_fail(9, "PSTRB active during a read");

  // P10 (APB4): PPROT known while selected.
  a_pprot_known_when_selected: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_known_en || !kvips_apb_apb4_en)
    (|`APB_SIG(PSEL)) |-> !$isunknown(`APB_SIG(PPROT)))
    else kvips_apb_fail(10, "X/Z on PPROT while selected");

  // P11 (APB4, strict): a write enables at least one byte lane.  The spec
  // allows an all-low PSTRB write; +KVIPS_APB_PSTRB_ZERO_OK accepts it.
  a_pstrb_nonzero_on_write: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_strict_en || !kvips_apb_apb4_en || kvips_apb_zero_strb_ok)
    (kvips_xfer_access && `APB_SIG(PWRITE)) |-> (`APB_SIG(PSTRB) != '0))
    else kvips_apb_fail(11, "write with PSTRB all low");

  // P12 (profile, off until armed): a transfer completes within
  // +KVIPS_APB_MAX_WAIT wait states.
  a_max_wait: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || (kvips_apb_max_wait == 0))
    kvips_xfer_access |-> (kvips_apb_wait_cnt <= kvips_apb_max_wait))
    else kvips_apb_fail(12, "transfer waited longer than +KVIPS_APB_MAX_WAIT cycles");

  // P13 (APB5 profile, off until armed): PWAKEUP is high whenever PSEL is.
  // KVIPS masters raise PWAKEUP wakeup_lead_cycles before PSEL and hold it
  // through the transfer.  Arm this when your requester is expected to do the
  // same; check the exact wording against your copy of IHI 0024 (APB5).
  a_pwakeup_with_psel: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_apb5_en || !kvips_apb_wakeup_chk)
    (|`APB_SIG(PSEL)) |-> `APB_SIG(PWAKEUP))
    else kvips_apb_fail(13, "PSEL high with PWAKEUP low");

  // P14 (APB5, strict): PAUSER and PWUSER travel with the address and write
  // data, so they hold steady from SETUP until the transfer completes.
  a_user_stable: assert property (@(`APB_CLK) disable iff (!PRESETn || !kvips_apb_assert_en || !kvips_apb_apb5_en || !kvips_apb_strict_en)
    (kvips_xfer_setup || (kvips_xfer_access && !`APB_SIG(PREADY))) |=>
      ($stable(`APB_SIG(PAUSER)) && $stable(`APB_SIG(PWUSER))))
    else kvips_apb_fail(14, "PAUSER or PWUSER changed during a transfer");

`undef APB_SIG
`undef APB_CLK

`endif // KVIPS_APB_IF_SVA_SVH
