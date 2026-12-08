//------------------------------------------------------------------------------
// AXI5 Configuration
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_CFG_SVH
`define KVIPS_AXI5_CFG_SVH

class axi5_agent_cfg #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_object;

`ifdef VERILATOR
  virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) vif;
`else
  typedef virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) axi5_vif_t;
  axi5_vif_t vif;
`endif

  bit is_master = 1'b1;
  bit is_slave  = 1'b0;

  // ---------------------------------------------------------------------------
  // AXI5 interface properties (AMBA AXI Issue L).  Both ends of a link must
  // agree.  The agent copies them into the interface for the assertions.
  // ---------------------------------------------------------------------------
  bit          atomic_transactions = 1'b0;   // Atomic_Transactions, A6.4.10
  bit          unique_id_support   = 1'b0;   // Unique_ID_Support, A5.2
  bit          poison              = 1'b0;   // Poison, A16.1
  bit          data_check          = 1'b0;   // Check_Type = Odd_Parity_Byte_Data, A16.2
  bit          wakeup_signals      = 1'b0;   // Wakeup_Signals, A14.1
  bit          trace_signals       = 1'b0;   // Trace_Signals, A12.3
  int unsigned loop_w_width        = 0;      // LOOP_W_WIDTH 0..8, A12.4
  int unsigned loop_r_width        = 0;      // LOOP_R_WIDTH 0..8, A12.4
  bit          rme_support         = 1'b0;   // RME_Support (AxNSE), A4.5.4
  bit          mec_support         = 1'b0;   // MEC_Support (AxMECID, 16 bits), A4.6; needs RME
  bit          nsaid_support       = 1'b0;   // NSAccess_Identifiers (AxNSAID), A10.1
  bit          pbha_support        = 1'b0;   // PBHA_Support (AxPBHA), A10.2
  int unsigned subsysid_width      = 0;      // SUBSYSID_WIDTH 0..8, A10.3
  int unsigned mpam_support        = 0;      // MPAM_Support: 0 False, 9 MPAM_9_1, 12 MPAM_12_1 (A12.1)
  int unsigned untranslated        = 0;      // Untranslated_Transactions: 0 False, 1..4 = v1..v4 (A13.2)
  int unsigned sid_width           = 0;      // SID_WIDTH 0..32, A13.4.2
  int unsigned ssid_width          = 0;      // SSID_WIDTH 0..20, A13.4.3
  bit          mmuflow_present     = 1'b0;   // MMUFLOW_Present (AxMMUATST in v1, AxMMUFLOW from v2), A13.6
  bit          busy_support        = 1'b0;   // Busy_Support (BBUSY, RBUSY), A3.3.3
  bit          qos_accept          = 1'b0;   // QoS_Accept (VAWQOSACCEPT, VARQOSACCEPT), A4.8.2
  bit          parity_all          = 1'b0;   // Check_Type = Odd_Parity_Byte_All, A16.2; includes data_check

  // Copy the properties above into the interface's assertion switches in the
  // agent's connect phase.  Turn it off when several agents with different
  // views share one interface and the test sets the switches itself.
  bit          push_props_to_vif   = 1'b1;

  // Master: AWAKEUP is raised this many cycles before the first VALID of a
  // burst of activity (A14.1.1 recommends at least one) and dropped after the
  // manager has been idle this many cycles.
  int unsigned wakeup_lead_cycles  = 1;
  int unsigned wakeup_idle_cycles  = 4;
  // Slave: hold AWREADY, WREADY and ARREADY low until AWAKEUP is high
  // (permitted by A14.1.1).
  bit          slave_wait_wakeup   = 1'b0;

  // Trace echo (BTRACE/RTRACE follow AWTRACE/ARTRACE) is a recommendation in
  // A12.3, so the protocol checker reports a mismatch as a warning unless this
  // is set.
  bit          trace_echo_strict   = 1'b0;
  // Master: A6.4.4 lets an AtomicStore share its ID with outstanding reads.
  // Set this for a subordinate that cannot cope, and the master keeps every
  // atomic's ID free on both channels.
  bit          atomic_id_both_channels = 1'b0;

  // Master: with QoS_Accept, hold a request whose AxQOS is below the
  // subordinate's VAxQOSACCEPT for up to this many cycles, then send it
  // anyway (A4.8.2 permits it; 0 sends at once and ignores the signals).
  int unsigned master_qos_accept_wait = 0;
  // Slave: with QoS_Accept, VAWQOSACCEPT and VARQOSACCEPT take a new random
  // value up to slave_qos_accept_max every slave_qos_accept_period cycles
  // (period 0 holds them at slave_qos_accept_max).
  int unsigned slave_qos_accept_period = 0;
  logic [3:0]  slave_qos_accept_max    = 4'h0;
  // Slave: with Busy_Support, BBUSY/RBUSY report how many responses are queued
  // (0, 1-2, 3-5, 6 or more); with slave_busy_random they are random.
  bit          slave_busy_random     = 1'b0;
  // Slave: per cent of untranslated requests that use the PRI flow which it
  // terminates with TRANSFAULT on B or on every R beat (A13.6.4).
  int unsigned slave_transfault_pct  = 0;

  // Slave: negative-test faults in the responses it drives.  Each bit breaks
  // one AXI5 rule so the checks can be shown to fire.
  //   [0] BLOOP != AWLOOP     [1] RLOOP != ARLOOP     [2] BIDUNQ wrong
  //   [3] RIDUNQ wrong        [4] RDATACHK even parity [5] BTRACE/RTRACE wrong
  //   [6] one atomic R beat short of the A6.4.7 count
  //   [7] TRANSFAULT on a request that did not use the PRI flow
  //   [8] TRANSFAULT on the first R beat only of a PRI read
  //   [9] BBUSY/RBUSY non-zero without Busy_Support
  //   [10] VAxQOSACCEPT non-zero without QoS_Accept
  //   [11] BRESPCHK wrong     [12] RIDCHK[0] wrong    [13] RVALIDCHK not inverted
  logic [15:0] slave_axi5_fault    = '0;
  // Master: negative-test faults in its check signals (Odd_Parity_Byte_All).
  //   [0] AWADDRCHK[0] wrong  [1] WSTRBCHK[0] wrong  [2] ARLENCHK wrong
  logic [2:0]  master_parity_fault = '0;

  // Monitor enable (analysis + stats). Disable when multiple agents share the
  // same vif to avoid duplicate transaction capture.
  bit monitor_enable = 1'b1;

  // Independent channel-order checker.  It is normally enabled with the
  // passive monitor and catches orphaned/mis-ordered B/R traffic directly
  // from the interface, rather than relying on monitor reconstruction.
  bit protocol_checker_enable = 1'b1;

  bit trace_enable = 1'b0;

  // Transaction recording (UVM transaction viewing)
  bit    tr_record_enable = 1'b0;
  string tr_stream_name   = "kvips_axi5";

  // Master: allow multiple outstanding by accepting items early and returning
  // responses asynchronously via the sequencer response queue.
  bit          master_pipelined = 1'b0;
  int unsigned max_outstanding_reads  = 1;
  int unsigned max_outstanding_writes = 1;
  // Zero means the per-direction limits above are the only limit.
  int unsigned max_outstanding_total  = 0;
  // When clear, conservatively serialize opposite-direction traffic in the
  // pipelined master. This is useful when an environment requires explicit
  // read/write ordering rather than allowing overlap.
  bit          order_overlapping_rw = 1'b1;
  // Optional dependency-aware alternative to the legacy all-or-nothing
  // opposite-direction serialization policy.
  axi5_rw_order_mode_e rw_order_mode = AXI5_RW_ORDER_ALLOW;
  // In pipelined mode, flush in-flight requests on reset and return them to
  // the sequence response queue with axi5_item.reset_aborted set.  No AXI B/R
  // response is fabricated because reset has no AXI response encoding.
  bit          master_reset_flush = 1'b1;
  // Convert handshake timeouts into a completed UVM item instead of a fatal.
  // The AXI bus itself has no timeout response encoding.
  bit          timeout_recovery_enable = 1'b0;

  // Configurable policy masks for address-channel sidebands.  Bit N permits
  // value N; all values are permitted by default so existing environments do
  // not acquire an implicit security/cache/QoS policy.
  bit          sideband_policy_enable = 1'b0;
  logic [7:0]  sideband_prot_allow_mask = 8'hff;
  logic [15:0] sideband_cache_allow_mask = 16'hffff;
  logic [15:0] sideband_qos_allow_mask = 16'hffff;
  logic [15:0] sideband_region_allow_mask = 16'hffff;

  // Slave: response scheduling knobs
  bit          slave_reorder_b  = 1'b0;
  bit          slave_interleave_r = 1'b0;
  bit          slave_reorder_r = 1'b0;
  int unsigned slave_b_accum_cycles = 0;
  int unsigned slave_r_accum_cycles = 0;
  // Zero means unlimited, preserving the original slave behavior.
  int unsigned slave_max_outstanding_wr = 0;
  int unsigned slave_max_outstanding_rd = 0;

  // Slave: exclusive access support (AXI5 AxLOCK)
  bit          slave_exclusive_enable    = 1'b1;
  int unsigned slave_exclusive_max_bytes = 128;

  // Master knobs
  int unsigned inter_txn_gap_min = 0;
  int unsigned inter_txn_gap_max = 0;
  int unsigned master_aw_delay_min = 0;
  int unsigned master_aw_delay_max = 0;
  int unsigned master_w_beat_gap_min = 0;
  int unsigned master_w_beat_gap_max = 0;
  int unsigned master_ar_delay_min = 0;
  int unsigned master_ar_delay_max = 0;
  bit          master_rready_random = 1'b0;
  int unsigned master_rready_low_min = 0;
  int unsigned master_rready_low_max = 5;
  bit          master_bready_random = 1'b0;
  int unsigned master_bready_low_min = 0;
  int unsigned master_bready_low_max = 5;

  // Slave knobs
  bit          slave_mem_enable = 1'b1;
  int unsigned slave_mem_bytes  = 64*1024;
  // Slave memory address mapping:
  // - The memory model is a byte array [0:slave_mem_bytes-1]
  // - Transactions index into it using (addr - slave_mem_base)
  // - Optionally wrap addresses modulo slave_mem_bytes
  longint unsigned slave_mem_base = 0;
  bit             slave_mem_wrap = 1'b0;
  axi5_uninit_read_policy_e slave_uninit_read_policy = AXI5_UNINIT_ZERO;
  logic [7:0]               slave_uninit_fill = 8'h00;
  bit                       slave_uninit_read_warn = 1'b0;
  bit                       slave_clear_mem_on_reset = 1'b0;

  // Slave: error-response injection (simple address-range based model).
  // If enabled and the transaction overlaps [slave_err_start, slave_err_end],
  // then the slave responds with slave_err_resp and does not update memory.
  bit          slave_err_enable  = 1'b0;
  bit          slave_err_on_read  = 1'b1;
  bit          slave_err_on_write = 1'b1;
  logic [ADDR_W-1:0] slave_err_start = '0;
  logic [ADDR_W-1:0] slave_err_end   = '0;
  axi5_resp_e   slave_err_resp   = AXI5_RESP_DECERR;
  int unsigned  slave_rd_slverr_rate_pct = 0;
  int unsigned  slave_rd_decerr_rate_pct = 0;
  int unsigned  slave_wr_slverr_rate_pct = 0;
  int unsigned  slave_wr_decerr_rate_pct = 0;

  // Optional address decode.  A transfer that touches an unmapped byte returns
  // DECERR.  Regions are inclusive and may be populated with add_slave_region.
  bit                       slave_region_decode_enable = 1'b0;
  logic [ADDR_W-1:0]        slave_region_start[$];
  logic [ADDR_W-1:0]        slave_region_end[$];

  int unsigned ready_min = 0;  // random-ready (per cycle) min delay
  int unsigned ready_max = 0;  // random-ready (per cycle) max delay
  int unsigned resp_min  = 0;  // response latency (cycles)
  int unsigned resp_max  = 0;
  int unsigned slave_aw_ready_min = 0;
  int unsigned slave_aw_ready_max = 0;
  int unsigned slave_w_ready_min  = 0;
  int unsigned slave_w_ready_max  = 0;
  int unsigned slave_ar_ready_min = 0;
  int unsigned slave_ar_ready_max = 0;
  int unsigned slave_b_resp_min   = 0;
  int unsigned slave_b_resp_max   = 0;
  int unsigned slave_r_resp_min   = 0;
  int unsigned slave_r_resp_max   = 0;
  bit          slave_aw_random_ready = 1'b0;
  bit          slave_force_aw_stall = 1'b0;
  bit          slave_w_random_ready  = 1'b0;
  bit          slave_ar_random_ready = 1'b0;
  int unsigned slave_r_beat_delays[];

  // Timeouts (0 disables)
  int unsigned handshake_timeout_cycles = 100000;

  // Statistics
  bit stats_enable = 1'b0;
  int unsigned stats_window_cycles = 0; // 0 disables windowed reporting

  // Functional coverage (monitor-based)
  bit coverage_enable = 1'b0;

  function new(string name = "axi5_agent_cfg");
    super.new(name);
  endfunction

  function void apply_plusargs();
    int unsigned v;
    if ($value$plusargs("KVIPS_AXI5_COV=%d", v)) coverage_enable = (v != 0);
    if ($value$plusargs("KVIPS_COV=%d", v)) coverage_enable = (v != 0);
    if ($test$plusargs("KVIPS_FCOV")) coverage_enable = 1'b1;
    if ($test$plusargs("KVIPS_AXI5_TRACE")) trace_enable = 1'b1;
    if ($test$plusargs("KVIPS_AXI5_TR_RECORD")) tr_record_enable = 1'b1;
  endfunction

  // Turn on every AXI5 feature KVIPS supports, with loopback width w.
  function void enable_all_axi5(int unsigned w = 8);
    atomic_transactions = 1'b1;
    unique_id_support   = 1'b1;
    poison              = 1'b1;
    data_check          = 1'b1;
    wakeup_signals      = 1'b1;
    trace_signals       = 1'b1;
    loop_w_width        = w;
    loop_r_width        = w;
  endfunction

  // The AXI5 extensions as a set: RME with MEC, NSAID, PBHA, SUBSYSID_WIDTH 8,
  // MPAM_12_1, untranslated transactions version v (with MMUFLOW, SID 32 and
  // SSID 20 bits), Busy and QoS accept.
  function void enable_all_ext(int unsigned v = 4);
    rme_support     = 1'b1;
    mec_support     = 1'b1;
    nsaid_support   = 1'b1;
    pbha_support    = 1'b1;
    subsysid_width  = 8;
    mpam_support    = 12;
    untranslated    = v;
    sid_width       = 32;
    ssid_width      = 20;
    mmuflow_present = 1'b1;
    busy_support    = 1'b1;
    qos_accept      = 1'b1;
  endfunction

  // MPAM_WIDTH from MPAM_Support and RME_Support (A12.1.2).
  function int unsigned mpam_width();
    if (mpam_support == 9)  return rme_support ? 12 : 11;
    if (mpam_support == 12) return rme_support ? 15 : 14;
    return 0;
  endfunction

  // BRESP_WIDTH and RRESP_WIDTH: 3 once untranslated transactions are v2 or
  // later (Tables A3.27 and A3.30), else 2.
  function int unsigned resp_width();
    return (untranslated >= 2) ? 3 : 2;
  endfunction

  // Is the request untranslated?  v1 and v2 have no AxMMUVALID, so every
  // request is; from v3 AxMMUVALID says (A13.7).
  function bit req_untranslated(axi5_req_ext_t e);
    if (untranslated == 0) return 1'b0;
    if (untranslated <= 2) return 1'b1;
    return e.mmuvalid;
  endfunction

  // An untranslated request that uses the PRI flow, the only kind that may
  // get TRANSFAULT (A13.6.4).
  function bit req_pri(axi5_req_ext_t e);
    return req_untranslated(e) && (untranslated >= 2) && mmuflow_present && (e.mmuflow == AXI5_FLOW_PRI);
  endfunction

  // The attributes as the link carries them: fields the properties leave out
  // are cleared, and widths are applied.
  function axi5_req_ext_t mask_ext(axi5_req_ext_t e);
    axi5_req_ext_t m;
    m = e;
    if (!rme_support) m.nse = 1'b0;
    if (!mec_support) m.mecid = '0;
    if (!nsaid_support) m.nsaid = '0;
    if (!pbha_support) m.pbha = '0;
    m.subsysid = (subsysid_width >= 8) ? m.subsysid : (m.subsysid & 8'((1 << subsysid_width) - 1));
    m.mpam = m.mpam & 15'((1 << mpam_width()) - 1);
    if (untranslated == 0) begin
      m.mmuvalid = 1'b0; m.mmusecsid = '0; m.mmusid = '0; m.mmussidv = 1'b0; m.mmussid = '0;
      m.mmuatst = 1'b0; m.mmuflow = '0;
    end else begin
      if (untranslated <= 2) m.mmuvalid = 1'b1;   // no AxMMUVALID: its default
      if (!rme_support) m.mmusecsid[1] = 1'b0;
      m.mmusid  = (sid_width >= 32) ? m.mmusid : (m.mmusid & 32'((64'h1 << sid_width) - 1));
      m.mmussid = m.mmussid & 20'((1 << ssid_width) - 1);
      if (ssid_width == 0) m.mmussidv = 1'b0;
      if (!(mmuflow_present && untranslated == 1)) m.mmuatst = 1'b0;
      if (!(mmuflow_present && untranslated >= 2)) m.mmuflow = '0;
    end
    return m;
  endfunction

  function logic [7:0] loop_w_mask();
    return (loop_w_width >= 8) ? 8'hff : 8'((1 << loop_w_width) - 1);
  endfunction

  function logic [7:0] loop_r_mask();
    return (loop_r_width >= 8) ? 8'hff : 8'((1 << loop_r_width) - 1);
  endfunction

  function void add_slave_region(logic [ADDR_W-1:0] start_addr, logic [ADDR_W-1:0] end_addr);
    slave_region_start.push_back(start_addr);
    slave_region_end.push_back(end_addr);
  endfunction

  function void set_role_master();
    is_master = 1'b1;
    is_slave  = 1'b0;
  endfunction

  function void set_role_slave();
    is_master = 1'b0;
    is_slave  = 1'b1;
  endfunction

`ifdef VERILATOR
  /* verilator lint_off WIDTHEXPAND */
  /* verilator lint_off WIDTHTRUNC */
`endif
  `uvm_object_param_utils_begin(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))
    `uvm_field_int(is_master, UVM_DEFAULT)
    `uvm_field_int(is_slave,  UVM_DEFAULT)
    `uvm_field_int(atomic_transactions, UVM_DEFAULT)
    `uvm_field_int(unique_id_support, UVM_DEFAULT)
    `uvm_field_int(poison, UVM_DEFAULT)
    `uvm_field_int(data_check, UVM_DEFAULT)
    `uvm_field_int(wakeup_signals, UVM_DEFAULT)
    `uvm_field_int(trace_signals, UVM_DEFAULT)
    `uvm_field_int(loop_w_width, UVM_DEFAULT)
    `uvm_field_int(loop_r_width, UVM_DEFAULT)
    `uvm_field_int(rme_support, UVM_DEFAULT)
    `uvm_field_int(mec_support, UVM_DEFAULT)
    `uvm_field_int(nsaid_support, UVM_DEFAULT)
    `uvm_field_int(pbha_support, UVM_DEFAULT)
    `uvm_field_int(subsysid_width, UVM_DEFAULT)
    `uvm_field_int(mpam_support, UVM_DEFAULT)
    `uvm_field_int(untranslated, UVM_DEFAULT)
    `uvm_field_int(sid_width, UVM_DEFAULT)
    `uvm_field_int(ssid_width, UVM_DEFAULT)
    `uvm_field_int(mmuflow_present, UVM_DEFAULT)
    `uvm_field_int(busy_support, UVM_DEFAULT)
    `uvm_field_int(qos_accept, UVM_DEFAULT)
    `uvm_field_int(parity_all, UVM_DEFAULT)
    `uvm_field_int(master_parity_fault, UVM_DEFAULT)
    `uvm_field_int(master_qos_accept_wait, UVM_DEFAULT)
    `uvm_field_int(slave_qos_accept_period, UVM_DEFAULT)
    `uvm_field_int(slave_qos_accept_max, UVM_DEFAULT)
    `uvm_field_int(slave_busy_random, UVM_DEFAULT)
    `uvm_field_int(slave_transfault_pct, UVM_DEFAULT)
    `uvm_field_int(push_props_to_vif, UVM_DEFAULT)
    `uvm_field_int(wakeup_lead_cycles, UVM_DEFAULT)
    `uvm_field_int(wakeup_idle_cycles, UVM_DEFAULT)
    `uvm_field_int(slave_wait_wakeup, UVM_DEFAULT)
    `uvm_field_int(trace_echo_strict, UVM_DEFAULT)
    `uvm_field_int(atomic_id_both_channels, UVM_DEFAULT)
    `uvm_field_int(slave_axi5_fault, UVM_DEFAULT)
    `uvm_field_int(monitor_enable, UVM_DEFAULT)
    `uvm_field_int(protocol_checker_enable, UVM_DEFAULT)
    `uvm_field_int(trace_enable, UVM_DEFAULT)
    `uvm_field_int(tr_record_enable, UVM_DEFAULT)
    `uvm_field_string(tr_stream_name, UVM_DEFAULT)
    `uvm_field_int(master_pipelined, UVM_DEFAULT)
    `uvm_field_int(max_outstanding_reads, UVM_DEFAULT)
    `uvm_field_int(max_outstanding_writes, UVM_DEFAULT)
    `uvm_field_int(max_outstanding_total, UVM_DEFAULT)
    `uvm_field_int(order_overlapping_rw, UVM_DEFAULT)
    `uvm_field_enum(axi5_rw_order_mode_e, rw_order_mode, UVM_DEFAULT)
    `uvm_field_int(master_reset_flush, UVM_DEFAULT)
    `uvm_field_int(timeout_recovery_enable, UVM_DEFAULT)
    `uvm_field_int(sideband_policy_enable, UVM_DEFAULT)
    `uvm_field_int(sideband_prot_allow_mask, UVM_DEFAULT)
    `uvm_field_int(sideband_cache_allow_mask, UVM_DEFAULT)
    `uvm_field_int(sideband_qos_allow_mask, UVM_DEFAULT)
    `uvm_field_int(sideband_region_allow_mask, UVM_DEFAULT)
    `uvm_field_int(slave_reorder_b, UVM_DEFAULT)
    `uvm_field_int(slave_interleave_r, UVM_DEFAULT)
    `uvm_field_int(slave_reorder_r, UVM_DEFAULT)
    `uvm_field_int(slave_b_accum_cycles, UVM_DEFAULT)
    `uvm_field_int(slave_r_accum_cycles, UVM_DEFAULT)
    `uvm_field_int(slave_max_outstanding_wr, UVM_DEFAULT)
    `uvm_field_int(slave_max_outstanding_rd, UVM_DEFAULT)
    `uvm_field_int(slave_exclusive_enable, UVM_DEFAULT)
    `uvm_field_int(slave_exclusive_max_bytes, UVM_DEFAULT)
    `uvm_field_int(inter_txn_gap_min, UVM_DEFAULT)
    `uvm_field_int(inter_txn_gap_max, UVM_DEFAULT)
    `uvm_field_int(master_aw_delay_min, UVM_DEFAULT)
    `uvm_field_int(master_aw_delay_max, UVM_DEFAULT)
    `uvm_field_int(master_w_beat_gap_min, UVM_DEFAULT)
    `uvm_field_int(master_w_beat_gap_max, UVM_DEFAULT)
    `uvm_field_int(master_ar_delay_min, UVM_DEFAULT)
    `uvm_field_int(master_ar_delay_max, UVM_DEFAULT)
    `uvm_field_int(master_rready_random, UVM_DEFAULT)
    `uvm_field_int(master_rready_low_min, UVM_DEFAULT)
    `uvm_field_int(master_rready_low_max, UVM_DEFAULT)
    `uvm_field_int(master_bready_random, UVM_DEFAULT)
    `uvm_field_int(master_bready_low_min, UVM_DEFAULT)
    `uvm_field_int(master_bready_low_max, UVM_DEFAULT)
    `uvm_field_int(slave_mem_enable, UVM_DEFAULT)
    `uvm_field_int(slave_mem_bytes, UVM_DEFAULT)
    `uvm_field_int(slave_mem_base, UVM_DEFAULT)
    `uvm_field_int(slave_mem_wrap, UVM_DEFAULT)
    `uvm_field_enum(axi5_uninit_read_policy_e, slave_uninit_read_policy, UVM_DEFAULT)
    `uvm_field_int(slave_uninit_fill, UVM_DEFAULT)
    `uvm_field_int(slave_uninit_read_warn, UVM_DEFAULT)
    `uvm_field_int(slave_clear_mem_on_reset, UVM_DEFAULT)
    `uvm_field_int(slave_err_enable, UVM_DEFAULT)
    `uvm_field_int(slave_err_on_read, UVM_DEFAULT)
    `uvm_field_int(slave_err_on_write, UVM_DEFAULT)
    `uvm_field_int(slave_err_start, UVM_DEFAULT)
    `uvm_field_int(slave_err_end, UVM_DEFAULT)
    `uvm_field_enum(axi5_resp_e, slave_err_resp, UVM_DEFAULT)
    `uvm_field_int(slave_rd_slverr_rate_pct, UVM_DEFAULT)
    `uvm_field_int(slave_rd_decerr_rate_pct, UVM_DEFAULT)
    `uvm_field_int(slave_wr_slverr_rate_pct, UVM_DEFAULT)
    `uvm_field_int(slave_wr_decerr_rate_pct, UVM_DEFAULT)
    `uvm_field_int(slave_region_decode_enable, UVM_DEFAULT)
    `uvm_field_int(ready_min, UVM_DEFAULT)
    `uvm_field_int(ready_max, UVM_DEFAULT)
    `uvm_field_int(resp_min, UVM_DEFAULT)
    `uvm_field_int(resp_max, UVM_DEFAULT)
    `uvm_field_int(slave_aw_ready_min, UVM_DEFAULT)
    `uvm_field_int(slave_aw_ready_max, UVM_DEFAULT)
    `uvm_field_int(slave_w_ready_min, UVM_DEFAULT)
    `uvm_field_int(slave_w_ready_max, UVM_DEFAULT)
    `uvm_field_int(slave_ar_ready_min, UVM_DEFAULT)
    `uvm_field_int(slave_ar_ready_max, UVM_DEFAULT)
    `uvm_field_int(slave_b_resp_min, UVM_DEFAULT)
    `uvm_field_int(slave_b_resp_max, UVM_DEFAULT)
    `uvm_field_int(slave_r_resp_min, UVM_DEFAULT)
    `uvm_field_int(slave_r_resp_max, UVM_DEFAULT)
    `uvm_field_int(slave_aw_random_ready, UVM_DEFAULT)
    `uvm_field_int(slave_force_aw_stall, UVM_DEFAULT)
    `uvm_field_int(slave_w_random_ready, UVM_DEFAULT)
    `uvm_field_int(slave_ar_random_ready, UVM_DEFAULT)
    `uvm_field_int(handshake_timeout_cycles, UVM_DEFAULT)
    `uvm_field_int(stats_enable, UVM_DEFAULT)
    `uvm_field_int(stats_window_cycles, UVM_DEFAULT)
    `uvm_field_int(coverage_enable, UVM_DEFAULT)
  `uvm_object_utils_end
`ifdef VERILATOR
  /* verilator lint_on WIDTHTRUNC */
  /* verilator lint_on WIDTHEXPAND */
`endif

endclass

class axi5_ready_ctrl_item #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_sequence_item;
  rand axi5_ready_channel_e channel;
  rand int unsigned         low_min;
  rand int unsigned         low_max;
  rand bit                  randomize_ready;
  constraint c_low_order { low_max >= low_min; }
  `uvm_object_param_utils(axi5_ready_ctrl_item#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_ready_ctrl_item");
    super.new(name);
    channel = AXI5_READY_AW;
  endfunction
  function void apply_to_txn(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) txn);
    int unsigned delay;
    delay = randomize_ready ? $urandom_range(low_max, low_min) : low_min;
    case (channel)
      AXI5_READY_AW: txn.aw_delay_cycles = int'(delay);
      AXI5_READY_AR: txn.ar_delay_cycles = int'(delay);
      AXI5_READY_W:  txn.w_beat_gap_cycles = int'(delay);
      default: `uvm_warning("AXI5_PHASE", "B/R ready control applies to configuration, not one transaction")
    endcase
  endfunction
  function void apply_to_cfg(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg);
    case (channel)
      AXI5_READY_AW: begin
        cfg.slave_aw_ready_min = low_min; cfg.slave_aw_ready_max = low_max;
        cfg.slave_aw_random_ready = randomize_ready;
      end
      AXI5_READY_W: begin
        cfg.slave_w_ready_min = low_min; cfg.slave_w_ready_max = low_max;
        cfg.slave_w_random_ready = randomize_ready;
      end
      AXI5_READY_AR: begin
        cfg.slave_ar_ready_min = low_min; cfg.slave_ar_ready_max = low_max;
        cfg.slave_ar_random_ready = randomize_ready;
      end
      AXI5_READY_B: begin
        cfg.master_bready_random = randomize_ready;
        cfg.master_bready_low_min = low_min; cfg.master_bready_low_max = low_max;
      end
      AXI5_READY_R: begin
        cfg.master_rready_random = randomize_ready;
        cfg.master_rready_low_min = low_min; cfg.master_rready_low_max = low_max;
      end
    endcase
  endfunction
endclass

class axi5_env_cfg #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_object;

  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) agent_cfgs[$];

  function new(string name = "axi5_env_cfg");
    super.new(name);
  endfunction

  function void add_agent_cfg(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg);
    agent_cfgs.push_back(cfg);
  endfunction

`ifdef VERILATOR
  /* verilator lint_off WIDTHEXPAND */
  /* verilator lint_off WIDTHTRUNC */
`endif
  `uvm_object_param_utils_begin(axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))
    `uvm_field_queue_object(agent_cfgs, UVM_DEFAULT)
  `uvm_object_utils_end
`ifdef VERILATOR
  /* verilator lint_on WIDTHTRUNC */
  /* verilator lint_on WIDTHEXPAND */
`endif

endclass

`endif // KVIPS_AXI5_CFG_SVH
