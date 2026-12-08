//------------------------------------------------------------------------------
// AXI5 independent channel-order checker
//------------------------------------------------------------------------------
// This checker observes the interface directly.  It deliberately does not use
// monitor reconstruction or the scoreboard, so orphaned and mis-framed B/R
// traffic is reported even when a monitor-side association would hide it.
//
// AXI5 (AMBA AXI Issue L): atomic read data is matched to its AW (A6.4.7);
// atomic request shape (A6.4.3), atomic ID uniqueness (A6.4.4), the unique ID
// indicator (A5.2), BIDUNQ/RIDUNQ and BLOOP/RLOOP echoes (A5.2, A12.4) and
// WDATACHK/RDATACHK parity (A16.2) are errors.  The trace echo (A12.3) is a
// recommendation, so it is a warning unless cfg.trace_echo_strict is set.
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_PROTOCOL_CHECKER_SVH
`define KVIPS_AXI5_PROTOCOL_CHECKER_SVH

class axi5_protocol_checker #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_component;

  localparam string RID = "AXI5_CHK";
  localparam int STRB_W = DATA_W/8;

`ifdef VERILATOR
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) vif;
`else
  typedef virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) axi5_vif_t;
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  axi5_vif_t vif;
`endif

  typedef struct {
    logic [ID_W-1:0] id;
    int unsigned     beats;
  } aw_state_t;

  typedef struct {
    int unsigned beats_left;
    bit          from_atomic;
    bit          idunq;
    bit          trace;
    logic [7:0]  loop;
    bit          pri;
    bit          mmuv;
    int          tf;     // -1 no beat yet, 1 TRANSFAULT, 0 not
  } rd_state_t;

  // Write requests by AWID until their B.
  typedef struct {
    logic [5:0]  atop;
    bit          idunq;
    bit          trace;
    logic [7:0]  loop;
    bit          pri;
    bit          mmuv;
  } wr_state_t;
  wr_state_t   wr_open[logic [ID_W-1:0]][$];
  longint unsigned axi5_errors;
  longint unsigned axi5_warnings;
  bit              qos_acc_reported;

  aw_state_t aw_q[$];
  int unsigned early_w_bursts[$];
  int unsigned w_beats;
  bit          w_active;
  int unsigned wr_done[logic [ID_W-1:0]][$];
  rd_state_t   rd_q[logic [ID_W-1:0]][$];

  longint unsigned aw_hs;
  longint unsigned w_hs;
  longint unsigned b_hs;
  longint unsigned ar_hs;
  longint unsigned r_hs;
  longint unsigned checker_errors;
  longint unsigned sideband_errors;

  `uvm_component_param_utils(axi5_protocol_checker#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif
    clear_state();
  endfunction

  function void clear_state();
    aw_q.delete();
    early_w_bursts.delete();
    w_beats = 0;
    w_active = 1'b0;
    foreach (wr_done[id]) wr_done[id].delete();
    wr_done.delete();
    foreach (rd_q[id]) rd_q[id].delete();
    rd_q.delete();
    foreach (wr_open[id]) wr_open[id].delete();
    wr_open.delete();
  endfunction

  function void axi5_error(string msg);
    axi5_errors++;
    `uvm_error(RID, msg)
  endfunction

  function bit atomic_open(logic [ID_W-1:0] id, bit rdata_only);
    if (wr_open.exists(id))
      foreach (wr_open[id][i])
        if ((wr_open[id][i].atop != '0) && (!rdata_only || axi5_atop_has_rdata(wr_open[id][i].atop))) return 1'b1;
    if (rd_q.exists(id))
      foreach (rd_q[id][i]) if (rd_q[id][i].from_atomic) return 1'b1;
    return 1'b0;
  endfunction

  function int unsigned n_open(logic [ID_W-1:0] id, bit wr);
    if (wr) return wr_open.exists(id) ? wr_open[id].size() : 0;
    return rd_q.exists(id) ? rd_q[id].size() : 0;
  endfunction

  function bit unq_open(logic [ID_W-1:0] id, bit wr);
    if (wr) begin
      if (wr_open.exists(id)) foreach (wr_open[id][i]) if (wr_open[id][i].idunq) return 1'b1;
    end else begin
      if (rd_q.exists(id)) foreach (rd_q[id][i]) if (rd_q[id][i].idunq && !rd_q[id][i].from_atomic) return 1'b1;
    end
    return 1'b0;
  endfunction

  function void trace_mismatch(string msg);
    if (cfg.trace_echo_strict) axi5_error(msg);
    else begin
      axi5_warnings++;
      `uvm_warning(RID, msg)
    end
  endfunction

  function logic [STRB_W-1:0] parity_of(logic [DATA_W-1:0] d);
    logic [STRB_W-1:0] p;
    for (int b = 0; b < STRB_W; b++) p[b] = axi5_odd_parity8(d[8*b +: 8]);
    return p;
  endfunction

  function void checker_error(string msg);
    checker_errors++;
    `uvm_error(RID, msg)
  endfunction

  function void check_sidebands(bit is_write);
    logic [2:0] prot_v;
    logic [3:0] cache_v;
    logic [3:0] qos_v;
    logic [3:0] region_v;
    if (!cfg.sideband_policy_enable) return;
    prot_v   = is_write ? vif.awprot   : vif.arprot;
    cache_v  = is_write ? vif.awcache  : vif.arcache;
    qos_v    = is_write ? vif.awqos    : vif.arqos;
    region_v = is_write ? vif.awregion : vif.arregion;
    if (!cfg.sideband_prot_allow_mask[prot_v]) begin
      sideband_errors++;
      `uvm_error(RID, $sformatf("%sPROT value %0d rejected by configured policy", is_write ? "AW" : "AR", prot_v))
    end
    if (!cfg.sideband_cache_allow_mask[cache_v]) begin
      sideband_errors++;
      `uvm_error(RID, $sformatf("%sCACHE value %0d rejected by configured policy", is_write ? "AW" : "AR", cache_v))
    end
    if (!cfg.sideband_qos_allow_mask[qos_v]) begin
      sideband_errors++;
      `uvm_error(RID, $sformatf("%sQOS value %0d rejected by configured policy", is_write ? "AW" : "AR", qos_v))
    end
    if (!cfg.sideband_region_allow_mask[region_v]) begin
      sideband_errors++;
      `uvm_error(RID, $sformatf("%sREGION value %0d rejected by configured policy", is_write ? "AW" : "AR", region_v))
    end
  endfunction

  // The AXI5 extension request attributes (A4.5.4, A4.6, A10, A12.1, A13).
  function void check_ext(axi5_req_ext_t e, logic [2:0] prot, string ch);
    axi5_req_ext_t m;
    axi5_pas_e pas;
    bit atst;
    m = cfg.mask_ext(e);
    if (cfg.untranslated < 3) m.mmuvalid = e.mmuvalid;   // no AxMMUVALID below v3
    if (m != e) begin
      if (m.nse != e.nse) axi5_error($sformatf("%sNSE high on a link without RME_Support (A4.5.4)", ch));
      if (m.mecid != e.mecid) axi5_error($sformatf("%sMECID=0x%0h on a link without MEC_Support (A4.6)", ch, e.mecid));
      if (m.nsaid != e.nsaid) axi5_error($sformatf("%sNSAID=0x%0h on a link without NSAccess_Identifiers (A10.1)", ch, e.nsaid));
      if ((m.pbha != e.pbha) || (m.subsysid != e.subsysid))
        axi5_error($sformatf("%sPBHA=0x%0h/%sSUBSYSID=0x%0h not allowed by PBHA_Support or SUBSYSID_WIDTH=%0d (A10.2, A10.3)",
                             ch, e.pbha, ch, e.subsysid, cfg.subsysid_width));
      if (m.mpam != e.mpam) axi5_error($sformatf("%sMPAM=0x%0h wider than MPAM_WIDTH=%0d (A12.1)", ch, e.mpam, cfg.mpam_width()));
      if ((m.mmusecsid != e.mmusecsid) || (m.mmusid != e.mmusid) || (m.mmussidv != e.mmussidv) ||
          (m.mmussid != e.mmussid) || (m.mmuatst != e.mmuatst) || (m.mmuflow != e.mmuflow))
        axi5_error($sformatf("%sMMU signals not allowed by Untranslated_Transactions=v%0d, MMUFLOW_Present=%0d, SID_WIDTH=%0d, SSID_WIDTH=%0d (A13.3)",
                             ch, cfg.untranslated, cfg.mmuflow_present, cfg.sid_width, cfg.ssid_width));
      return;
    end
    pas = axi5_pas(prot, e.nse);
    if ((e.mecid != '0) && (pas != AXI5_PAS_REALM))
      axi5_error($sformatf("%sMECID=0x%0h for a request to the %s PAS; only Realm may use one (Table A4.14)", ch, e.mecid, pas.name()));
    if ((e.nsaid != '0) && (pas != AXI5_PAS_NS))
      axi5_error($sformatf("%sNSAID=0x%0h for a request to the %s PAS; only Non-secure may use one (A10.1.1)", ch, e.nsaid, pas.name()));
    if (!cfg.req_untranslated(e)) return;
    if (!e.mmussidv && (e.mmussid != '0))
      axi5_error($sformatf("%sMMUSSID=0x%0h with %sMMUSSIDV low (A13.4.3)", ch, e.mmussid, ch));
    case (e.mmusecsid)
      AXI5_SECSID_NS:     if (pas != AXI5_PAS_NS)
                            axi5_error($sformatf("%sMMUSECSID Non-secure with the %s PAS (A13.4.1)", ch, pas.name()));
      AXI5_SECSID_SECURE: if (!(pas inside {AXI5_PAS_NS, AXI5_PAS_SECURE}))
                            axi5_error($sformatf("%sMMUSECSID Secure with the %s PAS (A13.4.1)", ch, pas.name()));
      AXI5_SECSID_REALM:  if (!(pas inside {AXI5_PAS_NS, AXI5_PAS_REALM}))
                            axi5_error($sformatf("%sMMUSECSID Realm with the %s PAS (A13.4.1)", ch, pas.name()));
      default:            axi5_error($sformatf("%sMMUSECSID=0b11 is reserved (Table A13.4)", ch));
    endcase
    atst = (cfg.untranslated == 1) ? e.mmuatst : (e.mmuflow == AXI5_FLOW_ATST);
    if (atst && (e.mmusecsid == AXI5_SECSID_SECURE))
      axi5_error($sformatf("%s ATST flow with a Secure stream (A13.6.2)", ch));
    if (atst && (cfg.untranslated <= 2) && e.mmussidv)
      axi5_error($sformatf("%s ATST flow with %sMMUSSIDV high on a v%0d link (A13.6.2)", ch, ch, cfg.untranslated));
  endfunction

  // A13.7: one channel, one ID, one AxMMUVALID among in-flight requests.
  function bit mmuv_mix(logic [ID_W-1:0] id, bit wr, bit mmuv);
    if (cfg.untranslated < 3) return 1'b0;
    if (wr) begin
      if (wr_open.exists(id)) foreach (wr_open[id][i]) if (wr_open[id][i].mmuv != mmuv) return 1'b1;
    end else begin
      if (rd_q.exists(id))
        foreach (rd_q[id][i]) if (!rd_q[id][i].from_atomic && (rd_q[id][i].mmuv != mmuv)) return 1'b1;
    end
    return 1'b0;
  endfunction

  // BRESP or RRESP code (Tables A3.28, A3.31) and TRANSFAULT (A13.6.4).
  function void check_resp(axi5_resp_e r, bit pri, string ch, logic [ID_W-1:0] id);
    if (r inside {AXI5_RESP_CODE4, AXI5_RESP_CODE6, AXI5_RESP_CODE7})
      axi5_error($sformatf("%sRESP=0b%03b for ID 0x%0h: a code this link cannot use (A3.3)", ch, r, id));
    else if ((r == AXI5_RESP_TRANSFAULT) && (cfg.resp_width() < 3))
      axi5_error($sformatf("%sRESP TRANSFAULT for ID 0x%0h on a link with %sRESP_WIDTH 2 (A3.3)", ch, id, ch));
    else if ((r == AXI5_RESP_TRANSFAULT) && !pri)
      axi5_error($sformatf("%sRESP TRANSFAULT for ID 0x%0h, a request that did not use the PRI flow (A13.6.4)", ch, id));
  endfunction

  // ---------------------------------------------------------------------------
  // Check_Type = Odd_Parity_Byte_All (A16.2.3).  A group is right when the
  // ones in its check bit plus its covered bits add up to an odd number.
  // ---------------------------------------------------------------------------
  function bit odd(logic [263:0] v);
    return ($countones(v) % 2) == 1;
  endfunction

  // Check bits chk[n-1:0] against bytes of v.
  function bit odd_bytes(logic [31:0] chk, logic [255:0] v, int unsigned n);
    for (int unsigned i = 0; i < n; i++)
      if (!odd({chk[i], v[8*i +: 8]})) return 1'b0;
    return 1'b1;
  endfunction

  function void pnote(inout string bad, input bit ok, input string name);
    if (!ok) bad = {bad, (bad == "") ? "" : " ", name};
  endfunction

  function void check_parity_all();
    string bad;
    int unsigned idn;
    idn = (ID_W + (cfg.unique_id_support ? 1 : 0) + 7) / 8;
    bad = "";
    pnote(bad, odd({vif.awvalidchk, vif.awvalid}), "AWVALIDCHK");
    pnote(bad, odd({vif.awreadychk, vif.awready}), "AWREADYCHK");
    pnote(bad, odd({vif.wvalidchk, vif.wvalid}), "WVALIDCHK");
    pnote(bad, odd({vif.wreadychk, vif.wready}), "WREADYCHK");
    pnote(bad, odd({vif.bvalidchk, vif.bvalid}), "BVALIDCHK");
    pnote(bad, odd({vif.breadychk, vif.bready}), "BREADYCHK");
    pnote(bad, odd({vif.arvalidchk, vif.arvalid}), "ARVALIDCHK");
    pnote(bad, odd({vif.arreadychk, vif.arready}), "ARREADYCHK");
    pnote(bad, odd({vif.rvalidchk, vif.rvalid}), "RVALIDCHK");
    pnote(bad, odd({vif.rreadychk, vif.rready}), "RREADYCHK");
    if (cfg.wakeup_signals) pnote(bad, odd({vif.awakeupchk, vif.awakeup}), "AWAKEUPCHK");
    if (cfg.qos_accept) begin
      pnote(bad, odd({vif.vawqosacceptchk, vif.vawqosaccept}), "VAWQOSACCEPTCHK");
      pnote(bad, odd({vif.varqosacceptchk, vif.varqosaccept}), "VARQOSACCEPTCHK");
    end
    if (bad != "") axi5_error({"control check signal(s) wrong (A16.2.3): ", bad});
    if (vif.awvalid) begin
      bad = "";
      pnote(bad, odd_bytes(32'(vif.awidchk), 256'({vif.awidunq, vif.awid}), idn), "AWIDCHK");
      pnote(bad, odd_bytes(32'(vif.awaddrchk), 256'(vif.awaddr), (ADDR_W + 7) / 8), "AWADDRCHK");
      pnote(bad, odd({vif.awlenchk, vif.awlen}), "AWLENCHK");
      pnote(bad, odd({vif.awctlchk0, vif.awsize, vif.awburst, vif.awlock, vif.awprot, vif.awnse}), "AWCTLCHK0");
      pnote(bad, odd({vif.awctlchk1, vif.awregion, vif.awcache, vif.awqos}), "AWCTLCHK1");
      if (cfg.atomic_transactions) pnote(bad, odd({vif.awctlchk3, vif.awatop}), "AWCTLCHK3");
      pnote(bad, odd_bytes(32'(vif.awuserchk), 256'(vif.awuser), (USER_W + 7) / 8), "AWUSERCHK");
      if (cfg.trace_signals) pnote(bad, odd({vif.awtracechk, vif.awtrace}), "AWTRACECHK");
      if (cfg.loop_w_width != 0) pnote(bad, odd({vif.awloopchk, vif.awloop}), "AWLOOPCHK");
      if (cfg.untranslated != 0)
        pnote(bad, odd({vif.awmmuchk, vif.awmmuatst, vif.awmmuflow, vif.awmmusecsid, vif.awmmussidv, vif.awmmuvalid}), "AWMMUCHK");
      if (cfg.sid_width != 0) pnote(bad, odd_bytes(32'(vif.awmmusidchk), 256'(vif.awmmusid), (cfg.sid_width + 7) / 8), "AWMMUSIDCHK");
      if (cfg.ssid_width != 0) pnote(bad, odd_bytes(32'(vif.awmmussidchk), 256'(vif.awmmussid), (cfg.ssid_width + 7) / 8), "AWMMUSSIDCHK");
      if (cfg.pbha_support) pnote(bad, odd({vif.awpbhachk, vif.awpbha}), "AWPBHACHK");
      if (cfg.mec_support) pnote(bad, odd_bytes(32'(vif.awmecidchk), 256'(vif.awmecid), 2), "AWMECIDCHK");
      if (cfg.nsaid_support) pnote(bad, odd({vif.awnsaidchk, vif.awnsaid}), "AWNSAIDCHK");
      if (cfg.mpam_support != 0) pnote(bad, odd({vif.awmpamchk, vif.awmpam}), "AWMPAMCHK");
      if (cfg.subsysid_width != 0) pnote(bad, odd({vif.awsubsysidchk, vif.awsubsysid}), "AWSUBSYSIDCHK");
      if (bad != "") axi5_error({"AW check signal(s) wrong (A16.2.3): ", bad});
    end
    if (vif.wvalid) begin
      bad = "";
      pnote(bad, odd_bytes(32'(vif.wstrbchk), 256'(vif.wstrb), (DATA_W + 63) / 64), "WSTRBCHK");
      pnote(bad, odd({vif.wlastchk, vif.wlast}), "WLASTCHK");
      pnote(bad, odd_bytes(32'(vif.wuserchk), 256'(vif.wuser), (USER_W + 7) / 8), "WUSERCHK");
      if (cfg.poison) pnote(bad, odd_bytes(32'(vif.wpoisonchk), 256'(vif.wpoison), (DATA_W + 511) / 512), "WPOISONCHK");
      if (cfg.trace_signals) pnote(bad, odd({vif.wtracechk, vif.wtrace}), "WTRACECHK");
      if (bad != "") axi5_error({"W check signal(s) wrong (A16.2.3): ", bad});
    end
    if (vif.bvalid) begin
      bad = "";
      pnote(bad, odd_bytes(32'(vif.bidchk), 256'({vif.bidunq, vif.bid}), idn), "BIDCHK");
      pnote(bad, odd({vif.brespchk, vif.bresp, vif.bbusy}), "BRESPCHK");
      pnote(bad, odd_bytes(32'(vif.buserchk), 256'(vif.buser), (USER_W + 7) / 8), "BUSERCHK");
      if (cfg.trace_signals) pnote(bad, odd({vif.btracechk, vif.btrace}), "BTRACECHK");
      if (cfg.loop_w_width != 0) pnote(bad, odd({vif.bloopchk, vif.bloop}), "BLOOPCHK");
      if (bad != "") axi5_error({"B check signal(s) wrong (A16.2.3): ", bad});
    end
    if (vif.arvalid) begin
      bad = "";
      pnote(bad, odd_bytes(32'(vif.aridchk), 256'({vif.aridunq, vif.arid}), idn), "ARIDCHK");
      pnote(bad, odd_bytes(32'(vif.araddrchk), 256'(vif.araddr), (ADDR_W + 7) / 8), "ARADDRCHK");
      pnote(bad, odd({vif.arlenchk, vif.arlen}), "ARLENCHK");
      pnote(bad, odd({vif.arctlchk0, vif.arsize, vif.arburst, vif.arlock, vif.arprot, vif.arnse}), "ARCTLCHK0");
      pnote(bad, odd({vif.arctlchk1, vif.arregion, vif.arcache, vif.arqos}), "ARCTLCHK1");
      pnote(bad, odd_bytes(32'(vif.aruserchk), 256'(vif.aruser), (USER_W + 7) / 8), "ARUSERCHK");
      if (cfg.trace_signals) pnote(bad, odd({vif.artracechk, vif.artrace}), "ARTRACECHK");
      if (cfg.loop_r_width != 0) pnote(bad, odd({vif.arloopchk, vif.arloop}), "ARLOOPCHK");
      if (cfg.untranslated != 0)
        pnote(bad, odd({vif.armmuchk, vif.armmuatst, vif.armmuflow, vif.armmusecsid, vif.armmussidv, vif.armmuvalid}), "ARMMUCHK");
      if (cfg.sid_width != 0) pnote(bad, odd_bytes(32'(vif.armmusidchk), 256'(vif.armmusid), (cfg.sid_width + 7) / 8), "ARMMUSIDCHK");
      if (cfg.ssid_width != 0) pnote(bad, odd_bytes(32'(vif.armmussidchk), 256'(vif.armmussid), (cfg.ssid_width + 7) / 8), "ARMMUSSIDCHK");
      if (cfg.pbha_support) pnote(bad, odd({vif.arpbhachk, vif.arpbha}), "ARPBHACHK");
      if (cfg.mec_support) pnote(bad, odd_bytes(32'(vif.armecidchk), 256'(vif.armecid), 2), "ARMECIDCHK");
      if (cfg.nsaid_support) pnote(bad, odd({vif.arnsaidchk, vif.arnsaid}), "ARNSAIDCHK");
      if (cfg.mpam_support != 0) pnote(bad, odd({vif.armpamchk, vif.armpam}), "ARMPAMCHK");
      if (cfg.subsysid_width != 0) pnote(bad, odd({vif.arsubsysidchk, vif.arsubsysid}), "ARSUBSYSIDCHK");
      if (bad != "") axi5_error({"AR check signal(s) wrong (A16.2.3): ", bad});
    end
    if (vif.rvalid) begin
      bad = "";
      pnote(bad, odd_bytes(32'(vif.ridchk), 256'({vif.ridunq, vif.rid}), idn), "RIDCHK");
      pnote(bad, odd({vif.rrespchk, vif.rresp, vif.rbusy}), "RRESPCHK");
      pnote(bad, odd({vif.rlastchk, vif.rlast}), "RLASTCHK");
      pnote(bad, odd_bytes(32'(vif.ruserchk), 256'(vif.ruser), (USER_W + 7) / 8), "RUSERCHK");
      if (cfg.poison) pnote(bad, odd_bytes(32'(vif.rpoisonchk), 256'(vif.rpoison), (DATA_W + 511) / 512), "RPOISONCHK");
      if (cfg.trace_signals) pnote(bad, odd({vif.rtracechk, vif.rtrace}), "RTRACECHK");
      if (cfg.loop_r_width != 0) pnote(bad, odd({vif.rloopchk, vif.rloop}), "RLOOPCHK");
      if (bad != "") axi5_error({"R check signal(s) wrong (A16.2.3): ", bad});
    end
  endfunction

  function void complete_write_burst(int unsigned beats);
    aw_state_t aw;
    if (aw_q.size() != 0) begin
      aw = aw_q.pop_front();
      if (aw.beats != beats) begin
        checker_error($sformatf("W burst length mismatch for AWID=0x%0h expected=%0d observed=%0d",
                               aw.id, aw.beats, beats));
      end
      wr_done[aw.id].push_back(1);
    end else begin
      early_w_bursts.push_back(beats);
    end
  endfunction

  function void accept_aw();
    aw_state_t aw;
    wr_state_t ws;
    axi5_atomic_kind_e k;
    string why;
    aw.id = vif.awid;
    aw.beats = int'(vif.awlen) + 1;
    aw_hs++;
    check_sidebands(1'b1);
    // AXI5 request rules.
    k = axi5_atop_kind(vif.awatop);
    if ((vif.awatop != '0) && !cfg.atomic_transactions)
      axi5_error($sformatf("AWATOP=0x%02h on a link without Atomic_Transactions", vif.awatop));
    why = axi5_atomic_shape_error(vif.awatop, longint'(vif.awaddr), int'(vif.awlen), int'(vif.awsize),
                                  vif.awburst, vif.awlock, STRB_W);
    if (why != "") axi5_error({"atomic request: ", why});
    if (atomic_open(aw.id, 1'b0))
      axi5_error($sformatf("write with AWID=0x%0h while an atomic with that ID is outstanding (A6.4.4)", aw.id));
    else if ((k == AXI5_ATOMIC_STORE) && (n_open(aw.id, 1'b1) != 0))
      axi5_error($sformatf("AtomicStore with AWID=0x%0h while a write with that ID is outstanding (A6.4.4)", aw.id));
    else if ((k inside {AXI5_ATOMIC_LOAD, AXI5_ATOMIC_SWAP, AXI5_ATOMIC_COMPARE}) &&
             ((n_open(aw.id, 1'b1) != 0) || (n_open(aw.id, 1'b0) != 0)))
      axi5_error($sformatf("%s with AWID=0x%0h while a transaction with that ID is outstanding (A6.4.4)",
                           axi5_atop_name(vif.awatop), aw.id));
    if (vif.awidunq && !cfg.unique_id_support)
      axi5_error("AWIDUNQ asserted on a link without Unique_ID_Support");
    else if (vif.awidunq && (n_open(aw.id, 1'b1) != 0))
      axi5_error($sformatf("AWIDUNQ with AWID=0x%0h while a write with that ID is outstanding (A5.2)", aw.id));
    else if (unq_open(aw.id, 1'b1))
      axi5_error($sformatf("write reuses AWID=0x%0h of an outstanding AWIDUNQ write (A5.2)", aw.id));
    begin
      axi5_req_ext_t e;
      e = axi5_req_ext_t'(vif.aw_ext);
      check_ext(e, vif.awprot, "AW");
      if (mmuv_mix(aw.id, 1'b1, e.mmuvalid))
        axi5_error($sformatf("AWMMUVALID=%0d with AWID=0x%0h while a write with the other value is outstanding (A13.7)", e.mmuvalid, aw.id));
      ws.pri  = cfg.req_pri(e);
      ws.mmuv = e.mmuvalid;
    end
    ws.atop  = vif.awatop;
    ws.idunq = vif.awidunq;
    ws.trace = vif.awtrace;
    ws.loop  = vif.awloop;
    wr_open[aw.id].push_back(ws);
    if (axi5_atop_has_rdata(vif.awatop)) begin
      rd_state_t rd;
      rd.beats_left  = axi5_atomic_r_beats(vif.awatop, int'(vif.awlen));
      rd.from_atomic = 1'b1;
      rd.idunq = vif.awidunq;
      rd.trace = vif.awtrace;
      rd.loop  = vif.awloop;
      rd.pri   = ws.pri;
      rd.mmuv  = ws.mmuv;
      rd.tf    = -1;
      rd_q[aw.id].push_back(rd);
    end
    // W is an independent channel.  If a complete W burst arrived before AW,
    // associate it now; otherwise retain the address in AXI AW order.
    if ((early_w_bursts.size() != 0) && !w_active && (aw_q.size() == 0)) begin
      if (early_w_bursts.pop_front() != aw.beats) begin
        checker_error($sformatf("Early W burst length mismatch for AWID=0x%0h", aw.id));
      end
      wr_done[aw.id].push_back(1);
    end else begin
      aw_q.push_back(aw);
    end
  endfunction

  function void accept_w();
    w_hs++;
    if (cfg.data_check && (vif.wdatachk !== parity_of(vif.wdata)))
      axi5_error($sformatf("WDATACHK=0x%0h is not the odd parity of WDATA (expected 0x%0h, A16.2)",
                           vif.wdatachk, parity_of(vif.wdata)));
    if (!w_active) begin
      w_active = 1'b1;
      w_beats = 0;
    end
    w_beats++;
    if (vif.wlast) begin
      complete_write_burst(w_beats);
      w_active = 1'b0;
      w_beats = 0;
    end
  endfunction

  function void accept_b();
    b_hs++;
    if (!wr_done.exists(vif.bid) || (wr_done[vif.bid].size() == 0)) begin
      checker_error($sformatf("B handshake has no completed write for BID=0x%0h", vif.bid));
    end else begin
      void'(wr_done[vif.bid].pop_front());
    end
    if (wr_open.exists(vif.bid) && (wr_open[vif.bid].size() != 0)) begin
      wr_state_t ws;
      ws = wr_open[vif.bid].pop_front();
      if (cfg.unique_id_support && (vif.bidunq !== ws.idunq))
        axi5_error($sformatf("BIDUNQ=%0d for a write sent with AWIDUNQ=%0d, BID=0x%0h (A5.2)", vif.bidunq, ws.idunq, vif.bid));
      if ((cfg.loop_w_width != 0) && ((vif.bloop & cfg.loop_w_mask()) !== (ws.loop & cfg.loop_w_mask())))
        axi5_error($sformatf("BLOOP=0x%0h, AWLOOP was 0x%0h, BID=0x%0h (A12.4)", vif.bloop, ws.loop, vif.bid));
      if (cfg.trace_signals && (vif.btrace !== ws.trace))
        trace_mismatch($sformatf("BTRACE=%0d for a write sent with AWTRACE=%0d (A12.3 recommends an echo)", vif.btrace, ws.trace));
      check_resp(axi5_resp_e'(vif.bresp), ws.pri, "B", vif.bid);
    end
    if (!cfg.busy_support && (vif.bbusy != '0))
      axi5_error($sformatf("BBUSY=%0d on a link without Busy_Support (A3.3.3)", vif.bbusy));
  endfunction

  function void accept_ar();
    rd_state_t rd;
    if (atomic_open(vif.arid, 1'b1))
      axi5_error($sformatf("read with ARID=0x%0h while an atomic with read data and that ID is outstanding (A6.4.4)", vif.arid));
    if (vif.aridunq && !cfg.unique_id_support)
      axi5_error("ARIDUNQ asserted on a link without Unique_ID_Support");
    else if (vif.aridunq && (n_open(vif.arid, 1'b0) != 0))
      axi5_error($sformatf("ARIDUNQ with ARID=0x%0h while a read with that ID is outstanding (A5.2)", vif.arid));
    else if (unq_open(vif.arid, 1'b0))
      axi5_error($sformatf("read reuses ARID=0x%0h of an outstanding ARIDUNQ read (A5.2)", vif.arid));
    begin
      axi5_req_ext_t e;
      e = axi5_req_ext_t'(vif.ar_ext);
      check_ext(e, vif.arprot, "AR");
      if (mmuv_mix(vif.arid, 1'b0, e.mmuvalid))
        axi5_error($sformatf("ARMMUVALID=%0d with ARID=0x%0h while a read with the other value is outstanding (A13.7)", e.mmuvalid, vif.arid));
      rd.pri  = cfg.req_pri(e);
      rd.mmuv = e.mmuvalid;
    end
    rd.tf = -1;
    rd.beats_left = int'(vif.arlen) + 1;
    rd.from_atomic = 1'b0;
    rd.idunq = vif.aridunq;
    rd.trace = vif.artrace;
    rd.loop  = vif.arloop;
    rd_q[vif.arid].push_back(rd);
    ar_hs++;
    check_sidebands(1'b0);
  endfunction

  function void accept_r();
    rd_state_t rd;
    r_hs++;
    if (!rd_q.exists(vif.rid) || (rd_q[vif.rid].size() == 0)) begin
      checker_error($sformatf("R handshake has no outstanding read for RID=0x%0h", vif.rid));
      return;
    end
    rd = rd_q[vif.rid][0];
    if (cfg.data_check && (vif.rdatachk !== parity_of(vif.rdata)))
      axi5_error($sformatf("RDATACHK=0x%0h is not the odd parity of RDATA (expected 0x%0h, A16.2)",
                           vif.rdatachk, parity_of(vif.rdata)));
    if (cfg.unique_id_support && (vif.ridunq !== rd.idunq))
      axi5_error($sformatf("RIDUNQ=%0d for a %s sent with %0d, RID=0x%0h (A5.2)", vif.ridunq,
                           rd.from_atomic ? "atomic" : "read", rd.idunq, vif.rid));
    begin
      logic [7:0] m;
      m = rd.from_atomic ? (cfg.loop_w_mask() & cfg.loop_r_mask()) : cfg.loop_r_mask();
      if ((m != 0) && ((vif.rloop & m) !== (rd.loop & m)))
        axi5_error($sformatf("RLOOP=0x%0h, the request's loop value was 0x%0h, RID=0x%0h (A12.4)", vif.rloop, rd.loop, vif.rid));
    end
    if (cfg.trace_signals && (vif.rtrace !== rd.trace))
      trace_mismatch($sformatf("RTRACE=%0d for a request sent with trace=%0d (A12.3 recommends an echo)", vif.rtrace, rd.trace));
    check_resp(axi5_resp_e'(vif.rresp), rd.pri, "R", vif.rid);
    if ((rd.tf >= 0) && ((rd.tf == 1) != (vif.rresp == AXI5_RESP_TRANSFAULT)))
      axi5_error($sformatf("TRANSFAULT on some R beats of RID=0x%0h but not all (A13.6.4)", vif.rid));
    if (rd.tf < 0) rd.tf = (vif.rresp == AXI5_RESP_TRANSFAULT) ? 1 : 0;
    if (!cfg.busy_support && (vif.rbusy != '0))
      axi5_error($sformatf("RBUSY=%0d on a link without Busy_Support (A3.3.3)", vif.rbusy));
    if (rd.beats_left == 0) begin
      checker_error($sformatf("R beat overflow for RID=0x%0h", vif.rid));
    end else begin
      if (vif.rlast && (rd.beats_left != 1)) begin
        checker_error($sformatf("RLAST asserted early for RID=0x%0h beats_left=%0d", vif.rid, rd.beats_left));
      end
      if (!vif.rlast && (rd.beats_left == 1)) begin
        checker_error($sformatf("RLAST missing on final beat for RID=0x%0h", vif.rid));
      end
      rd.beats_left--;
      if (rd.beats_left == 0) begin
        void'(rd_q[vif.rid].pop_front());
      end else begin
        rd_q[vif.rid][0] = rd;
      end
    end
  endfunction

  task run_phase(uvm_phase phase);
    forever begin
      @(posedge vif.aclk);
      if (vif.areset_n !== 1'b1) begin
        clear_state();
        continue;
      end
      // Responses first, so a request in the same cycle as the response that
      // retires its ID is not counted as overlapping it.  W before AW keeps
      // the early-W association below working.
      if (cfg.parity_all) check_parity_all();
      if (vif.wvalid  && vif.wready)  accept_w();
      if (vif.bvalid  && vif.bready)  accept_b();
      if (vif.rvalid  && vif.rready)  accept_r();
      if (vif.awvalid && vif.awready) accept_aw();
      if (vif.arvalid && vif.arready) accept_ar();
      if (!cfg.qos_accept && ((vif.vawqosaccept != '0) || (vif.varqosaccept != '0)) && !qos_acc_reported) begin
        qos_acc_reported = 1'b1;   // a level, not an event: report it once
        axi5_error($sformatf("VAWQOSACCEPT=%0d VARQOSACCEPT=%0d on a link without QoS_Accept (A4.8.2)",
                             vif.vawqosaccept, vif.varqosaccept));
      end
    end
  endtask

  function void report_phase(uvm_phase phase);
    `uvm_info(RID, $sformatf("Channel checker summary: AW=%0d W=%0d B=%0d AR=%0d R=%0d errors=%0d sideband_errors=%0d axi5_errors=%0d axi5_warnings=%0d",
                             aw_hs, w_hs, b_hs, ar_hs, r_hs, checker_errors, sideband_errors, axi5_errors, axi5_warnings), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI5_PROTOCOL_CHECKER_SVH
