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
  } rd_state_t;

  // Write requests by AWID until their B.
  typedef struct {
    logic [5:0]  atop;
    bit          idunq;
    bit          trace;
    logic [7:0]  loop;
  } wr_state_t;
  wr_state_t   wr_open[logic [ID_W-1:0]][$];
  longint unsigned axi5_errors;
  longint unsigned axi5_warnings;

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
    end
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
      if (vif.wvalid  && vif.wready)  accept_w();
      if (vif.bvalid  && vif.bready)  accept_b();
      if (vif.rvalid  && vif.rready)  accept_r();
      if (vif.awvalid && vif.awready) accept_aw();
      if (vif.arvalid && vif.arready) accept_ar();
    end
  endtask

  function void report_phase(uvm_phase phase);
    `uvm_info(RID, $sformatf("Channel checker summary: AW=%0d W=%0d B=%0d AR=%0d R=%0d errors=%0d sideband_errors=%0d axi5_errors=%0d axi5_warnings=%0d",
                             aw_hs, w_hs, b_hs, ar_hs, r_hs, checker_errors, sideband_errors, axi5_errors, axi5_warnings), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI5_PROTOCOL_CHECKER_SVH
