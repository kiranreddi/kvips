//------------------------------------------------------------------------------
// AXI4-Lite monitor
//------------------------------------------------------------------------------
// Rebuilds transactions from the five channels.  Writes complete on the B
// handshake (pairing the oldest accepted AW with the oldest accepted W), reads
// on the R handshake.  Protocol rules are checked by the interface SVA
// (axi4_lite_if_sva.svh); the monitor reports, counts and covers.
//
// Coverage: kvips_cov_model on every simulator (enable with
// cfg.coverage_enable or +KVIPS_COV=1), plus a native covergroup on
// simulators that collect covergroups.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_MONITOR_SVH
`define KVIPS_AXI4_LITE_MONITOR_SVH

class axi4_lite_monitor #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_component;

  localparam int    STRB_W = DATA_W / 8;
  localparam string RID    = "AXI4L_MON";

  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  typedef virtual axi4_lite_if #(ADDR_W, DATA_W) vif_t;

  axi4_lite_cfg#(ADDR_W, DATA_W) cfg;
  vif_t vif;

  uvm_analysis_port #(item_t) ap;

  kvips_cov_pkg::kvips_cov_model cov;

  typedef struct {
    logic [ADDR_W-1:0] addr;
    logic [2:0]        prot;
    longint unsigned   cyc;
    int unsigned       wait_c;
    int unsigned       outs;
  } a_beat_t;
  typedef struct {
    logic [DATA_W-1:0] data;
    logic [STRB_W-1:0] strb;
    longint unsigned   cyc;
    int unsigned       wait_c;
  } w_beat_t;

  a_beat_t aw_q[$];
  w_beat_t w_q[$];
  a_beat_t ar_q[$];

  longint unsigned cyc;
  int unsigned aw_stall, w_stall, ar_stall, b_stall, r_stall;
  longint unsigned last_aw_hs, last_w_hs, last_ar_hs;
  int unsigned wr_open, rd_open;

  longint unsigned n_wr, n_rd, n_err, n_resets, n_orphan;

`ifndef VERILATOR
  covergroup cg with function sample(bit is_wr, logic [1:0] resp, int unsigned strb_pop,
                                     logic [2:0] prot, int skew);
    option.per_instance = 1;
    cp_dir:  coverpoint is_wr;
    cp_resp: coverpoint resp { bins okay = {0}; bins slverr = {2}; bins decerr = {3};
                               illegal_bins exokay = {1}; }
    cp_strb: coverpoint strb_pop iff (is_wr) { bins none = {0}; bins single = {1};
                                               bins partial = {[2:STRB_W-1]}; bins full = {STRB_W}; }
    cp_prot: coverpoint prot;
    cp_order: coverpoint skew iff (is_wr) { bins aw_first = {[1:$]}; bins same = {0};
                                            bins w_first = {[$:-1]}; }
    cx_dir_resp: cross cp_dir, cp_resp;
  endgroup
`endif

  `uvm_component_param_utils(axi4_lite_monitor#(ADDR_W, DATA_W))
  typedef axi4_lite_monitor#(ADDR_W, DATA_W) this_t;
  typedef axi4_lite_monitor_cb#(ADDR_W, DATA_W) cb_t;
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
    ap = new("ap", this);
`ifndef VERILATOR
    cg = new();
`endif
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_lite_cfg#(ADDR_W, DATA_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    vif = cfg.vif;
    cfg.apply_plusargs();
    cov = kvips_cov_pkg::kvips_cov_model::type_id::create({get_parent().get_name(), "_axi4l_cov"});
    cov.configure();
    build_cov();
  endfunction

  function void build_cov();
    string waits[$];
    string resps[$];
    string dirs[$];
    waits = '{"0", "1", "2_3", "4_7", "8_plus"};
    resps = '{"okay", "slverr", "decerr"};
    dirs  = '{"wr", "rd"};
    cov.add_bins("dir", dirs);
    cov.add_bins("wr_resp", resps);
    cov.add_bins("rd_resp", resps);
    cov.add_cross("dir_x_resp", dirs, resps);
    cov.add_bins("wstrb", '{"none", "single", "partial", "full"});
    for (int i = 0; i < STRB_W; i++) cov.add_bin("wstrb_lane", $sformatf("lane%0d", i));
    cov.add_range("awprot", 8);
    cov.add_range("arprot", 8);
    cov.add_bins("aw_w_order", '{"aw_first", "same_cycle", "w_first"});
    cov.add_bins("aw_ready_wait", waits);
    cov.add_bins("w_ready_wait", waits);
    cov.add_bins("ar_ready_wait", waits);
    cov.add_bins("b_ready_wait", waits);
    cov.add_bins("r_ready_wait", waits);
    cov.add_bins("wr_outstanding", '{"0", "1", "2_3", "4_plus"});
    cov.add_bins("rd_outstanding", '{"0", "1", "2_3", "4_plus"});
    cov.add_bins("back_to_back", '{"aw", "w", "ar"});
    cov.add_bins("byte_offset", '{"aligned"});
    // Informational: reset with traffic in flight.
    cov.add_cp("reset_in_flight", 0);
    cov.add_bins("reset_in_flight", '{"yes"});
  endfunction

  function string outs_bin(int unsigned n);
    if (n == 0) return "0";
    if (n == 1) return "1";
    if (n <= 3) return "2_3";
    return "4_plus";
  endfunction

  function bit in_reset();
    return (vif.areset_n !== 1'b1);
  endfunction

  task run_phase(uvm_phase phase);
    if (!cfg.monitor_enable) return;
    forever begin
      @(posedge vif.aclk);
      cyc++;
      if (in_reset()) begin
        if ((aw_q.size() + w_q.size() + ar_q.size() + wr_open + rd_open) != 0) begin
          if (cfg.coverage_enable) cov.hit("reset_in_flight", "yes");
          n_resets++;
        end
        aw_q.delete();
        w_q.delete();
        ar_q.delete();
        wr_open = 0;
        rd_open = 0;
        aw_stall = 0; w_stall = 0; ar_stall = 0; b_stall = 0; r_stall = 0;
        continue;
      end
      sample_cycle();
    end
  endtask

  function void sample_cycle();
    // Request channels.
    if (vif.awvalid === 1'b1) begin
      if (vif.awready === 1'b1) begin
        a_beat_t a;
        a.addr = vif.awaddr; a.prot = vif.awprot; a.cyc = cyc; a.wait_c = aw_stall; a.outs = wr_open;
        aw_q.push_back(a);
        wr_open++;
        if (cfg.coverage_enable && (last_aw_hs + 1 == cyc)) cov.hit("back_to_back", "aw");
        last_aw_hs = cyc;
        aw_stall = 0;
      end else aw_stall++;
    end
    if (vif.wvalid === 1'b1) begin
      if (vif.wready === 1'b1) begin
        w_beat_t w;
        w.data = vif.wdata; w.strb = vif.wstrb; w.cyc = cyc; w.wait_c = w_stall;
        w_q.push_back(w);
        if (cfg.coverage_enable && (last_w_hs + 1 == cyc)) cov.hit("back_to_back", "w");
        last_w_hs = cyc;
        w_stall = 0;
      end else w_stall++;
    end
    if (vif.arvalid === 1'b1) begin
      if (vif.arready === 1'b1) begin
        a_beat_t a;
        a.addr = vif.araddr; a.prot = vif.arprot; a.cyc = cyc; a.wait_c = ar_stall; a.outs = rd_open;
        ar_q.push_back(a);
        rd_open++;
        if (cfg.coverage_enable && (last_ar_hs + 1 == cyc)) cov.hit("back_to_back", "ar");
        last_ar_hs = cyc;
        ar_stall = 0;
      end else ar_stall++;
    end

    // Responses.
    if (vif.bvalid === 1'b1) begin
      if (vif.bready === 1'b1) begin
        write_done(axi4_lite_resp_e'(vif.bresp), b_stall);
        b_stall = 0;
      end else b_stall++;
    end
    if (vif.rvalid === 1'b1) begin
      if (vif.rready === 1'b1) begin
        read_done(vif.rdata, axi4_lite_resp_e'(vif.rresp), r_stall);
        r_stall = 0;
      end else r_stall++;
    end
  endfunction

  function void write_done(axi4_lite_resp_e resp, int unsigned stall);
    item_t tr;
    a_beat_t a;
    w_beat_t w;
    if ((aw_q.size() == 0) || (w_q.size() == 0)) begin
      // Only possible on a protocol violation, which the SVA reports.
      n_orphan++;
      `uvm_info(RID, "B handshake with no complete write: ignored", UVM_LOW)
      return;
    end
    a = aw_q.pop_front();
    w = w_q.pop_front();
    if (wr_open > 0) wr_open--;
    tr = item_t::type_id::create("axi4l_mon_wr");
    tr.write = 1'b1;
    tr.addr = a.addr;
    tr.prot = a.prot;
    tr.wdata = w.data;
    tr.strb = w.strb;
    tr.resp = resp;
    tr.aw_wait = a.wait_c;
    tr.w_wait = w.wait_c;
    tr.resp_wait = stall;
    tr.aw_w_skew = int'(w.cyc) - int'(a.cyc);
    tr.outstanding = a.outs;
    tr.end_t = $time;
    publish(tr);
  endfunction

  function void read_done(logic [DATA_W-1:0] data, axi4_lite_resp_e resp, int unsigned stall);
    item_t tr;
    a_beat_t a;
    if (ar_q.size() == 0) begin
      n_orphan++;
      `uvm_info(RID, "R handshake with no accepted read: ignored", UVM_LOW)
      return;
    end
    a = ar_q.pop_front();
    if (rd_open > 0) rd_open--;
    tr = item_t::type_id::create("axi4l_mon_rd");
    tr.write = 1'b0;
    tr.addr = a.addr;
    tr.prot = a.prot;
    tr.rdata = data;
    tr.resp = resp;
    tr.ar_wait = a.wait_c;
    tr.resp_wait = stall;
    tr.outstanding = a.outs;
    tr.end_t = $time;
    publish(tr);
  endfunction

  function string resp_bin(axi4_lite_resp_e r);
    case (r)
      AXI4L_RESP_OKAY:   return "okay";
      AXI4L_RESP_SLVERR: return "slverr";
      AXI4L_RESP_DECERR: return "decerr";
      default:           return "exokay";
    endcase
  endfunction

  function void publish(item_t tr);
    if (tr.write) n_wr++; else n_rd++;
    if (tr.resp != AXI4L_RESP_OKAY) n_err++;
    if (cfg.coverage_enable) sample_cov(tr);
    `uvm_do_callbacks(this_t, cb_t, observed(this, tr))
    if (cfg.trace_enable) `uvm_info(RID, tr.convert2string(), UVM_LOW)
    ap.write(tr);
  endfunction

  function void sample_cov(item_t tr);
    string d;
    d = tr.write ? "wr" : "rd";
    cov.hit("dir", d);
    cov.hit_cross("dir_x_resp", d, resp_bin(tr.resp));
    if (tr.addr % STRB_W == 0) cov.hit("byte_offset", "aligned");
    if (tr.write) begin
      cov.hit("wr_resp", resp_bin(tr.resp));
      cov.hit("wstrb", kvips_cov_pkg::kvips_cov_strb_bin($countones(tr.strb), STRB_W));
      for (int i = 0; i < STRB_W; i++) if (tr.strb[i]) cov.hit("wstrb_lane", $sformatf("lane%0d", i));
      cov.hit("awprot", $sformatf("%0d", tr.prot));
      cov.hit("aw_w_order", (tr.aw_w_skew > 0) ? "aw_first" : ((tr.aw_w_skew == 0) ? "same_cycle" : "w_first"));
      cov.hit("aw_ready_wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.aw_wait));
      cov.hit("w_ready_wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.w_wait));
      cov.hit("b_ready_wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.resp_wait));
      cov.hit("wr_outstanding", outs_bin(tr.outstanding));
    end else begin
      cov.hit("rd_resp", resp_bin(tr.resp));
      cov.hit("arprot", $sformatf("%0d", tr.prot));
      cov.hit("ar_ready_wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.ar_wait));
      cov.hit("r_ready_wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.resp_wait));
      cov.hit("rd_outstanding", outs_bin(tr.outstanding));
    end
`ifndef VERILATOR
    cg.sample(tr.write, tr.resp, $countones(tr.strb), tr.prot, tr.aw_w_skew);
`endif
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if (!cfg.monitor_enable) return;
    `uvm_info(RID, $sformatf("AXI4-Lite summary: wr=%0d rd=%0d err_resp=%0d resets_in_flight=%0d orphan_resp=%0d",
                             n_wr, n_rd, n_err, n_resets, n_orphan), UVM_LOW)
    if (cfg.coverage_enable) cov.report_check(RID);
  endfunction

endclass

`endif // KVIPS_AXI4_LITE_MONITOR_SVH
