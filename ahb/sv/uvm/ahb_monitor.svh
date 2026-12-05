//------------------------------------------------------------------------------
// AHB Monitor (pipeline reconstruction + optional coverage)
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_MONITOR_SVH
`define KVIPS_AHB_MONITOR_SVH

class ahb_monitor #(
  int ADDR_W  = 32,
  int DATA_W  = 32,
  int HRESP_W = 2,
  bit HAS_HMASTLOCK = 1'b0
) extends uvm_component;

  localparam string RID = "AHB_MON";

`ifdef VERILATOR
  ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK) cfg;
  virtual ahb_if #(
    .ADDR_W(ADDR_W),
    .DATA_W(DATA_W),
    .HAS_HMASTLOCK(HAS_HMASTLOCK),
    .HRESP_W(HRESP_W)
  ) vif;
`else
  typedef virtual ahb_if #(
    .ADDR_W(ADDR_W),
    .DATA_W(DATA_W),
    .HAS_HMASTLOCK(HAS_HMASTLOCK),
    .HRESP_W(HRESP_W)
  ) ahb_vif_t;
  ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK) cfg;
  ahb_vif_t                           vif;
`endif

  uvm_analysis_port #(ahb_item#(ADDR_W, DATA_W, HRESP_W)) ap;

`ifdef VERILATOR
`define AHB_MON_CB  vif
`define AHB_MON_EVT posedge vif.HCLK
`else
`define AHB_MON_CB  vif.cb_mon
`define AHB_MON_EVT vif.cb_mon
`endif

  typedef struct packed {
    bit                valid;
    bit                write;
    logic [ADDR_W-1:0] addr;
    ahb_size_e         size;
    ahb_burst_e        burst;
    logic [3:0]        prot;
    bit                nonsec;
    bit                lock;
    logic [3:0]        master_id;
    bit                seq;   // HTRANS = SEQ (otherwise NONSEQ)
  } ctrl_t;

  ctrl_t ctrl_data;

  int unsigned stall_cnt;

  // Portable coverage (every simulator, Verilator included).
  kvips_cov_pkg::kvips_cov_model kcov;
  localparam int MAX_SIZE = (DATA_W >= 1024) ? 7 : $clog2(DATA_W / 8);

  // Functional coverage:
  // - Single covergroup to avoid VCS limitations around creating embedded
  //   covergroups outside the class constructor.
  // - Config-driven ignore_bins prevent "disabled feature" bins from dragging
  //   down coverage for a given run.
`ifndef VERILATOR
  covergroup cg with function sample(
    bit          write,
    ahb_size_e   size,
    ahb_burst_e  burst,
    int unsigned stall_cycles,
    ahb_resp_e   resp
  );
    option.per_instance = 1;

    cp_rw: coverpoint write;

    cp_size: coverpoint size {
      bins b8   = {AHB_SIZE_8};
      bins b16  = {AHB_SIZE_16};
      bins b32  = {AHB_SIZE_32};
      bins b64  = {AHB_SIZE_64};
    }

    cp_burst: coverpoint burst {
      bins single = {AHB_BURST_SINGLE};
      bins incr   = {AHB_BURST_INCR};
      bins incr4  = {AHB_BURST_INCR4};
      bins incr8  = {AHB_BURST_INCR8};
      bins incr16 = {AHB_BURST_INCR16};
      bins wrap4  = {AHB_BURST_WRAP4};
      bins wrap8  = {AHB_BURST_WRAP8};
      bins wrap16 = {AHB_BURST_WRAP16};
    }

    cp_stall: coverpoint stall_cycles {
      bins s0  = {0};
      bins s1  = {1};
      bins s2  = {[2:3]};
      bins s4  = {[4:7]};
      bins s8  = {[8:$]};
    }

    cp_resp: coverpoint resp {
      bins okay = {AHB_RESP_OKAY};
      bins err  = {AHB_RESP_ERROR};
      // RETRY/SPLIT are AHB Full responses. We don't treat them as a required
      // closure target in the NIC TB integration (and many environments never
      // generate them), so keep the bins defined but don't cross them.
    }

    cr_rw_size: cross cp_rw, cp_size;
    cr_burst_stall: cross cp_burst, cp_stall;
  endgroup
`endif

  typedef ahb_monitor#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK) this_t;
  typedef ahb_monitor_cb#(ADDR_W, DATA_W, HRESP_W) cb_t;

  `uvm_component_param_utils(ahb_monitor#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))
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
    if (!uvm_config_db#(ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    kcov = kvips_cov_pkg::kvips_cov_model::type_id::create({get_parent().get_name(), "_ahb_cov"});
    kcov.configure();
    build_kcov();
  endfunction

  function string size_bin(int unsigned sz);
    return $sformatf("%0db", 8 << sz);
  endfunction

  function void build_kcov();
    string dirs[$];
    string sizes[$];
    dirs = '{"read", "write"};
    for (int i = 0; i <= MAX_SIZE; i++) sizes.push_back(size_bin(i));
    kcov.add_bins("dir", dirs);
    kcov.add_bins("hsize", sizes);
    kcov.add_bins("hburst", '{"single", "incr", "wrap4", "incr4", "wrap8", "incr8", "wrap16", "incr16"});
    kcov.add_bins("htrans", '{"nonseq", "seq"});
    kcov.add_bins("stall", '{"0", "1", "2_3", "4_7", "8_plus"});
    kcov.add_bins("resp", '{"okay", "error"});
    kcov.add_cross("dir_x_size", dirs, sizes);
    kcov.add_cross("dir_x_resp", dirs, '{"okay", "error"});
    kcov.add_bins("pipelined", '{"yes"});
    kcov.add_cp("reset_in_flight", 0);
    kcov.add_bins("reset_in_flight", '{"yes"});
  endfunction

  function string burst_bin(ahb_burst_e b);
    case (b)
      AHB_BURST_SINGLE: return "single";
      AHB_BURST_INCR:   return "incr";
      AHB_BURST_WRAP4:  return "wrap4";
      AHB_BURST_INCR4:  return "incr4";
      AHB_BURST_WRAP8:  return "wrap8";
      AHB_BURST_INCR8:  return "incr8";
      AHB_BURST_WRAP16: return "wrap16";
      default:          return "incr16";
    endcase
  endfunction

  function void sample_kcov(ctrl_t c, int unsigned stalls, logic [HRESP_W-1:0] resp, bit pipelined);
    string d;
    string r;
    d = c.write ? "write" : "read";
    r = (resp == '0) ? "okay" : "error";
    kcov.hit("dir", d);
    kcov.hit("hsize", size_bin(int'(c.size)));
    kcov.hit("hburst", burst_bin(c.burst));
    kcov.hit("htrans", c.seq ? "seq" : "nonseq");
    kcov.hit("stall", kvips_cov_pkg::kvips_cov_wait_bin(stalls));
    kcov.hit("resp", r);
    kcov.hit_cross("dir_x_size", d, size_bin(int'(c.size)));
    kcov.hit_cross("dir_x_resp", d, r);
    if (pipelined) kcov.hit("pipelined", "yes");
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if ((cfg != null) && cfg.monitor_enable && cfg.coverage_enable) kcov.report_check(RID);
  endfunction

  function ctrl_t sample_ctrl();
    ctrl_t c;
    c.valid = (`AHB_MON_CB.HSEL && `AHB_MON_CB.HTRANS[1] && `AHB_MON_CB.HREADY);
    c.write = `AHB_MON_CB.HWRITE;
    c.addr  = `AHB_MON_CB.HADDR;
    c.size  = ahb_size_e'(`AHB_MON_CB.HSIZE);
    c.burst = ahb_burst_e'(`AHB_MON_CB.HBURST);
    c.prot  = `AHB_MON_CB.HPROT;
    c.nonsec = `AHB_MON_CB.HNONSEC;
    c.lock  = `AHB_MON_CB.HMASTLOCK;
    c.master_id = `AHB_MON_CB.HMASTER;
    c.seq   = (`AHB_MON_CB.HTRANS == 2'b11);
    return c;
  endfunction

  function automatic ctrl_t clear_ctrl();
    ctrl_t c;
    c.valid = 1'b0;
    c.write = 1'b0;
    c.addr  = '0;
    c.size  = AHB_SIZE_8;
    c.burst = AHB_BURST_SINGLE;
    c.prot  = '0;
    c.nonsec = 1'b0;
    c.lock  = 1'b0;
    c.master_id = '0;
    c.seq   = 1'b0;
    return c;
  endfunction

  task run_phase(uvm_phase phase);
    bit accepted_now;
    super.run_phase(phase);

    if (!uvm_config_db#(ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif

    if (!cfg.monitor_enable) begin
      // Keep component alive but inactive (avoids fork/join ordering surprises
      // in environments that expect the monitor to exist).
      forever @(`AHB_MON_EVT);
    end

    ctrl_data = clear_ctrl();
    stall_cnt = 0;

    @(posedge vif.HCLK);
    while (!vif.HRESETn) begin
      @(posedge vif.HCLK);
      ctrl_data = clear_ctrl();
      stall_cnt = 0;
    end

    // Every value is the one sampled at the rising edge.  An address phase
    // is accepted at an edge with HREADY high; its data phase completes at
    // the next edge with HREADY high, where HRESP, HRDATA and HWDATA belong
    // to it.
    forever begin
      @(`AHB_MON_EVT);

      if (!vif.HRESETn) begin
        if (cfg.coverage_enable && ctrl_data.valid) kcov.hit("reset_in_flight", "yes");
        ctrl_data = clear_ctrl();
        stall_cnt = 0;
        continue;
      end

      if (`AHB_MON_CB.HREADY !== 1'b1) begin
        if (ctrl_data.valid) stall_cnt++;
        continue;
      end

      accepted_now = (`AHB_MON_CB.HSEL === 1'b1) && (`AHB_MON_CB.HTRANS[1] === 1'b1);

      if (ctrl_data.valid) begin
        ahb_item#(ADDR_W, DATA_W, HRESP_W) t;
        t = ahb_item#(ADDR_W, DATA_W, HRESP_W)::type_id::create("t");
        t.write = ctrl_data.write;
        t.addr  = ctrl_data.addr;
        t.size  = ctrl_data.size;
        t.burst = ctrl_data.burst;
        t.prot  = ctrl_data.prot;
        t.nonsec = ctrl_data.nonsec;
        t.lock  = ctrl_data.lock;
        t.master_id = ctrl_data.master_id;
        t.len   = 1;
        t.post_randomize();
        t.wait_cycles[0] = stall_cnt;
        t.resp[0]        = `AHB_MON_CB.HRESP;
        if (ctrl_data.write) t.wdata[0] = `AHB_MON_CB.HWDATA;
        else                 t.rdata[0] = `AHB_MON_CB.HRDATA;
        `uvm_do_callbacks(this_t, cb_t, observed(this, t))
        ap.write(t);

        if (cfg.coverage_enable) begin
          // Pipelined: the next address phase is accepted as this one completes.
          sample_kcov(ctrl_data, stall_cnt, `AHB_MON_CB.HRESP, accepted_now);
`ifndef VERILATOR
          cg.sample(ctrl_data.write, ctrl_data.size, ctrl_data.burst, stall_cnt, ahb_resp_e'(`AHB_MON_CB.HRESP));
`endif
        end
        if (cfg.trace_enable) begin
          `uvm_info(RID, t.convert2string(), UVM_MEDIUM)
        end
      end

      stall_cnt = 0;
      ctrl_data = sample_ctrl();
    end
  endtask

endclass

`undef AHB_MON_CB
`undef AHB_MON_EVT

`endif // KVIPS_AHB_MONITOR_SVH
