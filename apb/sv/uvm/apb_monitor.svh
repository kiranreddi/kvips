//------------------------------------------------------------------------------
// APB Monitor
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_MONITOR_SVH
`define KVIPS_APB_MONITOR_SVH

class apb_monitor #(
  int ADDR_W = 32,
  int DATA_W = 32,
  int NSEL   = 1
) extends uvm_component;

  localparam int STRB_W = (DATA_W/8);
  localparam string RID = "APB_MON";

  typedef apb_item#(ADDR_W, DATA_W) item_t;

  typedef virtual apb_if #(ADDR_W, DATA_W, NSEL) apb_vif_t;
  apb_cfg#(ADDR_W, DATA_W, NSEL) cfg;
  apb_vif_t vif;

  uvm_analysis_port #(item_t) ap;

`ifdef VERILATOR
  `define APB_MON_CB vif
  `define APB_MON_EVT @(posedge vif.PCLK)
`else
  `define APB_MON_CB vif.cb_mon
  `define APB_MON_EVT @(vif.cb_mon)
`endif

  // Summary counters
  longint unsigned sum_wr;
  longint unsigned sum_rd;
  longint unsigned sum_err;

  // Portable coverage (every simulator, Verilator included).
  kvips_cov_pkg::kvips_cov_model kcov;
  bit              have_done;
  bit              idle_since_done; // a cycle with PSEL low since the last completion

  // Wait-state tracking
  bit          in_access;
  int unsigned cur_wait;
  item_t       cur_tr;

  // Functional coverage:
  // - Single covergroup supports both APB3 and APB4.
  // - APB4-only coverpoints are sampled only when is_apb4==1, so APB3 runs
  //   don't drag those bins down to 0%.
`ifndef VERILATOR
  covergroup cov with function sample(
    bit          is_apb4,
    bit          write,
    int unsigned wait_cycles,
    bit          slverr,
    int unsigned strb_pop,
    logic [2:0]  prot
  );
    option.per_instance = 1;

    cp_mode: coverpoint is_apb4 {
      option.weight = 0; // informational only; don't force APB3+APB4 in one instance
      bins apb3 = {0};
      bins apb4 = {1};
    }
    cp_wr:   coverpoint write;
    cp_wait: coverpoint wait_cycles {
      bins w0   = {0};
      bins w1   = {1};
      bins w2_3 = {[2:3]};
      bins w4_7 = {[4:7]};
      bins w8p  = {[8:$]};
    }
    cp_err: coverpoint slverr;

    cp_strb_pop: coverpoint strb_pop iff (is_apb4) {
      bins none   = {0};
      bins single = {1};
      bins some   = {[2:(STRB_W > 1) ? (STRB_W-1) : 1]};
      bins full   = {STRB_W};
    }
    cp_prot: coverpoint prot iff (is_apb4) {
      bins all[] = {[0:7]};
    }

    cx_mode_wr_err: cross cp_mode, cp_wr, cp_err;
  endgroup
`endif

  typedef apb_monitor#(ADDR_W, DATA_W, NSEL) this_t;
  typedef apb_monitor_cb#(ADDR_W, DATA_W) cb_t;

  `uvm_component_param_utils(apb_monitor#(ADDR_W, DATA_W, NSEL))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
    ap = new("ap", this);
`ifndef VERILATOR
    cov = new();
`endif
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(apb_cfg#(ADDR_W, DATA_W, NSEL))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif
    cfg.apply_plusargs();
    kcov = kvips_cov_pkg::kvips_cov_model::type_id::create({get_parent().get_name(), "_apb_cov"});
    kcov.configure();
    build_kcov();

    sum_wr = 0;
    sum_rd = 0;
    sum_err = 0;
    in_access = 0;
    cur_wait = 0;
    cur_tr = null;
  endfunction

  function void build_kcov();
    string dirs[$];
    string resps[$];
    dirs  = '{"read", "write"};
    resps = '{"okay", "slverr"};
    kcov.add_bins("dir", dirs);
    kcov.add_bins("wait", '{"0", "1", "2_3", "4_7", "8_plus"});
    kcov.add_bins("resp", resps);
    kcov.add_cross("dir_x_resp", dirs, resps);
    kcov.add_bins("back_to_back", '{"yes"});
    if (NSEL > 1) for (int i = 0; i < NSEL; i++) kcov.add_bin("psel", $sformatf("sel%0d", i));
    if (cfg.is_apb4()) begin
      kcov.add_bins("pstrb", '{"none", "single", "partial", "full"});
      kcov.add_range("pprot", 8);
    end
    kcov.add_cp("reset_in_flight", 0);
    kcov.add_bins("reset_in_flight", '{"yes"});
  endfunction

  function void sample_kcov(item_t tr, bit b2b, logic [NSEL-1:0] sel);
    string d;
    d = tr.write ? "write" : "read";
    kcov.hit("dir", d);
    kcov.hit("wait", kvips_cov_pkg::kvips_cov_wait_bin(tr.wait_cycles));
    kcov.hit("resp", tr.slverr ? "slverr" : "okay");
    kcov.hit_cross("dir_x_resp", d, tr.slverr ? "slverr" : "okay");
    if (b2b) kcov.hit("back_to_back", "yes");
    if (NSEL > 1) for (int i = 0; i < NSEL; i++) if (sel[i]) kcov.hit("psel", $sformatf("sel%0d", i));
    if (cfg.is_apb4()) begin
      if (tr.write) kcov.hit("pstrb", kvips_cov_pkg::kvips_cov_strb_bin($countones(tr.strb), STRB_W));
      kcov.hit("pprot", $sformatf("%0d", tr.prot));
    end
  endfunction

  function automatic void maybe_record(item_t tr, string label);
`ifdef VERILATOR
    return;
`endif
    if (!cfg.tr_record_enable) return;
    void'(begin_tr(tr, cfg.tr_stream_name, label));
    tr.record();
    end_tr(tr);
  endfunction

  function automatic void get_summary(
    output longint unsigned wr_cnt,
    output longint unsigned rd_cnt,
    output longint unsigned err_cnt
  );
    wr_cnt = sum_wr;
    rd_cnt = sum_rd;
    err_cnt = sum_err;
  endfunction

  task run_phase(uvm_phase phase);
    if (!cfg.monitor_enable) return;
    while (vif.PRESETn !== 1'b1) `APB_MON_EVT;

    forever begin
      `APB_MON_EVT;

      if (vif.PRESETn !== 1'b1) begin
        if (in_access && cfg.coverage_enable) kcov.hit("reset_in_flight", "yes");
        have_done = 0;
        in_access = 0;
        cur_wait = 0;
        cur_tr = null;
        continue;
      end

      if (!(|`APB_MON_CB.PSEL)) idle_since_done = 1;

      // Setup phase seen: allocate a new transaction.
      if ((|`APB_MON_CB.PSEL) && (`APB_MON_CB.PENABLE === 1'b0)) begin
        cur_tr = new("apb_mon_tr");
        cur_tr.addr  = `APB_MON_CB.PADDR;
        cur_tr.write = (`APB_MON_CB.PWRITE === 1'b1);
        cur_tr.wdata = `APB_MON_CB.PWDATA;
        cur_tr.prot  = `APB_MON_CB.PPROT;
        cur_tr.strb  = cfg.is_apb4() ? `APB_MON_CB.PSTRB : '1;
        if (cfg.is_apb5()) begin
          cur_tr.auser = `APB_MON_CB.PAUSER;
          cur_tr.wuser = `APB_MON_CB.PWUSER;
        end
        cur_tr.start_t = $time;
        cur_wait = 0;
        in_access = 1;
      end

      // Access phase: count wait cycles.
      if ((|`APB_MON_CB.PSEL) && (`APB_MON_CB.PENABLE === 1'b1)) begin
        // Defensive: if we missed the setup phase (PSEL && !PENABLE), recover by
        // creating the transaction from the access phase. This makes the monitor
        // robust to DUT protocol bugs and avoids false scoreboard mismatches.
        if (!in_access) begin
          cur_tr = new("apb_mon_tr");
          cur_tr.addr  = `APB_MON_CB.PADDR;
          cur_tr.write = (`APB_MON_CB.PWRITE === 1'b1);
          cur_tr.wdata = `APB_MON_CB.PWDATA;
          cur_tr.prot  = `APB_MON_CB.PPROT;
          cur_tr.strb  = cfg.is_apb4() ? `APB_MON_CB.PSTRB : '1;
          if (cfg.is_apb5()) begin
            cur_tr.auser = `APB_MON_CB.PAUSER;
            cur_tr.wuser = `APB_MON_CB.PWUSER;
          end
          cur_tr.start_t = $time;
          cur_wait = 0;
          in_access = 1;
        end

        if (`APB_MON_CB.PREADY !== 1'b1) begin
          cur_wait++;
        end else begin
          // Completion cycle.
          cur_tr.wait_cycles = cur_wait;
          cur_tr.slverr = (`APB_MON_CB.PSLVERR === 1'b1);
          cur_tr.resp   = cur_tr.slverr ? APB_RESP_ERR : APB_RESP_OK;
          if (!cur_tr.write) cur_tr.rdata = `APB_MON_CB.PRDATA;
          if (cfg.is_apb5()) begin
            cur_tr.buser = `APB_MON_CB.PBUSER;
            if (!cur_tr.write) cur_tr.ruser = `APB_MON_CB.PRUSER;
          end
          cur_tr.end_t = $time;

          if (cur_tr.write) sum_wr++; else sum_rd++;
          if (cur_tr.slverr) sum_err++;

`ifndef VERILATOR
          if (cfg.coverage_enable) begin
            bit is_apb4;
            int unsigned strb_pop;
            is_apb4 = cfg.is_apb4();
            // In APB3 mode, treat PSTRB as implicitly full.
            strb_pop = is_apb4 ? $countones(cur_tr.strb) : STRB_W;
            cov.sample(is_apb4, cur_tr.write, cur_tr.wait_cycles, cur_tr.slverr, strb_pop, cur_tr.prot);
          end
`endif
          // Back to back: PSEL stayed high from the last completion to this
          // one (no IDLE state in between).
          if (cfg.coverage_enable)
            sample_kcov(cur_tr, have_done && !idle_since_done, `APB_MON_CB.PSEL);
          have_done = 1;
          idle_since_done = 0;
          maybe_record(cur_tr, cur_tr.write ? "apb_write" : "apb_read");
          `uvm_do_callbacks(this_t, cb_t, observed(this, cur_tr))
          ap.write(cur_tr);
          if (cfg.trace_enable) `uvm_info(RID, {"MON txn:\n", cur_tr.sprint()}, UVM_LOW)

          in_access = 0;
          cur_wait = 0;
          cur_tr = null;
        end
      end
    end
  endtask

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if (!cfg.monitor_enable) return;
    `uvm_info(RID,
      $sformatf("APB summary: wr=%0d rd=%0d err=%0d", sum_wr, sum_rd, sum_err),
      UVM_LOW)
    if (cfg.coverage_enable) kcov.report_check(RID);
  endfunction

endclass

`undef APB_MON_CB
`undef APB_MON_EVT

`endif // KVIPS_APB_MONITOR_SVH
