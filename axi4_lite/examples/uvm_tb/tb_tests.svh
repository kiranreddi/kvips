//------------------------------------------------------------------------------
// AXI4-Lite tests (included by tb_pkg)
//------------------------------------------------------------------------------

typedef axi4_lite_cfg#(ADDR_W, DATA_W)            cfg_t;
typedef axi4_lite_agent_cfg#(ADDR_W, DATA_W)      agent_cfg_t;
typedef axi4_lite_env_cfg#(ADDR_W, DATA_W)        env_cfg_t;
typedef axi4_lite_env#(ADDR_W, DATA_W)            env_t;
typedef axi4_lite_scoreboard#(ADDR_W, DATA_W)     sb_t;
typedef axi4_lite_item#(ADDR_W, DATA_W)           item_t;
typedef virtual axi4_lite_if #(ADDR_W, DATA_W)    vif_t;

typedef axi4_lite_base_seq#(ADDR_W, DATA_W)       base_seq_t;
typedef axi4_lite_write_read_seq#(ADDR_W, DATA_W) wr_rd_seq_t;
typedef axi4_lite_random_seq#(ADDR_W, DATA_W)     rand_seq_t;
typedef axi4_lite_strobe_seq#(ADDR_W, DATA_W)     strb_seq_t;
typedef axi4_lite_pipelined_seq#(ADDR_W, DATA_W)  pipe_seq_t;

class axi4l_objtn_catcher extends uvm_report_catcher;
  function new(string name = "axi4l_objtn_catcher");
    super.new(name);
  endfunction
  virtual function action_e catch();
    if (get_id() == "OBJTN_CLEAR") return CAUGHT;
    return THROW;
  endfunction
endclass

// A list of directed reads and writes with expected responses and data,
// built by a test and run as one sequence.
class axi4l_ops_seq extends axi4_lite_base_seq#(ADDR_W, DATA_W);
  typedef struct {
    bit                is_wr;
    logic [ADDR_W-1:0] addr;
    logic [DATA_W-1:0] data;
    logic [STRB_W-1:0] strb;
    axi4_lite_resp_e   resp;
  } op_t;
  op_t ops[$];
  `uvm_object_utils(axi4l_ops_seq)
  function new(string name = "axi4l_ops_seq"); super.new(name); endfunction
  function void w(logic [ADDR_W-1:0] a, logic [DATA_W-1:0] d,
                  axi4_lite_resp_e r = AXI4L_RESP_OKAY, logic [STRB_W-1:0] st = '1);
    op_t o;
    o.is_wr = 1'b1; o.addr = a; o.data = d; o.strb = st; o.resp = r;
    ops.push_back(o);
  endfunction
  function void r(logic [ADDR_W-1:0] a, logic [DATA_W-1:0] d, axi4_lite_resp_e rs = AXI4L_RESP_OKAY);
    op_t o;
    o.is_wr = 1'b0; o.addr = a; o.data = d; o.strb = '1; o.resp = rs;
    ops.push_back(o);
  endfunction
  task body();
    foreach (ops[i]) begin
      if (ops[i].is_wr) check_write(ops[i].addr, ops[i].data, ops[i].strb, ops[i].resp);
      else              check_read(ops[i].addr, ops[i].data, ops[i].resp);
    end
  endtask
endclass

//------------------------------------------------------------------------------
// Base test
//------------------------------------------------------------------------------
class axi4l_base_test extends uvm_test;
  `uvm_component_utils(axi4l_base_test)

  vif_t     vif;
  bit       use_dut;
  env_cfg_t env_cfg;
  env_t     env;
  sb_t      sb;
  cfg_t     m_cfg;
  cfg_t     s_cfg;  // null when use_dut

  // Test end: drain this many idle cycles after the body.
  int unsigned drain_cycles = 20;

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  // Hook for derived tests to tweak cfg after creation.
  virtual function void post_build_cfg();
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
`ifdef VERILATOR
    begin
      axi4l_objtn_catcher c;
      c = new();
      uvm_report_cb::add(null, c);
    end
`endif
`ifdef UVM_NO_DPI
    uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
    uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
    // A hung handshake ends the run instead of stalling the regression.
    uvm_root::get().set_timeout(20ms, 1);
    if (!uvm_config_db#(vif_t)::get(this, "", "vif", vif))
      `uvm_fatal("AXI4L_TB", "Missing vif in config DB (key: vif)")
    void'(uvm_config_db#(bit)::get(this, "", "use_dut", use_dut));

    env_cfg = env_cfg_t::type_id::create("env_cfg");
    begin
      agent_cfg_t a;
      m_cfg = cfg_t::type_id::create("m_cfg");
      m_cfg.vif = vif;
      m_cfg.apply_plusargs();
      a = agent_cfg_t::type_id::create("m_agent_cfg");
      a.set_role_master();
      a.cfg = m_cfg;
      env_cfg.add_agent_cfg(a);
    end
    if (!use_dut) begin
      agent_cfg_t a;
      s_cfg = cfg_t::type_id::create("s_cfg");
      s_cfg.vif = vif;
      s_cfg.apply_plusargs();
      s_cfg.monitor_enable = 1'b0; // the master's monitor sees the same bus
      a = agent_cfg_t::type_id::create("s_agent_cfg");
      a.set_role_slave();
      a.cfg = s_cfg;
      env_cfg.add_agent_cfg(a);
    end

    post_build_cfg();

    uvm_config_db#(env_cfg_t)::set(this, "env", "cfg", env_cfg);
    env = env_t::type_id::create("env", this);
    sb  = sb_t::type_id::create("sb", this);
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    env.ap.connect(sb.analysis_export);
  endfunction

  virtual task body(uvm_phase phase);
  endtask

  task wait_reset_done();
    @(posedge vif.aclk iff vif.areset_n === 1'b1);
    repeat (2) @(posedge vif.aclk);
  endtask

  task run_phase(uvm_phase phase);
    phase.raise_objection(this);
    wait_reset_done();
    body(phase);
    repeat (drain_cycles) @(posedge vif.aclk);
    phase.drop_objection(this);
  endtask

  // The RTL loopback maps 0x000-0x1FF; keep random windows inside it.
  localparam logic [ADDR_W-1:0] DUT_TOP = 'h1FF;

  task run_seq(base_seq_t seq);
    if (use_dut && (seq.addr_hi > DUT_TOP)) seq.addr_hi = DUT_TOP;
    seq.start(env.get_master_sequencer(0));
    if (seq.errors != 0)
      `uvm_error("AXI4L_TB", $sformatf("%s finished with %0d errors", seq.get_name(), seq.errors))
  endtask

  task pulse_reset();
    tb_ctrl::reset_req = 1'b1;
    @(negedge vif.areset_n);
    @(posedge vif.areset_n);
    repeat (2) @(posedge vif.aclk);
  endtask

  // Highest-numbered rule that fired, for the end-of-test check.
  function void check_no_sva_hits();
    foreach (vif.kvips_axi4l_hits[i])
      if (vif.kvips_axi4l_hits[i] != 0)
        `uvm_error("AXI4L_TB", $sformatf("assertion L%0d fired %0d times", i, vif.kvips_axi4l_hits[i]))
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (sb.n_mismatch != 0)
      `uvm_error("AXI4L_TB", $sformatf("%0d scoreboard mismatches", sb.n_mismatch))
  endfunction
endclass

//------------------------------------------------------------------------------
// Directed and random traffic
//------------------------------------------------------------------------------
class axi4l_smoke_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_smoke_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    wr_rd_seq_t s = wr_rd_seq_t::type_id::create("smoke");
    s.n = 16;
    s.addr_hi = 'hFF;
    run_seq(s);
    if (sb.n_checked < 16) `uvm_error("AXI4L_TB", $sformatf("only %0d reads checked", sb.n_checked))
  endtask
endclass

class axi4l_write_read_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_write_read_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    wr_rd_seq_t s = wr_rd_seq_t::type_id::create("wr_rd");
    s.n = 128;
    s.addr_hi = 'h1FF;
    run_seq(s);
  endtask
endclass

class axi4l_strobe_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_strobe_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    strb_seq_t s = strb_seq_t::type_id::create("strobes");
    run_seq(s);
    s = strb_seq_t::type_id::create("strobes_hi");
    s.addr = 'h1FC;
    run_seq(s);
  endtask
endclass

class axi4l_random_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_random_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.aw_w_order = AXI4L_AW_W_RANDOM;
    m_cfg.max_valid_delay = 2;
    m_cfg.resp_ready_pct = 70;
    if (s_cfg != null) begin
      s_cfg.max_ready_delay = 3;
      s_cfg.max_resp_delay = 3;
    end
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("random");
    s.n = 600;
    s.addr_hi = 'h1FF;
    run_seq(s);
    if ((sb.n_wr < 100) || (sb.n_rd < 100))
      `uvm_error("AXI4L_TB", $sformatf("traffic too thin: wr=%0d rd=%0d", sb.n_wr, sb.n_rd))
  endtask
endclass

// One test per AW/W ordering policy.
class axi4l_order_base_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_order_base_test)
  axi4_lite_aw_w_order_e order = AXI4L_AW_W_SIMULTANEOUS;
  int expect_sign = 0; // sign of every observed W-minus-AW skew
  int n_skew_ok;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.aw_w_order = order;
    // A little valid jitter so W_FIRST/AW_FIRST are visible on the bus.
    m_cfg.max_valid_delay = 1;
  endfunction
  virtual task body(uvm_phase phase);
    wr_rd_seq_t s = wr_rd_seq_t::type_id::create("order");
    s.n = 48;
    run_seq(s);
  endtask
endclass

class axi4l_aw_first_test extends axi4l_order_base_test;
  `uvm_component_utils(axi4l_aw_first_test)
  function new(string name, uvm_component parent); super.new(name, parent); order = AXI4L_AW_FIRST; endfunction
endclass

class axi4l_w_first_test extends axi4l_order_base_test;
  `uvm_component_utils(axi4l_w_first_test)
  function new(string name, uvm_component parent); super.new(name, parent); order = AXI4L_W_FIRST; endfunction
endclass

class axi4l_order_random_test extends axi4l_order_base_test;
  `uvm_component_utils(axi4l_order_random_test)
  function new(string name, uvm_component parent); super.new(name, parent); order = AXI4L_AW_W_RANDOM; endfunction
endclass

// Every channel stalls: slow READY on the slave, slow BREADY/RREADY on the
// master, delayed responses.  The SVA hold rules get a workout.
class axi4l_backpressure_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_backpressure_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.resp_ready_pct = 30;
    m_cfg.min_valid_delay = 0;
    m_cfg.max_valid_delay = 3;
    if (s_cfg != null) begin
      s_cfg.min_ready_delay = 1;
      s_cfg.max_ready_delay = 6;
      s_cfg.min_resp_delay = 0;
      s_cfg.max_resp_delay = 5;
    end
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("bp");
    s.n = 300;
    run_seq(s);
  endtask
endclass

// Several writes and reads in flight at once.
class axi4l_pipelined_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_pipelined_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.pipelined = 1'b1;
    m_cfg.put_responses = 1'b1;
    m_cfg.max_outstanding = 4;
    if (s_cfg != null) begin
      s_cfg.max_resp_delay = 4;
      s_cfg.slave_queue_depth = 6;
    end
  endfunction
  virtual task body(uvm_phase phase);
    pipe_seq_t s = pipe_seq_t::type_id::create("pipe");
    s.n = 48;
    run_seq(s);
  endtask
endclass

// The outstanding-limit assertion (L12) is armed at 4 and must stay quiet
// while the master keeps up to 4 of each direction in flight.
class axi4l_max_outstanding_test extends axi4l_pipelined_test;
  `uvm_component_utils(axi4l_max_outstanding_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif.kvips_axi4l_max_outs = 4;
  endfunction
endclass

// Error windows on the KVIPS slave.  Errors must come back to the sequence
// and must not touch memory.
class axi4l_slverr_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_slverr_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    if (s_cfg != null) begin
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_lo = 'h100;
      s_cfg.slverr_hi = 'h10F;
      s_cfg.decerr_enable = 1'b1;
      s_cfg.decerr_lo = 'h8000;
      s_cfg.decerr_hi = 'hFFFF;
    end
  endfunction
  virtual task body(uvm_phase phase);
    axi4l_ops_seq s = axi4l_ops_seq::type_id::create("err");
    if (use_dut) begin
      `uvm_info("AXI4L_TB", "slverr_test needs the KVIPS slave; skipped on the DUT top", UVM_LOW)
      return;
    end
    for (int i = 0; i < 4; i++) begin
      s.w('h100 + i * 4, 32'hDEAD_0000 + i, AXI4L_RESP_SLVERR);
      s.r('h100 + i * 4, '0, AXI4L_RESP_SLVERR);
    end
    s.w('h110, 32'h600D_F00D);
    s.r('h110, 32'h600D_F00D);
    s.w('h8000, 32'h1, AXI4L_RESP_DECERR);
    s.r('hFFFC, '0, AXI4L_RESP_DECERR);
    run_seq(s);
    if (env.get_slave_driver().peek('h100) !== '0)
      `uvm_error("AXI4L_TB", "an error write changed slave memory")
    if (sb.n_err != 10) `uvm_error("AXI4L_TB", $sformatf("expected 10 error responses, saw %0d", sb.n_err))
  endtask
endclass

// Unmapped addresses: DECERR from the RTL loopback, or from the slave's
// DECERR window on the back-to-back top.
class axi4l_decerr_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_decerr_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    if (s_cfg != null) begin
      s_cfg.decerr_enable = 1'b1;
      s_cfg.decerr_lo = 'h1000;
      s_cfg.decerr_hi = 'hFFFF_FFFF;
    end
  endfunction
  virtual task body(uvm_phase phase);
    axi4l_ops_seq s = axi4l_ops_seq::type_id::create("decerr");
    s.w('h1000, 32'h1234_5678, AXI4L_RESP_DECERR);
    s.r('h1000, '0, AXI4L_RESP_DECERR);
    s.w('hFFFF_FFFC, 32'h1, AXI4L_RESP_DECERR);
    s.r('h2000, '0, AXI4L_RESP_DECERR);
    s.w('h10, 32'hABCD_0123);
    s.r('h10, 32'hABCD_0123);
    run_seq(s);
  endtask
endclass

// Reset in the middle of pipelined traffic.  In-flight items come back
// reset-aborted, the bus recovers, and traffic after the reset is clean.
class axi4l_reset_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_reset_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.pipelined = 1'b1;
    m_cfg.max_outstanding = 4;
    m_cfg.coverage_enable = 1'b1;
    if (s_cfg != null) s_cfg.max_resp_delay = 6;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("before");
    s.n = 400;
    fork
      s.start(env.get_master_sequencer(0));
      begin
        repeat (60) @(posedge vif.aclk);
        tb_ctrl::reset_req = 1'b1;
        @(negedge vif.areset_n);
        // Writes cut off by the reset may or may not have landed, and the
        // RTL loopback clears on reset: from here on only check bytes
        // written after the reset.
        sb.flush();
        sb.check_unwritten = 1'b0;
        @(posedge vif.areset_n);
      end
    join
    m_cfg.pipelined = 1'b0;
    begin
      wr_rd_seq_t w = wr_rd_seq_t::type_id::create("after");
      w.n = 32;
      w.addr_lo = 'h0;
      w.addr_hi = 'hFF;
      run_seq(w);
    end
    // The KVIPS slave buffers several requests, so on the back-to-back top
    // the reset must catch accepted transfers on the bus.  The loopback RTL
    // holds one at a time, so there only the master's queue is checked.
    if (!use_dut && (env.agents[0].monitor.n_resets == 0))
      `uvm_error("AXI4L_TB", "reset did not land while transfers were open on the bus")
    if (env.agents[0].m_drv.n_abort == 0)
      `uvm_error("AXI4L_TB", "no item came back reset-aborted")
  endtask
endclass

// Callback hooks: the slave callback turns one address into SLVERR and
// stretches its response; the monitor callback counts transactions.
class axi4l_err_cb extends axi4_lite_slave_cb#(ADDR_W, DATA_W);
  int unsigned n;
  function new(string name = "axi4l_err_cb"); super.new(name); endfunction
  virtual function void pre_respond(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr,
                                    ref int unsigned extra_delay);
    if (tr.addr == 'h44) begin
      tr.resp = AXI4L_RESP_SLVERR;
      extra_delay = 7;
      n++;
    end
  endfunction
endclass

class axi4l_count_cb extends axi4_lite_monitor_cb#(ADDR_W, DATA_W);
  int unsigned n;
  function new(string name = "axi4l_count_cb"); super.new(name); endfunction
  virtual function void observed(uvm_component mon, axi4_lite_item#(ADDR_W, DATA_W) tr);
    n++;
  endfunction
endclass

class axi4l_drv_count_cb extends axi4_lite_master_cb#(ADDR_W, DATA_W);
  int unsigned pre, post;
  function new(string name = "axi4l_drv_count_cb"); super.new(name); endfunction
  virtual function void pre_drive(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr); pre++; endfunction
  virtual function void post_drive(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr); post++; endfunction
endclass

class axi4l_callback_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_callback_test)
  axi4l_err_cb       ecb;
  axi4l_count_cb     mcb;
  axi4l_drv_count_cb dcb;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    mcb = new("mcb");
    dcb = new("dcb");
    uvm_callbacks#(axi4_lite_monitor#(ADDR_W, DATA_W), axi4_lite_monitor_cb#(ADDR_W, DATA_W))::add(env.agents[0].monitor, mcb);
    uvm_callbacks#(axi4_lite_master_driver#(ADDR_W, DATA_W), axi4_lite_master_cb#(ADDR_W, DATA_W))::add(env.agents[0].m_drv, dcb);
    if (!use_dut) begin
      ecb = new("ecb");
      uvm_callbacks#(axi4_lite_slave_driver#(ADDR_W, DATA_W), axi4_lite_slave_cb#(ADDR_W, DATA_W))::add(env.get_slave_driver(), ecb);
    end
  endfunction
  virtual task body(uvm_phase phase);
    axi4l_ops_seq s = axi4l_ops_seq::type_id::create("cb");
    s.w('h40, 32'h1111_1111);
    s.w('h44, 32'h2222_2222, use_dut ? AXI4L_RESP_OKAY : AXI4L_RESP_SLVERR);
    s.r('h40, 32'h1111_1111);
    s.r('h44, use_dut ? 32'h2222_2222 : 32'h0, use_dut ? AXI4L_RESP_OKAY : AXI4L_RESP_SLVERR);
    run_seq(s);
  endtask
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (mcb.n != 4) `uvm_error("AXI4L_TB", $sformatf("monitor callback saw %0d transactions, expected 4", mcb.n))
    if ((dcb.pre != 4) || (dcb.post != 4))
      `uvm_error("AXI4L_TB", $sformatf("driver callbacks pre=%0d post=%0d, expected 4/4", dcb.pre, dcb.post))
    if (!use_dut && (ecb.n != 2)) `uvm_error("AXI4L_TB", $sformatf("slave callback fired %0d times, expected 2", ecb.n))
  endfunction
endclass

// Coverage closure: a fixed recipe of the scenarios above, with the portable
// coverage model on and a 100% goal on the back-to-back top.
class axi4l_coverage_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_coverage_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.coverage_enable = 1'b1;
    m_cfg.aw_w_order = AXI4L_AW_W_RANDOM;
    m_cfg.max_valid_delay = 2;
    if (s_cfg != null) begin
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_lo = 'h300;
      s_cfg.slverr_hi = 'h33F;
      s_cfg.decerr_enable = 1'b1;
      s_cfg.decerr_lo = 'h340;
      s_cfg.decerr_hi = 'h37F;
    end
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t r;
    pipe_seq_t p;
    // Phase 1: quick bus, random everything (covers prot, strobes, orders).
    r = rand_seq_t::type_id::create("cov_fast");
    r.n = 400;
    r.addr_hi = 'h37F;
    r.max_delay = 0;
    r.start(env.get_master_sequencer(0));
    // Phase 2: slow everything (covers the long wait buckets).
    m_cfg.resp_ready_pct = 15;
    if (s_cfg != null) begin
      s_cfg.min_ready_delay = 0;
      s_cfg.max_ready_delay = 10;
      s_cfg.max_resp_delay = 6;
    end
    r = rand_seq_t::type_id::create("cov_slow");
    r.n = 300;
    r.addr_hi = 'h37F;
    r.max_delay = 4;
    r.start(env.get_master_sequencer(0));
    // Phase 3: pipelined, for the outstanding-depth bins.
    m_cfg.resp_ready_pct = 50;
    m_cfg.pipelined = 1'b1;
    m_cfg.put_responses = 1'b1;
    m_cfg.max_outstanding = 6;
    if (s_cfg != null) begin
      s_cfg.max_ready_delay = 0;
      s_cfg.max_resp_delay = 8;
    end
    p = pipe_seq_t::type_id::create("cov_pipe");
    p.n = 32;
    p.rounds = 3;
    run_seq(p);
  endtask
  function void check_phase(uvm_phase phase);
    real got;
    real goal;
    super.check_phase(phase);
    got = env.agents[0].monitor.cov.total_pct();
    // The RTL loopback never answers SLVERR, so its ceiling is lower.
    goal = use_dut ? 75.0 : 100.0;
    if (got < goal)
      `uvm_error("AXI4L_TB", $sformatf("coverage %0.1f%% below the %0.1f%% goal", got, goal))
    else
      `uvm_info("AXI4L_TB", $sformatf("coverage %0.1f%% meets the %0.1f%% goal", got, goal), UVM_LOW)
  endfunction
endclass

//------------------------------------------------------------------------------
// RAL
//------------------------------------------------------------------------------
class axi4l_ral_base_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_ral_base_test)

  kvips_example_reg_block regmodel;
  axi4_lite_reg_adapter#(ADDR_W, DATA_W)   adapter;
  axi4_lite_reg_predictor#(ADDR_W, DATA_W) predictor;
  bit use_auto_predict = 1'b0;
  uvm_reg_addr_t reg_base = 'h0200;

  function new(string name, uvm_component parent); super.new(name, parent); endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    // The RTL loopback maps 0x000-0x1FF, so the DUT top puts the block at 0.
    if (use_dut) reg_base = 'h0;
    regmodel = kvips_example_reg_block::type_id::create("regmodel");
    regmodel.build_block(reg_base, DATA_W / 8);
    adapter = axi4_lite_reg_adapter#(ADDR_W, DATA_W)::type_id::create("adapter");
    if (!use_auto_predict)
      predictor = axi4_lite_reg_predictor#(ADDR_W, DATA_W)::type_id::create("predictor", this);
    uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    regmodel.bus_map.set_sequencer(env.get_master_sequencer(0), adapter);
    if (use_auto_predict) begin
      regmodel.bus_map.set_auto_predict(1);
    end else begin
      regmodel.bus_map.set_auto_predict(0);
      predictor.map     = regmodel.bus_map;
      predictor.adapter = adapter;
      env.ap.connect(predictor.bus_in);
    end
  endfunction

  task run_ral_seq(kvips_ral_base_seq seq);
    seq.blk   = regmodel;
    seq.model = regmodel;
    seq.start(null);
    if (seq.errors != 0)
      `uvm_error("AXI4L_RAL", $sformatf("%s finished with %0d errors", seq.get_name(), seq.errors))
  endtask
endclass

class axi4l_ral_hw_reset_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_hw_reset_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    uvm_reg_hw_reset_seq seq = uvm_reg_hw_reset_seq::type_id::create("hw_reset");
    seq.model = regmodel;
    seq.start(null);
  endtask
endclass

class axi4l_ral_bit_bash_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_bit_bash_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    uvm_reg_bit_bash_seq seq = uvm_reg_bit_bash_seq::type_id::create("bit_bash");
    seq.model = regmodel;
    seq.start(null);
  endtask
endclass

class axi4l_ral_mem_walk_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_mem_walk_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    uvm_mem_walk_seq walk = uvm_mem_walk_seq::type_id::create("mem_walk");
    kvips_ral_mem_seq mseq = kvips_ral_mem_seq::type_id::create("mem_rw");
    walk.model = regmodel;
    walk.start(null);
    run_ral_seq(mseq);
  endtask
endclass

class axi4l_ral_mirror_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_mirror_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
    seq.rounds = 6;
    run_ral_seq(seq);
  endtask
endclass

class axi4l_ral_field_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_field_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual task body(uvm_phase phase);
    kvips_ral_field_seq seq = kvips_ral_field_seq::type_id::create("fields");
    run_ral_seq(seq);
  endtask
endclass

class axi4l_ral_auto_predict_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_auto_predict_test)
  function new(string name, uvm_component parent); super.new(name, parent); use_auto_predict = 1'b1; endfunction
  virtual task body(uvm_phase phase);
    kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
    run_ral_seq(seq);
  endtask
endclass

// Pipelined master: the adapter takes its status and read data from the
// response the driver returns.
class axi4l_ral_pipelined_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_pipelined_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.pipelined = 1'b1;
    m_cfg.put_responses = 1'b1;
  endfunction
  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    adapter.provides_responses = 1'b1;
  endfunction
  virtual task body(uvm_phase phase);
    kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
    kvips_ral_field_seq  fseq = kvips_ral_field_seq::type_id::create("fields");
    run_ral_seq(seq);
    run_ral_seq(fseq);
  endtask
endclass

// SLVERR on DMA_ADDR (0x21C) must come back as UVM_NOT_OK.  Back-to-back
// only: the RTL loopback has no error window inside its aperture.
class axi4l_ral_error_status_test extends axi4l_ral_base_test;
  `uvm_component_utils(axi4l_ral_error_status_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    if (s_cfg != null) begin
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_lo = 'h021C;
      s_cfg.slverr_hi = 'h021F;
    end
  endfunction
  virtual task body(uvm_phase phase);
    uvm_status_e st;
    uvm_reg_data_t v;
    if (use_dut) begin
      `uvm_info("AXI4L_RAL", "error_status needs the KVIPS slave; skipped on the DUT top", UVM_LOW)
      return;
    end
    regmodel.dma_addr.write(st, 32'h1234_5678);
    if (st != UVM_NOT_OK) `uvm_error("AXI4L_RAL", $sformatf("DMA_ADDR write: expected UVM_NOT_OK, got %s", st.name()))
    regmodel.dma_addr.read(st, v);
    if (st != UVM_NOT_OK) `uvm_error("AXI4L_RAL", $sformatf("DMA_ADDR read: expected UVM_NOT_OK, got %s", st.name()))
    regmodel.scratch.write(st, 32'hCAFE_F00D);
    if (st != UVM_IS_OK) `uvm_error("AXI4L_RAL", "SCRATCH write should succeed")
    regmodel.scratch.mirror(st, UVM_CHECK);
    if (st != UVM_IS_OK) `uvm_error("AXI4L_RAL", "SCRATCH mirror should succeed")
  endtask
endclass

//------------------------------------------------------------------------------
// Negative tests: one fault per rule.  A test passes only if the assertion
// for its rule fired and no other assertion did.  Back-to-back top only.
//------------------------------------------------------------------------------
class axi4l_neg_base_test extends axi4l_base_test;
  `uvm_component_utils(axi4l_neg_base_test)
  int unsigned      rule;
  axi4_lite_fault_e fault = AXI4L_FAULT_NONE;
  bit               x_fault;   // needs 4-state simulation
  bit               needs_reset_pulse;

  function new(string name, uvm_component parent); super.new(name, parent); endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif.kvips_axi4l_expect_rule = rule;
    uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
  endfunction

  virtual function void post_build_cfg();
    m_cfg.handshake_timeout = 2000;
    if (axi4_lite_fault_is_master(fault)) m_cfg.fault = fault;
    else if (s_cfg != null) s_cfg.fault = fault;
    // Payload and VALID faults need a stalled channel: the slave waits at
    // least 3 cycles before READY, the master holds BREADY/RREADY low often.
    if (s_cfg != null) begin
      s_cfg.min_ready_delay = 3;
      s_cfg.max_ready_delay = 4;
    end
    if ((fault == AXI4L_FAULT_B_DROP) || (fault == AXI4L_FAULT_R_CHANGE) || (fault == AXI4L_FAULT_X_RDATA))
      m_cfg.resp_ready_pct = 20;
  endfunction

  virtual task body(uvm_phase phase);
    rand_seq_t s;
    if (use_dut) begin
      `uvm_info("AXI4L_NEG", "negative tests need the KVIPS slave; skipped on the DUT top", UVM_LOW)
      return;
    end
    s = rand_seq_t::type_id::create("neg");
    s.n = 24;
    s.rand_prot = 1'b0;
    fork
      s.start(env.get_master_sequencer(0));
      if (needs_reset_pulse) begin
        repeat (30) @(posedge vif.aclk);
        pulse_reset();
      end
    join
  endtask

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (use_dut) return;
`ifdef VERILATOR
    if (x_fault) begin
      `uvm_info("AXI4L_NEG", $sformatf("L%0d checks X/Z values; Verilator is 2-state, so this fault cannot be seen here. Run on a 4-state simulator.", rule), UVM_LOW)
      return;
    end
`endif
    if (vif.kvips_axi4l_hits[rule] == 0)
      `uvm_error("AXI4L_NEG", $sformatf("fault %s did not trip assertion L%0d", fault.name(), rule))
    else
      `uvm_info("AXI4L_NEG", $sformatf("fault %s tripped L%0d %0d time(s), as expected", fault.name(), rule,
                                       vif.kvips_axi4l_hits[rule]), UVM_LOW)
    foreach (vif.kvips_axi4l_hits[i])
      if ((i != rule) && (vif.kvips_axi4l_hits[i] != 0))
        `uvm_error("AXI4L_NEG", $sformatf("fault %s also tripped L%0d", fault.name(), i))
  endfunction
endclass

`define AXI4L_NEG_TEST(NAME, RULE, FAULT, XF, RST) \
  class NAME extends axi4l_neg_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); \
      super.new(name, parent); \
      rule = RULE; fault = FAULT; x_fault = XF; needs_reset_pulse = RST; \
    endfunction \
  endclass

`AXI4L_NEG_TEST(axi4l_neg_l1_aw_drop_test,         1,  AXI4L_FAULT_AW_DROP,        0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l2_w_change_test,        2,  AXI4L_FAULT_W_CHANGE,       0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l3_b_drop_test,          3,  AXI4L_FAULT_B_DROP,         0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l4_ar_change_test,       4,  AXI4L_FAULT_AR_CHANGE,      0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l5_r_change_test,        5,  AXI4L_FAULT_R_CHANGE,       0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l6_valid_in_reset_test,  6,  AXI4L_FAULT_VALID_IN_RESET, 0, 1)
`AXI4L_NEG_TEST(axi4l_neg_l7_x_ready_test,         7,  AXI4L_FAULT_X_READY,        1, 0)
`AXI4L_NEG_TEST(axi4l_neg_l8_x_rdata_test,         8,  AXI4L_FAULT_X_RDATA,        1, 0)
`AXI4L_NEG_TEST(axi4l_neg_l9_exokay_test,          9,  AXI4L_FAULT_EXOKAY,         0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l10_b_unsolicited_test,  10, AXI4L_FAULT_B_UNSOLICITED,  0, 0)
`AXI4L_NEG_TEST(axi4l_neg_l11_r_unsolicited_test,  11, AXI4L_FAULT_R_UNSOLICITED,  0, 0)

// L12: the limit is set to 1 while the master keeps 4 writes in flight.
class axi4l_neg_l12_max_outs_test extends axi4l_neg_base_test;
  `uvm_component_utils(axi4l_neg_l12_max_outs_test)
  function new(string name, uvm_component parent); super.new(name, parent); rule = 12; endfunction
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif.kvips_axi4l_max_outs = 1;
  endfunction
  virtual function void post_build_cfg();
    super.post_build_cfg();
    m_cfg.pipelined = 1'b1;
    m_cfg.put_responses = 1'b1;
    m_cfg.max_outstanding = 4;
    if (s_cfg != null) begin
      s_cfg.min_ready_delay = 0;
      s_cfg.max_ready_delay = 0;
      s_cfg.min_resp_delay = 4;
      s_cfg.max_resp_delay = 6;
    end
  endfunction
  virtual task body(uvm_phase phase);
    pipe_seq_t p;
    if (use_dut) return;
    p = pipe_seq_t::type_id::create("outs");
    p.n = 8;
    p.rounds = 1;
    run_seq(p);
  endtask
endclass
