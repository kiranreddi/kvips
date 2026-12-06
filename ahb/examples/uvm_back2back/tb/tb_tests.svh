`ifndef KVIPS_AHB_EX_TB_TESTS_SVH
`define KVIPS_AHB_EX_TB_TESTS_SVH

class ahb_objtn_clear_catcher extends uvm_report_catcher;
  function new(string name = "ahb_objtn_clear_catcher");
    super.new(name);
  endfunction

  virtual function action_e catch();
    if (get_id() == "OBJTN_CLEAR") begin
      return CAUGHT;
    end
    return THROW;
  endfunction
endclass

class ahb_deny_nonsec_policy extends ahb_security_policy#(16);
  `uvm_object_utils(ahb_deny_nonsec_policy)

  function new(string name = "ahb_deny_nonsec_policy");
    super.new(name);
  endfunction

  virtual function bit allow(
    logic [15:0] addr,
    bit         nonsec,
    logic [3:0] prot,
    bit         write
  );
    return !nonsec;
  endfunction
endclass

class ahb_b2b_base_test extends uvm_test;
  `uvm_component_utils(ahb_b2b_base_test)

  localparam int ADDR_W  = 16;
  localparam int DATA_W  = 32;
  localparam int HRESP_W = 2;

`ifdef VERILATOR
  virtual ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)) vif;
`else
  typedef virtual ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)) ahb_vif_t;
  ahb_vif_t vif;
`endif

  ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W) env_cfg;
  ahb_env#(ADDR_W, DATA_W, HRESP_W)     env;

  ahb_cfg#(ADDR_W, DATA_W, HRESP_W) m_cfg;
  ahb_cfg#(ADDR_W, DATA_W, HRESP_W) s_cfg;

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  virtual function void post_build_cfg();
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);

`ifdef VERILATOR
    uvm_root::get().set_report_severity_id_action(UVM_WARNING, "OBJTN_CLEAR", UVM_NO_ACTION);
  uvm_root::get().set_report_id_action("OBJTN_CLEAR", UVM_NO_ACTION);
    begin
      uvm_phase run_phase;
      uvm_objection run_obj;
      run_phase = uvm_run_phase::get();
      run_obj = (run_phase == null) ? null : run_phase.get_objection();
      if (run_obj != null) begin
        run_obj.set_report_severity_id_action(UVM_WARNING, "OBJTN_CLEAR", UVM_NO_ACTION);
        run_obj.set_report_id_action("OBJTN_CLEAR", UVM_NO_ACTION);
      end
    end
    begin
      ahb_objtn_clear_catcher c;
      c = new();
      uvm_report_cb::add(null, c);
    end
`endif
  `ifdef UVM_NO_DPI
    uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
    uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
  `endif

    if (!uvm_config_db#(virtual interface ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)))::get(this, "", "vif", vif)) begin
      `uvm_fatal("AHB_TB", "Missing vif in config DB (key: vif)")
    end

    env_cfg = ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("env_cfg");

    // Master agent
    begin
      ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W) a;
      m_cfg = ahb_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("m_cfg");
      m_cfg.vif = vif;
      m_cfg.apply_plusargs();
      if ($test$plusargs("VIP_TRACE")) m_cfg.trace_enable = 1'b1;
      if ($test$plusargs("VIP_COV"))   m_cfg.coverage_enable = 1'b1;

      a = ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("m_agent_cfg");
      a.set_role_master();
      a.is_active = UVM_ACTIVE;
      a.cfg = m_cfg;
      env_cfg.add_agent_cfg(a);
    end

    // Slave agent
    begin
      ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W) a;
      s_cfg = ahb_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("s_cfg");
      s_cfg.vif = vif;
      s_cfg.apply_plusargs();
      // Avoid duplicate monitoring when master+slave share a single vif.
      s_cfg.monitor_enable = 1'b0;
      if ($test$plusargs("VIP_TRACE")) s_cfg.trace_enable = 1'b1;

      a = ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("s_agent_cfg");
      a.set_role_slave();
      a.is_active = UVM_ACTIVE;
      a.cfg = s_cfg;
      env_cfg.add_agent_cfg(a);
    end

    post_build_cfg();

    // Keep the scoreboard's byte-lane model aligned with the responder when
    // an integration selects big-endian memory behavior.
    uvm_config_db#(ahb_endian_e)::set(this, "env.sb", "endian", m_cfg.endian);
    uvm_config_db#(ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W))::set(this, "env", "cfg", env_cfg);
    env = ahb_env#(ADDR_W, DATA_W, HRESP_W)::type_id::create("env", this);
  endfunction

  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    `uvm_info("AHB_TB",
      $sformatf("AHB mode=%s (plusarg +AHB_MODE=AHB_LITE|AHB_FULL)",
        (m_cfg.mode == AHB_MODE_LITE) ? "AHB_LITE" : "AHB_FULL"),
      UVM_LOW)
  endfunction
endclass

class ahb_smoke_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_smoke_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_smoke_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 10;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_single_read_write_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_single_read_write_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_single_rw_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 50;
    seq.span_bytes = 1024;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_wait_state_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_wait_state_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    s_cfg.allow_wait_states = 1'b1;
    s_cfg.min_wait = 0;
    s_cfg.max_wait = 8;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_wait_state_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 300;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_incr_burst_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_incr_burst_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_incr_burst_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 100;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_wrap_burst_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_wrap_burst_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_wrap_burst_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 100;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_back_to_back_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_back_to_back_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_back_to_back_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 1000;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_error_response_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_error_response_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    s_cfg.err_enable = 1'b1;
    s_cfg.err_pct = 100;
    s_cfg.err_addr_lo = 16'h0100;
    s_cfg.err_addr_hi = 16'h01ff;
    uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_error_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 300;
    seq.base_addr = 16'h0000;
    seq.span_bytes = 512;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_random_stress_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_random_stress_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_random_stress_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 2000;
    seq.span_bytes = 4096;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

// Callbacks: master hooks run once per item, the slave hook once per beat,
// and what the hooks choose is what the monitor sees on the bus.
class ahb_tb_mcb extends ahb_master_cb#(16, 32, 2);
  int unsigned n_pre, n_post;
  function new(string name = "ahb_tb_mcb"); super.new(name); endfunction
  virtual function void pre_send(uvm_component drv, ahb_item#(16, 32, 2) tr);
    n_pre++;
    tr.prot = 4'b1010;
  endfunction
  virtual function void post_send(uvm_component drv, ahb_item#(16, 32, 2) tr);
    n_post++;
  endfunction
endclass

class ahb_tb_scb extends ahb_slave_cb#(16, 32, 2);
  int unsigned n_beat;
  function new(string name = "ahb_tb_scb"); super.new(name); endfunction
  virtual function void beat_seen(uvm_component drv, ahb_item#(16, 32, 2) tr,
                                  inout ahb_resp_e resp, inout int unsigned wait_cycles);
    n_beat++;
    wait_cycles = 1;
    resp = tr.addr[6] ? AHB_RESP_ERROR : AHB_RESP_OKAY;
  endfunction
endclass

class ahb_tb_moncb extends ahb_monitor_cb#(16, 32, 2);
  int unsigned n_obs, n_err, bad;
  function new(string name = "ahb_tb_moncb"); super.new(name); endfunction
  virtual function void observed(uvm_component mon, ahb_item#(16, 32, 2) tr);
    bit err = (tr.resp[0] == 2'b01);
    n_obs++;
    if (err) n_err++;
    if (err != tr.addr[6]) bad++;
    if (tr.prot != 4'b1010) bad++;
    // OKAY: one wait state.  ERROR: one wait state plus the first ERROR cycle.
    if (tr.wait_cycles[0] != (err ? 2 : 1)) bad++;
  endfunction
endclass

class ahb_callback_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_callback_test)
  localparam int N = 300;
  ahb_tb_mcb   mcb;
  ahb_tb_scb   scb;
  ahb_tb_moncb moncb;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);  // hooks inject errors
  endfunction
  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    mcb = new(); scb = new(); moncb = new();
    uvm_callbacks#(ahb_master_driver#(16, 32, 2, 1'b0), ahb_master_cb#(16, 32, 2))::add(env.agents[0].m_drv, mcb);
    uvm_callbacks#(ahb_slave_driver#(16, 32, 2, 1'b0), ahb_slave_cb#(16, 32, 2))::add(env.agents[1].s_drv, scb);
    uvm_callbacks#(ahb_monitor#(16, 32, 2, 1'b0), ahb_monitor_cb#(16, 32, 2))::add(env.agents[0].monitor, moncb);
  endfunction
  task run_phase(uvm_phase phase);
    ahb_random_stress_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seq = new("cb");
    seq.num_txns = N;
    seq.span_bytes = 4096;
    seq.start(env.get_master_sequencer(0));
    repeat (5) @(posedge vif.HCLK);
    phase.drop_objection(this);
  endtask
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if ((mcb.n_pre != N) || (mcb.n_post != N))
      `uvm_error("AHB_CB", $sformatf("master hooks pre=%0d post=%0d, want %0d", mcb.n_pre, mcb.n_post, N))
    if ((scb.n_beat == 0) || (scb.n_beat != moncb.n_obs))
      `uvm_error("AHB_CB", $sformatf("slave saw %0d beats, monitor %0d", scb.n_beat, moncb.n_obs))
    if ((moncb.n_err == 0) || (moncb.n_err == moncb.n_obs))
      `uvm_error("AHB_CB", $sformatf("want a mix of OKAY and ERROR, got %0d errors in %0d beats", moncb.n_err, moncb.n_obs))
    if (moncb.bad)
      `uvm_error("AHB_CB", $sformatf("%0d beats did not match the hooks", moncb.bad))
    else
      `uvm_info("AHB_CB", $sformatf("%0d items, %0d beats (%0d ERROR) all matched the hooks",
                                    N, moncb.n_obs, moncb.n_err), UVM_LOW)
  endfunction
endclass

// Coverage closure on the portable model: directions, sizes, every burst
// type, NONSEQ/SEQ, stalls, ERROR responses and pipelined transfers.
class ahb_coverage_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_coverage_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.coverage_enable = 1'b1;
    s_cfg.allow_wait_states = 1'b1;
    s_cfg.min_wait = 0;
    s_cfg.max_wait = 10;
    s_cfg.err_enable = 1'b1;
    s_cfg.err_addr_lo = 'h0380;  // traffic stays below 1KB
    s_cfg.err_addr_hi = 'h03FF;
    s_cfg.err_pct = 0;  // errors only inside the window
    uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);
  endfunction
  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    env.agents[0].monitor.kcov.goal = 100.0;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_random_stress_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("cov_slow");
    seq.num_txns = 600;
    seq.span_bytes = 4096;
    seq.start(seqr);
    s_cfg.max_wait = 0;
    seq = new("cov_fast");
    seq.num_txns = 400;
    seq.span_bytes = 3840;
    seq.start(seqr);
    // Undefined-length INCR bursts: with wrapping off the master sends
    // each WRAPx as an INCR of random length.
    m_cfg.allow_wrap = 1'b0;
    seq = new("cov_incr");
    seq.num_txns = 300;
    seq.span_bytes = 3840;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

// Sends one prepared item.
class ahb_seq_item_seq #(int ADDR_W = 32, int DATA_W = 32, int HRESP_W = 2) extends ahb_base_seq#(ADDR_W, DATA_W, HRESP_W);
  `uvm_object_param_utils(ahb_seq_item_seq#(ADDR_W, DATA_W, HRESP_W))
  ahb_item#(ADDR_W, DATA_W, HRESP_W) item;
  function new(string name = "ahb_seq_item_seq"); super.new(name); endfunction
  task body();
    start_item(item);
    finish_item(item);
  endtask
endclass

// Undefined-length INCR bursts that start close to the end of a 1 KB block.
// The master re-draws the length of an INCR burst, so it must keep the new
// length inside the block (AHB forbids a burst crossing a 1 KB boundary).
// This also covers a WRAP burst sent as INCR when wrapping is off.
class ahb_incr_1kb_clamp_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_incr_1kb_clamp_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.allow_wrap    = 1'b0;
    m_cfg.max_incr_len  = 16;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    for (int i = 0; i < 60; i++) begin
      ahb_item#(ADDR_W, DATA_W, HRESP_W) tr;
      ahb_seq_item_seq#(ADDR_W, DATA_W, HRESP_W) seq;
      tr = ahb_item#(ADDR_W, DATA_W, HRESP_W)::type_id::create($sformatf("tr_%0d", i));
      tr.write = (i % 2 == 0);
      tr.size  = AHB_SIZE_8;
      // Byte transfers in the last 12 bytes of a block, for all 4 blocks.
      tr.addr  = ADDR_W'(((i / 2) % 4) * 1024 + 1012 + ((i / 8) % 12));
      tr.burst = (i % 3 == 0) ? AHB_BURST_WRAP4 : AHB_BURST_INCR;
      tr.len   = 4;
      tr.prot  = 4'h0;
      tr.lock  = 1'b0;
      if (tr.write) begin
        tr.wdata = new[4];
        foreach (tr.wdata[j]) tr.wdata[j] = $urandom();
      end
      seq = new("one");
      seq.item = tr;
      seq.start(seqr);
    end
    phase.drop_objection(this);
  endtask
endclass

class ahb_busy_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_busy_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.insert_busy = 1'b1;
    m_cfg.busy_pct = 50;
    // BUSY is exercised independently from extended data-phase stalls; the
    // wait-state test covers that timing dimension and keeps this directed
    // sequence focused on BUSY acceptance and preservation of burst state.
    s_cfg.allow_wait_states = 1'b0;
    s_cfg.min_wait = 0;
    s_cfg.max_wait = 0;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_busy_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_boundary_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_boundary_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_boundary_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_security_policy_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_security_policy_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    ahb_deny_nonsec_policy p;
    p = ahb_deny_nonsec_policy::type_id::create("deny_nonsec");
    s_cfg.security_policy = p;
    s_cfg.security_policy_enable = 1'b1;
    uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_security_policy_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    if (s_cfg.access_allowed(16'h0100, 1'b1, 4'h0, 1'b1))
      `uvm_error("AHB_POLICY", "Policy unexpectedly allowed non-secure access")
    if (!s_cfg.access_allowed(16'h0104, 1'b0, 4'h0, 1'b1))
      `uvm_error("AHB_POLICY", "Policy unexpectedly denied secure access")
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.start(seqr);
    if (env.sb.sum_err != 1)
      `uvm_error("AHB_POLICY", $sformatf("Expected one denied transfer, observed %0d errors", env.sb.sum_err))
    phase.drop_objection(this);
  endtask
endclass

class ahb_big_endian_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_big_endian_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.endian = AHB_ENDIAN_BIG;
    s_cfg.endian = AHB_ENDIAN_BIG;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_endian_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.endian = AHB_ENDIAN_BIG;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_legality_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_legality_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  task run_phase(uvm_phase phase);
    phase.raise_objection(this);
    if (m_cfg.legal_transfer(16'h0001, AHB_SIZE_32, AHB_BURST_SINGLE, 1))
      `uvm_error("AHB_LEGAL", "Misaligned word transfer was accepted")
    if (m_cfg.legal_transfer(16'h03fc, AHB_SIZE_32, AHB_BURST_INCR4, 4))
      `uvm_error("AHB_LEGAL", "Transfer crossing the 1KB boundary was accepted")
    if (m_cfg.legal_transfer(16'h0000, AHB_SIZE_64, AHB_BURST_SINGLE, 1))
      `uvm_error("AHB_LEGAL", "Transfer wider than the 32-bit bus was accepted")
    if (!m_cfg.legal_transfer(16'h0100, AHB_SIZE_32, AHB_BURST_INCR4, 4))
      `uvm_error("AHB_LEGAL", "Legal aligned INCR4 transfer was rejected")
    `uvm_info("AHB_LEGAL", "Alignment, bus-width, and 1KB legality checks passed", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass

class ahb_full_retry_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_full_retry_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.mode = AHB_MODE_FULL;
    m_cfg.force_resp_enable = 1'b1;
    s_cfg.mode = AHB_MODE_FULL;
    vif.kvips_ahb_full_en = 1'b1;  // H11: RETRY/SPLIT are legal
    s_cfg.force_resp_enable = 1'b1;
    s_cfg.force_resp = AHB_RESP_RETRY;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_full_response_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.expected_resp = AHB_RESP_RETRY;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_full_split_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_full_split_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    m_cfg.mode = AHB_MODE_FULL;
    m_cfg.force_resp_enable = 1'b1;
    s_cfg.mode = AHB_MODE_FULL;
    vif.kvips_ahb_full_en = 1'b1;  // H11: RETRY/SPLIT are legal
    s_cfg.force_resp_enable = 1'b1;
    s_cfg.force_resp = AHB_RESP_SPLIT;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_full_response_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.expected_resp = AHB_RESP_SPLIT;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

class ahb_reset_recovery_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_reset_recovery_test)
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void post_build_cfg();
    s_cfg.allow_wait_states = 1'b1;
    s_cfg.min_wait = 0;
    s_cfg.max_wait = 3;
  endfunction
  task run_phase(uvm_phase phase);
    ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr;
    ahb_back_to_back_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    phase.raise_objection(this);
    seqr = env.get_master_sequencer(0);
    seq = new("seq");
    seq.num_txns = 100;
    seq.start(seqr);
    phase.drop_objection(this);
  endtask
endclass

  //--------------------------------------------------------------------------
  // RAL tests: kvips_example_reg_block accessed through ahb_reg_adapter.
  // The slave memory model backs the registers.  Prediction is explicit
  // (monitor -> ahb_reg_predictor) unless use_auto_predict is set.
  //--------------------------------------------------------------------------
  class ahb_ral_base_test extends ahb_b2b_base_test;
    `uvm_component_utils(ahb_ral_base_test)

    kvips_example_reg_block regmodel;
    ahb_reg_adapter#(ADDR_W, DATA_W, HRESP_W)   adapter;
    ahb_reg_predictor#(ADDR_W, DATA_W, HRESP_W) predictor;
    bit use_auto_predict = 1'b0;
    uvm_reg_addr_t reg_base = 'h0200;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);
      regmodel = kvips_example_reg_block::type_id::create("regmodel");
      regmodel.build_block(reg_base, 4);
      adapter = ahb_reg_adapter#(ADDR_W, DATA_W, HRESP_W)::type_id::create("adapter");
      if (!use_auto_predict)
        predictor = ahb_reg_predictor#(ADDR_W, DATA_W, HRESP_W)::type_id::create("predictor", this);
      // The scoreboard is redundant here; the register layer checks data.
      uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);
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

    virtual task ral_body(uvm_phase phase);
    endtask

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      @(posedge vif.HCLK iff vif.HRESETn === 1'b1);
      repeat (2) @(posedge vif.HCLK);
      ral_body(phase);
      repeat (5) @(posedge vif.HCLK);
      phase.drop_objection(this);
    endtask

    task run_ral_seq(kvips_ral_base_seq seq);
      seq.blk   = regmodel;
      seq.model = regmodel;
      seq.start(null);
      if (seq.errors != 0)
        `uvm_error("AHB_RAL", $sformatf("%s finished with %0d errors", seq.get_name(), seq.errors))
    endtask
  endclass

  class ahb_ral_hw_reset_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_hw_reset_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_hw_reset_seq seq = uvm_reg_hw_reset_seq::type_id::create("hw_reset");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class ahb_ral_bit_bash_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_bit_bash_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_bit_bash_seq seq = uvm_reg_bit_bash_seq::type_id::create("bit_bash");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class ahb_ral_mem_walk_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_mem_walk_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_mem_walk_seq walk = uvm_mem_walk_seq::type_id::create("mem_walk");
      kvips_ral_mem_seq mseq = kvips_ral_mem_seq::type_id::create("mem_rw");
      walk.model = regmodel;
      walk.start(null);
      run_ral_seq(mseq);
    endtask
  endclass

  class ahb_ral_mirror_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_mirror_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      seq.rounds = 6;
      run_ral_seq(seq);
    endtask
  endclass

  class ahb_ral_field_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_field_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_field_seq seq = kvips_ral_field_seq::type_id::create("fields");
      run_ral_seq(seq);
    endtask
  endclass

  // Same mirror traffic, but the map predicts on its own (no monitor).
  class ahb_ral_auto_predict_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_auto_predict_test)
    function new(string name, uvm_component parent); super.new(name, parent); use_auto_predict = 1'b1; endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      run_ral_seq(seq);
    endtask
  endclass

  // An error response on one register address must come back as UVM_NOT_OK,
  // while neighbouring registers keep working.
  class ahb_ral_error_status_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_error_status_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.err_enable  = 1'b1;
      s_cfg.err_pct     = 0;   // range only: err_pct is a separate random rate
      s_cfg.err_addr_lo = 16'h021C;
      s_cfg.err_addr_hi = 16'h021F;
    endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_status_e st;
      uvm_reg_data_t v;
      regmodel.dma_addr.write(st, 32'h1234_5678);
      if (st != UVM_NOT_OK) `uvm_error("AHB_RAL", $sformatf("DMA_ADDR write: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.dma_addr.read(st, v);
      if (st != UVM_NOT_OK) `uvm_error("AHB_RAL", $sformatf("DMA_ADDR read: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.scratch.write(st, 32'hCAFE_F00D);
      if (st != UVM_IS_OK) `uvm_error("AHB_RAL", "SCRATCH write should succeed")
      regmodel.scratch.mirror(st, UVM_CHECK);
      if (st != UVM_IS_OK) `uvm_error("AHB_RAL", "SCRATCH mirror should succeed")
    endtask
  endclass

  // Register traffic with slave wait states and HPROT/HNONSEC attributes.
  class ahb_ral_wait_state_test extends ahb_ral_base_test;
    `uvm_component_utils(ahb_ral_wait_state_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.min_wait = 0;
      s_cfg.max_wait = 6;
    endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq m = kvips_ral_mirror_seq::type_id::create("mirror");
      kvips_ral_field_seq  f = kvips_ral_field_seq::type_id::create("fields");
      adapter.prot = 4'b0001;
      run_ral_seq(m);
      run_ral_seq(f);
    endtask
  endclass

//------------------------------------------------------------------------------
// Negative tests: each injects one protocol fault and passes only if the
// matching assertion (Hn, see ahb/docs/vplan.yaml) fires and no other does.
//------------------------------------------------------------------------------
class ahb_neg_base_test extends ahb_b2b_base_test;
  `uvm_component_utils(ahb_neg_base_test)
  int unsigned rule;
  ahb_fault_e  fault = AHB_FAULT_NONE;
  bit          slave_fault;   // the fault is injected by the slave
  bit          x_fault;       // needs a 4-state simulator
  bit          all_errors;    // every transfer gets an ERROR response
  int unsigned min_wait = 2;
  int unsigned max_wait = 4;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction

  function bit not_applicable(output string why);
    why = "";
`ifdef VERILATOR
    if (x_fault) why = "checks X/Z values; Verilator is 2-state, so this fault cannot be seen here. Run on a 4-state simulator.";
`endif
    return (why != "");
  endfunction

  virtual function void post_build_cfg();
    string why;
    if (!not_applicable(why)) begin
      if (slave_fault) s_cfg.fault = fault;
      else             m_cfg.fault = fault;
    end
    s_cfg.allow_wait_states = 1'b1;
    s_cfg.min_wait = min_wait;
    s_cfg.max_wait = max_wait;
    if (all_errors) begin
      s_cfg.err_enable  = 1'b1;
      s_cfg.err_addr_lo = '0;
      s_cfg.err_addr_hi = '1;
    end
    uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);
    neg_cfg();
  endfunction

  virtual function void neg_cfg();
  endfunction

  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    vif.kvips_ahb_expect_rule = rule;
  endfunction

  virtual task neg_traffic(ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr);
    ahb_random_stress_seq#(ADDR_W, DATA_W, HRESP_W) seq;
    seq = new("neg");
    seq.num_txns = 40;
    seq.start(seqr);
  endtask

  task run_phase(uvm_phase phase);
    phase.raise_objection(this);
    neg_traffic(env.get_master_sequencer(0));
    repeat (10) @(posedge vif.HCLK);
    phase.drop_objection(this);
  endtask

  function void check_phase(uvm_phase phase);
    string why;
    super.check_phase(phase);
    if (not_applicable(why)) begin
      `uvm_info("AHB_NEG", $sformatf("H%0d %s", rule, why), UVM_LOW)
      return;
    end
    if (vif.kvips_ahb_hits[rule] == 0)
      `uvm_error("AHB_NEG", $sformatf("%s did not trip assertion H%0d", fault.name(), rule))
    else
      `uvm_info("AHB_NEG", $sformatf("%s tripped H%0d %0d time(s), as expected", fault.name(), rule,
                                     vif.kvips_ahb_hits[rule]), UVM_LOW)
    for (int i = 0; i < 16; i++)
      if ((i != rule) && (vif.kvips_ahb_hits[i] != 0))
        `uvm_error("AHB_NEG", $sformatf("%s also tripped H%0d", fault.name(), i))
  endfunction
endclass

`define AHB_NEG_TEST(NAME, RULE, FAULT, SLV, XF, ERR, WMIN, WMAX) \
  class NAME extends ahb_neg_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); \
      super.new(name, parent); \
      rule = RULE; fault = FAULT; slave_fault = SLV; x_fault = XF; all_errors = ERR; \
      min_wait = WMIN; max_wait = WMAX; \
    endfunction \
  endclass

`AHB_NEG_TEST(ahb_neg_h1_trans_change_in_wait_test, 1,  AHB_FAULT_TRANS_CHANGE_IN_WAIT, 0, 0, 0, 3, 3)
`AHB_NEG_TEST(ahb_neg_h2_wdata_change_in_wait_test, 2,  AHB_FAULT_WDATA_CHANGE_IN_WAIT, 0, 0, 0, 2, 4)
`AHB_NEG_TEST(ahb_neg_h3_err_first_extend_test,     3,  AHB_FAULT_ERR_FIRST_EXTEND,     1, 0, 1, 0, 2)
`AHB_NEG_TEST(ahb_neg_h4_err_single_cycle_test,     4,  AHB_FAULT_ERR_SINGLE_CYCLE,     1, 0, 1, 0, 2)
`AHB_NEG_TEST(ahb_neg_h5_idle_wait_test,            5,  AHB_FAULT_IDLE_WAIT,            1, 0, 0, 0, 2)
`AHB_NEG_TEST(ahb_neg_h7_seq_ctrl_change_test,      7,  AHB_FAULT_SEQ_CTRL_CHANGE,      0, 0, 0, 0, 2)
`AHB_NEG_TEST(ahb_neg_h8_seq_addr_jump_test,        8,  AHB_FAULT_SEQ_ADDR_JUMP,        0, 0, 0, 0, 2)
`AHB_NEG_TEST(ahb_neg_h11_retry_in_lite_test,       11, AHB_FAULT_RETRY_IN_LITE,        1, 0, 0, 0, 2)
`AHB_NEG_TEST(ahb_neg_h12_x_ctrl_test,              12, AHB_FAULT_X_CTRL,               0, 1, 0, 0, 2)
`AHB_NEG_TEST(ahb_neg_h14_burst_truncate_test,      14, AHB_FAULT_BURST_TRUNCATE,       0, 0, 0, 0, 2)

// One write item, as given (used to put illegal transfers on the bus).
class ahb_neg_item_seq extends uvm_sequence #(ahb_item#(16, 32, 2));
  `uvm_object_utils(ahb_neg_item_seq)
  logic [15:0] addr;
  ahb_burst_e  burst;
  int unsigned len;
  function new(string name = "ahb_neg_item_seq"); super.new(name); endfunction
  task body();
    ahb_item#(16, 32, 2) tr;
    tr = ahb_item#(16, 32, 2)::type_id::create("tr");
    start_item(tr);
    tr.write = 1'b1;
    tr.addr  = addr;
    tr.size  = AHB_SIZE_32;
    tr.burst = burst;
    tr.len   = len;
    tr.prot  = 4'h3;
    tr.wdata = new[len];
    foreach (tr.wdata[i]) tr.wdata[i] = 32'hA5A5_0000 + i;
    finish_item(tr);
  endtask
endclass

// H9 and H10 are driven by illegal items, with the master's own legality
// check switched off so the transfer reaches the bus.
class ahb_neg_illegal_item_test extends ahb_neg_base_test;
  `uvm_component_utils(ahb_neg_illegal_item_test)
  logic [ADDR_W-1:0] bad_addr;
  ahb_burst_e        bad_burst;
  int unsigned       bad_len;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function void neg_cfg();
    m_cfg.strict_legality_enable = 1'b0;
  endfunction
  virtual task neg_traffic(ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr);
    ahb_neg_item_seq seq;
    seq = new("bad");
    seq.addr = bad_addr; seq.burst = bad_burst; seq.len = bad_len;
    seq.start(seqr);
  endtask
endclass

class ahb_neg_h9_incr_cross_1kb_test extends ahb_neg_illegal_item_test;
  `uvm_component_utils(ahb_neg_h9_incr_cross_1kb_test)
  function new(string name, uvm_component parent);
    super.new(name, parent);
    rule = 9; bad_addr = 16'h03F8; bad_burst = AHB_BURST_INCR4; bad_len = 4;
  endfunction
endclass

class ahb_neg_h10_unaligned_test extends ahb_neg_illegal_item_test;
  `uvm_component_utils(ahb_neg_h10_unaligned_test)
  function new(string name, uvm_component parent);
    super.new(name, parent);
    rule = 10; bad_addr = 16'h0102; bad_burst = AHB_BURST_SINGLE; bad_len = 1;
  endfunction
endclass

// H6 needs an undefined-length INCR burst, which the random sequence does
// not generate: send one directly.
class ahb_neg_h6_seq_after_idle_test extends ahb_neg_base_test;
  `uvm_component_utils(ahb_neg_h6_seq_after_idle_test)
  function new(string name, uvm_component parent);
    super.new(name, parent);
    rule = 6; fault = AHB_FAULT_SEQ_AFTER_IDLE; min_wait = 0; max_wait = 2;
  endfunction
  virtual function void neg_cfg();
    m_cfg.max_incr_len = 0;  // keep the item's own length
  endfunction
  virtual task neg_traffic(ahb_sequencer#(ADDR_W, DATA_W, HRESP_W) seqr);
    ahb_neg_item_seq seq;
    seq = new("incr");
    seq.addr = 16'h0100; seq.burst = AHB_BURST_INCR; seq.len = 6;
    seq.start(seqr);
  endtask
endclass

// H13 is a profile rule: with the no-BUSY profile on, BUSY trips it.
class ahb_neg_h13_busy_profile_test extends ahb_neg_base_test;
  `uvm_component_utils(ahb_neg_h13_busy_profile_test)
  function new(string name, uvm_component parent); super.new(name, parent); rule = 13; endfunction
  virtual function void neg_cfg();
    m_cfg.insert_busy = 1'b1;
    m_cfg.busy_pct = 50;
    vif.kvips_ahb_strict_en = 1'b1;
  endfunction
endclass

`endif // KVIPS_AHB_EX_TB_TESTS_SVH
