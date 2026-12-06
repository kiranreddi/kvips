//------------------------------------------------------------------------------
// AXI4-Stream tests (included by tb_pkg)
//------------------------------------------------------------------------------

typedef axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W)        cfg_t;
typedef axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W)  agent_cfg_t;
typedef axi4_stream_env_cfg#(DATA_W, ID_W, DEST_W, USER_W)    env_cfg_t;
typedef axi4_stream_env#(DATA_W, ID_W, DEST_W, USER_W)        env_t;
typedef axi4_stream_scoreboard#(DATA_W, ID_W, DEST_W, USER_W) sb_t;
typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W)       item_t;
typedef axi4_stream_monitor#(DATA_W, ID_W, DEST_W, USER_W)    mon_t;
typedef axi4_stream_master_driver#(DATA_W, ID_W, DEST_W, USER_W) mdrv_t;
typedef axi4_stream_slave_driver#(DATA_W, ID_W, DEST_W, USER_W)  sdrv_t;
typedef virtual axi4_stream_if #(DATA_W, ID_W, DEST_W, USER_W) vif_t;

typedef axi4_stream_base_seq#(DATA_W, ID_W, DEST_W, USER_W)   base_seq_t;
typedef axi4_stream_random_seq#(DATA_W, ID_W, DEST_W, USER_W) rand_seq_t;

class axis_objtn_catcher extends uvm_report_catcher;
  function new(string name = "axis_objtn_catcher");
    super.new(name);
  endfunction
  virtual function action_e catch();
    if (get_id() == "OBJTN_CLEAR") return CAUGHT;
    return THROW;
  endfunction
endclass

// A list of directed packets: length, stream, fill pattern.
class axis_pkts_seq extends axi4_stream_base_seq#(DATA_W, ID_W, DEST_W, USER_W);
  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;
  int unsigned lens[$];
  int unsigned ids[$];
  int unsigned pos_pct;
  bit          rand_user;
  `uvm_object_utils(axis_pkts_seq)
  function new(string name = "axis_pkts_seq"); super.new(name); endfunction
  function void add(int unsigned len, int unsigned id = 0);
    lens.push_back(len);
    ids.push_back(id);
  endfunction
  task body();
    foreach (lens[i]) send(lens[i], ID_W'(ids[i]), DEST_W'(ids[i]), pos_pct, rand_user);
  endtask
endclass

//------------------------------------------------------------------------------
// Base test
//------------------------------------------------------------------------------
class axis_base_test extends uvm_test;
  `uvm_component_utils(axis_base_test)

  vif_t     vif_in;
  vif_t     vif_out;
  bit       use_dut;
  env_cfg_t env_cfg;
  env_t     env;
  sb_t      sb;
  cfg_t     m_cfg;
  cfg_t     s_cfg;

  int unsigned drain_cycles = 40;
  // Minimum packets the scoreboard must match (0 = no check).
  int unsigned min_matches = 1;

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  virtual function void post_build_cfg();
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
`ifdef VERILATOR
    begin
      axis_objtn_catcher c;
      c = new();
      uvm_report_cb::add(null, c);
    end
`endif
`ifdef UVM_NO_DPI
    uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
    uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
    uvm_root::get().set_timeout(20ms, 1);
    if (!uvm_config_db#(vif_t)::get(this, "", "vif_in", vif_in))
      `uvm_fatal("AXIS_TB", "Missing vif_in in config DB")
    if (!uvm_config_db#(vif_t)::get(this, "", "vif_out", vif_out))
      `uvm_fatal("AXIS_TB", "Missing vif_out in config DB")
    void'(uvm_config_db#(bit)::get(this, "", "use_dut", use_dut));

    env_cfg = env_cfg_t::type_id::create("env_cfg");
    begin
      agent_cfg_t a;
      m_cfg = cfg_t::type_id::create("m_cfg");
      m_cfg.vif = vif_in;
      m_cfg.apply_plusargs();
      // On the back-to-back top the slave's monitor sees the same wires.
      if (!use_dut) m_cfg.monitor_enable = 1'b0;
      a = agent_cfg_t::type_id::create("m_agent_cfg");
      a.set_role_master();
      a.cfg = m_cfg;
      env_cfg.add_agent_cfg(a);
    end
    begin
      agent_cfg_t a;
      s_cfg = cfg_t::type_id::create("s_cfg");
      s_cfg.vif = vif_out;
      s_cfg.apply_plusargs();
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
    // Expected: what the master driver sent.  Actual: what the slave side saw.
    mdrv().sent_ap.connect(sb.exp_export);
    smon().ap.connect(sb.act_export);
  endfunction

  function mdrv_t mdrv(); return env.agents[0].m_drv; endfunction
  function sdrv_t sdrv(); return env.agents[1].s_drv; endfunction
  function mon_t  smon(); return env.agents[1].monitor; endfunction
  function mon_t  mmon(); return env.agents[0].monitor; endfunction

  virtual task body(uvm_phase phase);
  endtask

  task wait_reset_done();
    @(posedge vif_in.aclk iff vif_in.areset_n === 1'b1);
    repeat (2) @(posedge vif_in.aclk);
  endtask

  // Wait until every packet sent has arrived (or a cycle limit runs out).
  task wait_drained(int unsigned limit = 20000);
    for (int unsigned c = 0; c < limit; c++) begin
      if ((sb.n_pending_exp() == 0) && (mdrv().active.size() == 0)) break;
      @(posedge vif_in.aclk);
    end
  endtask

  task run_phase(uvm_phase phase);
    phase.raise_objection(this);
    wait_reset_done();
    body(phase);
    wait_drained();
    repeat (drain_cycles) @(posedge vif_in.aclk);
    phase.drop_objection(this);
  endtask

  task run_seq(base_seq_t seq);
    seq.start(env.get_master_sequencer(0));
  endtask

  task pulse_reset();
    tb_ctrl::reset_req = 1'b1;
    @(negedge vif_in.areset_n);
    @(posedge vif_in.areset_n);
    repeat (2) @(posedge vif_in.aclk);
  endtask

  function int unsigned sva_hits(int unsigned rule);
    int unsigned n;
    n = vif_in.kvips_axis_hits[rule];
    if (use_dut) n += vif_out.kvips_axis_hits[rule];
    return n;
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (sb.n_mismatch != 0)
      `uvm_error("AXIS_TB", $sformatf("%0d scoreboard mismatches", sb.n_mismatch))
    if (sb.enable && (sb.n_match < min_matches))
      `uvm_error("AXIS_TB", $sformatf("only %0d packets matched, expected at least %0d", sb.n_match, min_matches))
  endfunction
endclass

//------------------------------------------------------------------------------
// Traffic
//------------------------------------------------------------------------------
class axis_smoke_test extends axis_base_test;
  `uvm_component_utils(axis_smoke_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 20; endfunction
  virtual task body(uvm_phase phase);
    axis_pkts_seq s = axis_pkts_seq::type_id::create("smoke");
    for (int i = 1; i <= 20; i++) s.add(i);
    run_seq(s);
  endtask
endclass

class axis_random_test extends axis_base_test;
  `uvm_component_utils(axis_random_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 300; endfunction
  virtual function void post_build_cfg();
    m_cfg.max_gap = 2;
    s_cfg.ready_pct = 70;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("random");
    s.n_pkts = 300;
    s.max_len = 80;
    s.pos_pct = 10;
    run_seq(s);
  endtask
endclass

// TREADY high on 30% of cycles: long stalls, S1 hold checks busy.
class axis_backpressure_test extends axis_base_test;
  `uvm_component_utils(axis_backpressure_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 120; endfunction
  virtual function void post_build_cfg();
    s_cfg.ready_pct = 30;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("bp");
    s.n_pkts = 120;
    s.max_len = 40;
    run_seq(s);
    if (smon().n_beats == 0) `uvm_error("AXIS_TB", "no transfers seen")
  endtask
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (sdrv().n_beats != smon().n_beats)
      `uvm_error("AXIS_TB", $sformatf("slave counted %0d transfers, monitor %0d", sdrv().n_beats, smon().n_beats))
  endfunction
endclass

// TREADY rises 1 to 6 cycles after TVALID, one transfer at a time.
class axis_ready_delay_test extends axis_base_test;
  `uvm_component_utils(axis_ready_delay_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 80; endfunction
  virtual function void post_build_cfg();
    s_cfg.min_ready_delay = 1;
    s_cfg.max_ready_delay = 6;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("rdly");
    s.n_pkts = 80;
    s.max_len = 24;
    run_seq(s);
  endtask
endclass

// Idle cycles between transfers, from the cfg and from the item.
class axis_gap_test extends axis_base_test;
  `uvm_component_utils(axis_gap_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 100; endfunction
  virtual function void post_build_cfg();
    m_cfg.min_gap = 0;
    m_cfg.max_gap = 5;
    m_cfg.coverage_enable = 1'b1;
    s_cfg.coverage_enable = 1'b1;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("gaps");
    s.n_pkts = 100;
    s.max_len = 32;
    s.max_gap = 3;
    run_seq(s);
    if (smon().cov.hits_of("valid_gap", "4_7") == 0)
      `uvm_error("AXIS_TB", "no transfer gap of 4 to 7 cycles was seen")
  endtask
endclass

// Up to four packets on different TID/TDEST share the wire.
class axis_interleave_test extends axis_base_test;
  `uvm_component_utils(axis_interleave_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 200; endfunction
  virtual function void post_build_cfg();
    m_cfg.interleave_depth = 4;
    s_cfg.ready_pct = 80;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("ilv");
    s.n_pkts = 200;
    s.min_len = 8;
    s.max_len = 48;
    run_seq(s);
    wait_drained();
    if (smon().n_interleaved == 0) `uvm_error("AXIS_TB", "no packet was interleaved")
    else `uvm_info("AXIS_TB", $sformatf("%0d packets interleaved", smon().n_interleaved), UVM_LOW)
  endtask
endclass

// Null bytes (TKEEP low) inside packets.
class axis_null_bytes_test extends axis_base_test;
  `uvm_component_utils(axis_null_bytes_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 100; endfunction
  virtual function void post_build_cfg();
    m_cfg.null_pct = 30;
    s_cfg.coverage_enable = 1'b1;
    s_cfg.ready_pct = 75;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("nulls");
    s.n_pkts = 100;
    s.max_len = 40;
    run_seq(s);
    if (smon().cov.hits_of("null_bytes", "some") == 0) `uvm_error("AXIS_TB", "no null bytes on the wire")
  endtask
endclass

// Position bytes (TKEEP high, TSTRB low).
class axis_pos_bytes_test extends axis_base_test;
  `uvm_component_utils(axis_pos_bytes_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 100; endfunction
  virtual function void post_build_cfg();
    s_cfg.coverage_enable = 1'b1;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("pos");
    s.n_pkts = 100;
    s.max_len = 40;
    s.pos_pct = 30;
    run_seq(s);
    if (smon().cov.hits_of("pos_bytes", "some") == 0) `uvm_error("AXIS_TB", "no position bytes on the wire")
  endtask
endclass

// Per-transfer TUSER, checked transfer by transfer by the scoreboard.
class axis_tuser_test extends axis_base_test;
  `uvm_component_utils(axis_tuser_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 60; endfunction
  virtual function void post_build_cfg();
    s_cfg.coverage_enable = 1'b1;
    m_cfg.null_pct = 10;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("tuser");
    s.n_pkts = 60;
    s.max_len = 64;
    s.rand_user = 1'b1;
    run_seq(s);
    if (smon().cov.hits_of("tuser", "nonzero") == 0) `uvm_error("AXIS_TB", "TUSER never non-zero")
  endtask
endclass

// Long packets (up to 256 bytes = 64+ transfers).
class axis_long_pkt_test extends axis_base_test;
  `uvm_component_utils(axis_long_pkt_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 12; endfunction
  virtual function void post_build_cfg();
    s_cfg.coverage_enable = 1'b1;
    s_cfg.ready_pct = 85;
  endfunction
  virtual task body(uvm_phase phase);
    axis_pkts_seq s = axis_pkts_seq::type_id::create("long");
    for (int i = 0; i < 12; i++) s.add(240 + 8 * i, i % 4);
    s.rand_user = 1'b1;
    run_seq(s);
    if (smon().cov.hits_of("pkt_beats", "65_plus") == 0) `uvm_error("AXIS_TB", "no packet of 65+ transfers")
  endtask
endclass

// Short packets with no gaps and TREADY always high: one transfer per cycle.
class axis_throughput_test extends axis_base_test;
  `uvm_component_utils(axis_throughput_test)
  longint unsigned t0, t1;
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 200; endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("tput");
    longint unsigned beats0;
    s.n_pkts = 200;
    s.min_len = 1;
    s.max_len = 16;
    s.max_id = 0;
    s.max_dest = 0;
    beats0 = smon().n_beats;
    t0 = $time;
    run_seq(s);
    wait_drained();
    t1 = $time;
    begin
      longint unsigned beats, cycles;
      beats = smon().n_beats - beats0;
      cycles = (t1 - t0) / 10;
      `uvm_info("AXIS_TB", $sformatf("throughput: %0d transfers in %0d cycles", beats, cycles), UVM_LOW)
      // A packet costs one cycle to fetch from the sequencer; allow that.
      if (cycles > beats + 2 * s.n_pkts + 20)
        `uvm_error("AXIS_TB", $sformatf("throughput too low: %0d transfers in %0d cycles", beats, cycles))
    end
  endtask
endclass

// Reset in the middle of traffic: the master aborts, the monitor drops open
// packets, and traffic after the reset is checked as normal.
class axis_reset_test extends axis_base_test;
  `uvm_component_utils(axis_reset_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 40; endfunction
  virtual function void post_build_cfg();
    s_cfg.ready_pct = 60;
    s_cfg.coverage_enable = 1'b1;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("before");
    s.n_pkts = 60;
    s.min_len = 16;
    s.max_len = 64;
    fork
      s.start(env.get_master_sequencer(0));
      begin
        repeat (300) @(posedge vif_in.aclk);
        tb_ctrl::reset_req = 1'b1;
        @(negedge vif_in.areset_n);
        // Packets inside the path (FIFO, open packets) are gone.
        sb.flush();
        @(posedge vif_in.areset_n);
      end
    join
    begin
      rand_seq_t a = rand_seq_t::type_id::create("after");
      a.n_pkts = 40;
      a.max_len = 32;
      run_seq(a);
    end
    if (mdrv().n_abort == 0) `uvm_error("AXIS_TB", "no packet was aborted by the reset")
    if (smon().n_dropped == 0) `uvm_error("AXIS_TB", "the monitor dropped no open packet at reset")
  endtask
endclass

// Callback hooks: the master callback tags the first byte of each packet,
// the slave callback holds TREADY low on every third cycle, and the monitor
// callback counts packets.
class axis_tag_cb extends axi4_stream_master_cb#(DATA_W, ID_W, DEST_W, USER_W);
  int unsigned pre, post;
  function new(string name = "axis_tag_cb"); super.new(name); endfunction
  virtual function void pre_send(uvm_component drv, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr);
    tr.data[0] = 8'hA5;
    pre++;
  endfunction
  virtual function void post_send(uvm_component drv, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr);
    post++;
  endfunction
endclass

class axis_hold_cb extends axi4_stream_slave_cb#(DATA_W, ID_W, DEST_W, USER_W);
  int unsigned calls, held;
  function new(string name = "axis_hold_cb"); super.new(name); endfunction
  virtual function bit hold_ready(uvm_component drv);
    calls++;
    if ((calls % 3) == 0) begin
      held++;
      return 1'b1;
    end
    return 1'b0;
  endfunction
endclass

class axis_count_cb extends axi4_stream_monitor_cb#(DATA_W, ID_W, DEST_W, USER_W);
  int unsigned n, n_tag;
  function new(string name = "axis_count_cb"); super.new(name); endfunction
  virtual function void observed(uvm_component mon, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr);
    n++;
    if (tr.data[0] == 8'hA5) n_tag++;
  endfunction
endclass

class axis_callback_test extends axis_base_test;
  `uvm_component_utils(axis_callback_test)
  axis_tag_cb   tcb;
  axis_hold_cb  hcb;
  axis_count_cb ccb;
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 30; endfunction
  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    tcb = new("tcb");
    hcb = new("hcb");
    ccb = new("ccb");
    uvm_callbacks#(mdrv_t, axi4_stream_master_cb#(DATA_W, ID_W, DEST_W, USER_W))::add(mdrv(), tcb);
    uvm_callbacks#(sdrv_t, axi4_stream_slave_cb#(DATA_W, ID_W, DEST_W, USER_W))::add(sdrv(), hcb);
    uvm_callbacks#(mon_t, axi4_stream_monitor_cb#(DATA_W, ID_W, DEST_W, USER_W))::add(smon(), ccb);
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("cb");
    s.n_pkts = 30;
    s.max_len = 20;
    run_seq(s);
  endtask
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if ((tcb.pre != 30) || (tcb.post != 30))
      `uvm_error("AXIS_TB", $sformatf("master callbacks pre=%0d post=%0d, expected 30/30", tcb.pre, tcb.post))
    if ((ccb.n != 30) || (ccb.n_tag != 30))
      `uvm_error("AXIS_TB", $sformatf("monitor callback saw %0d packets (%0d tagged), expected 30/30", ccb.n, ccb.n_tag))
    if (hcb.held == 0) `uvm_error("AXIS_TB", "slave callback never held TREADY")
  endfunction
endclass

// Coverage closure: every bin of the slave-side monitor.
class axis_coverage_test extends axis_base_test;
  `uvm_component_utils(axis_coverage_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 400; endfunction
  virtual function void post_build_cfg();
    m_cfg.coverage_enable = 1'b1;
    s_cfg.coverage_enable = 1'b1;
  endfunction
  function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    smon().cov.goal = 100.0;
    if (use_dut) mmon().cov.goal = 100.0;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s;
    axis_pkts_seq d;
    // Phase 1: fast, packed, every stream and length.
    s = rand_seq_t::type_id::create("cov_fast");
    s.n_pkts = 150;
    s.max_len = 80;
    s.pos_pct = 10;
    run_seq(s);
    // Phase 2: sparse bytes, gaps, stalls.
    m_cfg.null_pct = 25;
    m_cfg.max_gap = 9;
    s_cfg.ready_pct = 35;
    s = rand_seq_t::type_id::create("cov_slow");
    s.n_pkts = 120;
    s.max_len = 40;
    s.max_id = 6;
    s.max_dest = 6;
    run_seq(s);
    // Phase 3: long stalls (delayed TREADY).
    m_cfg.null_pct = 0;
    m_cfg.max_gap = 0;
    s_cfg.ready_pct = 100;
    s_cfg.min_ready_delay = 0;
    s_cfg.max_ready_delay = 10;
    s = rand_seq_t::type_id::create("cov_stall");
    s.n_pkts = 40;
    s.max_len = 16;
    run_seq(s);
    // Phase 4: interleaved streams and long packets.
    s_cfg.max_ready_delay = 0;
    s_cfg.ready_pct = 90;
    m_cfg.interleave_depth = 4;
    s = rand_seq_t::type_id::create("cov_ilv");
    s.n_pkts = 80;
    s.min_len = 8;
    s.max_len = 32;
    run_seq(s);
    wait_drained();
    m_cfg.interleave_depth = 1;
    d = axis_pkts_seq::type_id::create("cov_long");
    for (int i = 0; i < 4; i++) d.add(260 + i);
    run_seq(d);
    // Phase 5: every last-transfer size, back to back.
    d = axis_pkts_seq::type_id::create("cov_sizes");
    for (int i = 1; i <= 2 * BYTES; i++) d.add(i);
    run_seq(d);
    // Phase 6: a gap of exactly one cycle in multi-beat packets.  The random
    // phases hit this bin only on some seeds, so it is directed.
    m_cfg.min_gap = 1;
    m_cfg.max_gap = 1;
    d = axis_pkts_seq::type_id::create("cov_gap1");
    for (int i = 0; i < 4; i++) d.add(3 * BYTES);
    run_seq(d);
    m_cfg.min_gap = 0;
    m_cfg.max_gap = 0;
  endtask
endclass

//------------------------------------------------------------------------------
// Negative tests: one deliberate violation each; the test passes only if the
// matching assertion fires and no other does.  Back-to-back top only.
//------------------------------------------------------------------------------
class axis_neg_base_test extends axis_base_test;
  `uvm_component_utils(axis_neg_base_test)
  int unsigned        rule;
  axi4_stream_fault_e fault = AXIS_FAULT_NONE;
  bit                 x_fault;  // needs 4-state simulation
  bit                 needs_reset_pulse;
  int unsigned        null_pct;

  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 0; endfunction

  function bit not_applicable();
`ifdef VERILATOR
    return x_fault;
`else
    return 1'b0;
`endif
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif_in.kvips_axis_expect_rule = rule;
    sb.enable = 1'b0;
  endfunction

  virtual function void post_build_cfg();
    m_cfg.handshake_timeout = 2000;
    m_cfg.null_pct = null_pct;
    // A 2-state simulator turns X into 0; that would break other rules.
    if (!not_applicable()) begin
      if (axi4_stream_fault_is_master(fault)) m_cfg.fault = fault;
      else s_cfg.fault = fault;
    end
    // Payload faults need a stalled transfer.
    s_cfg.min_ready_delay = 2;
    s_cfg.max_ready_delay = 4;
  endfunction

  virtual task body(uvm_phase phase);
    rand_seq_t s;
    if (use_dut) begin
      `uvm_info("AXIS_NEG", "negative tests need the back-to-back top; skipped here", UVM_LOW)
      return;
    end
    s = rand_seq_t::type_id::create("neg");
    s.n_pkts = 12;
    s.min_len = 5;
    s.max_len = 30;
    fork
      s.start(env.get_master_sequencer(0));
      if (needs_reset_pulse) begin
        repeat (30) @(posedge vif_in.aclk);
        pulse_reset();
      end
    join
  endtask

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (use_dut) return;
    if (not_applicable()) begin
      `uvm_info("AXIS_NEG", $sformatf("S%0d checks X/Z values; Verilator is 2-state, so this fault cannot be seen here. Run on a 4-state simulator.", rule), UVM_LOW)
      return;
    end
    if (vif_in.kvips_axis_hits[rule] == 0)
      `uvm_error("AXIS_NEG", $sformatf("fault %s did not trip assertion S%0d", fault.name(), rule))
    else
      `uvm_info("AXIS_NEG", $sformatf("fault %s tripped S%0d %0d time(s), as expected", fault.name(), rule,
                                      vif_in.kvips_axis_hits[rule]), UVM_LOW)
    foreach (vif_in.kvips_axis_hits[i])
      if ((i != rule) && (vif_in.kvips_axis_hits[i] != 0))
        `uvm_error("AXIS_NEG", $sformatf("fault %s also tripped S%0d", fault.name(), i))
  endfunction
endclass

`define AXIS_NEG_TEST(NAME, RULE, FAULT, XF, RST, NULLP) \
  class NAME extends axis_neg_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); \
      super.new(name, parent); \
      rule = RULE; fault = FAULT; x_fault = XF; needs_reset_pulse = RST; null_pct = NULLP; \
    endfunction \
  endclass

`AXIS_NEG_TEST(axis_neg_s1_data_change_test,    1, AXIS_FAULT_DATA_CHANGE,    0, 0, 0)
`AXIS_NEG_TEST(axis_neg_s1_valid_drop_test,     1, AXIS_FAULT_VALID_DROP,     0, 0, 0)
`AXIS_NEG_TEST(axis_neg_s2_valid_in_reset_test, 2, AXIS_FAULT_VALID_IN_RESET, 0, 1, 0)
`AXIS_NEG_TEST(axis_neg_s3_x_ready_test,        3, AXIS_FAULT_X_READY,        1, 0, 0)
`AXIS_NEG_TEST(axis_neg_s4_x_data_test,         4, AXIS_FAULT_X_DATA,         1, 0, 0)
`AXIS_NEG_TEST(axis_neg_s5_strb_no_keep_test,   5, AXIS_FAULT_STRB_NO_KEEP,   0, 0, 30)

// S6: arm a 4-transfer limit, then send longer packets.
class axis_neg_s6_max_pkt_test extends axis_neg_base_test;
  `uvm_component_utils(axis_neg_s6_max_pkt_test)
  function new(string name, uvm_component parent); super.new(name, parent); rule = 6; endfunction
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif_in.kvips_axis_max_pkt = 4;
  endfunction
endclass

// S7: arm the continuous-aligned profile, then send null bytes mid-packet.
class axis_neg_s7_contig_keep_test extends axis_neg_base_test;
  `uvm_component_utils(axis_neg_s7_contig_keep_test)
  function new(string name, uvm_component parent); super.new(name, parent); rule = 7; null_pct = 30; endfunction
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif_in.kvips_axis_contig_keep = 1'b1;
  endfunction
endclass

// The profile checks stay quiet on traffic that meets them.
class axis_profile_pass_test extends axis_base_test;
  `uvm_component_utils(axis_profile_pass_test)
  function new(string name, uvm_component parent); super.new(name, parent); min_matches = 60; endfunction
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    vif_in.kvips_axis_max_pkt = 8;
    vif_in.kvips_axis_contig_keep = 1'b1;
    vif_out.kvips_axis_max_pkt = 8;
    vif_out.kvips_axis_contig_keep = 1'b1;
  endfunction
  virtual task body(uvm_phase phase);
    rand_seq_t s = rand_seq_t::type_id::create("profile");
    s.n_pkts = 60;
    s.max_len = 8 * BYTES;
    s.max_id = 0;
    s.max_dest = 0;
    run_seq(s);
  endtask
endclass
