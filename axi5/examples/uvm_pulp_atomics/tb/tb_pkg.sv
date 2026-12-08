//------------------------------------------------------------------------------
// Tests for the KVIPS AXI5 VIP against pulp-platform/axi_riscv_atomics
//------------------------------------------------------------------------------
// Two environments, one per link:
//   env_up: KVIPS master on the adapter's upstream port.  Its monitor feeds
//           sb_up (the atomic reference model) and the response checker.
//   env_dn: KVIPS slave (memory, no atomic support) on the downstream port,
//           with its own monitor, channel checker and scoreboard sb_dn.
// Both interfaces carry the KVIPS AXI5 assertions.
//
// What the adapter supports (v0.8.3): AtomicSwap, and AtomicStore and
// AtomicLoad with little-endian operands, up to 8 bytes.  It answers SLVERR to
// AtomicCompare and to big-endian AtomicStore and AtomicLoad.  A6.4.8 lets a
// subordinate refuse atomics it does not support this way.
//
// Known deviation in the adapter: it carries out an atomic as an exclusive
// read and an exclusive write downstream, and passes the exclusive read's
// EXOKAY back on the atomic's R beat.  Table A3.31 (A3.3.2) permits EXOKAY only
// for an exclusive read, so KVIPS assertion A18 fires.  The tests count these
// beats instead of failing on them, and fail if any A18 hit is not one of them,
// or if the adapter stops doing it (then this waiver should go).
//
// Second known deviation: when it refuses an atomic, the adapter takes only
// the first W beat and then stalls the W channel, so a refused atomic of more
// than one beat (AtomicCompare of 16 or 32 bytes on this 64-bit bus) hangs the
// link.  A6.4.8 permits the error response, not the stall.  The tests keep
// AtomicCompare to one beat (compare_max_bytes = 8).
//
// Third known deviation: the adapter's downstream read for an atomic reuses
// the atomic's ID.  A6.4.4 lets a manager issue an AtomicStore while a read
// with the same ID is outstanding; the adapter then takes that read's data as
// the atomic's operand and ends the read early.  The KVIPS master in these
// tests keeps every atomic's ID free on both channels
// (atomic_id_both_channels = 1).
//
// Fourth known deviation: for an atomic it refuses, the adapter sends the
// SLVERR on R in the same cycle as the AW handshake and on B before the
// atomic's write data has arrived.  A6.4.9 requires B after the last write
// beat, and RVALID only after the AW handshake.  With the non-pipelined master
// the write data goes out with the request, so the sweep and mixed tests do
// not hit this; the pipelined test sends only atomics the adapter supports.
//------------------------------------------------------------------------------

package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi5_types_pkg::*;
  import axi5_uvm_pkg::*;

  localparam int ADDR_W = 32;
  localparam int DATA_W = 64;
  localparam int ID_W   = 4;
  localparam int USER_W = 1;

  typedef axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) item_t;

  class pulp_objtn_clear_catcher extends uvm_report_catcher;
    function new(string name = "pulp_objtn_clear_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      if (get_id() == "OBJTN_CLEAR") return CAUGHT;
      return THROW;
    endfunction
  endclass

  // Checks the adapter's answer to every atomic: OKAY for what it supports,
  // SLVERR on B and on every R beat for what it does not.
  class pulp_atomic_resp_checker extends uvm_subscriber #(item_t);
    `uvm_component_utils(pulp_atomic_resp_checker)
    int unsigned supported, rejected, wrong;
    int unsigned r_exokay;   // the known deviation, see the header
    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    static function bit adapter_supports(logic [5:0] atop);
      case (axi5_atop_kind(atop))
        AXI5_ATOMIC_SWAP:                   return 1'b1;
        AXI5_ATOMIC_STORE, AXI5_ATOMIC_LOAD: return !atop[3];
        default:                            return 1'b0;
      endcase
    endfunction

    function void write(item_t t);
      axi5_resp_e want;
      if (t == null || !t.is_write || !t.is_atomic()) return;
      if (t.reset_aborted || t.timeout_aborted) return;
      want = adapter_supports(t.atop) ? AXI5_RESP_OKAY : AXI5_RESP_SLVERR;
      if (want == AXI5_RESP_OKAY) supported++; else rejected++;
      if (t.bresp != want) begin
        wrong++;
        `uvm_error(get_type_name(), $sformatf("%s at 0x%0h: BRESP %s, expected %s",
                   axi5_atop_name(t.atop), t.addr, t.bresp.name(), want.name()))
      end
      if (t.atomic_rresp.size() != t.num_r_beats()) begin
        wrong++;
        `uvm_error(get_type_name(), $sformatf("%s at 0x%0h: %0d R beats, expected %0d",
                   axi5_atop_name(t.atop), t.addr, t.atomic_rresp.size(), t.num_r_beats()))
      end
      foreach (t.atomic_rresp[i]) if ((want == AXI5_RESP_OKAY) && (t.atomic_rresp[i] == AXI5_RESP_EXOKAY)) begin
        r_exokay++;
      end else if (t.atomic_rresp[i] != want) begin
        wrong++;
        `uvm_error(get_type_name(), $sformatf("%s at 0x%0h: RRESP[%0d] %s, expected %s",
                   axi5_atop_name(t.atop), t.addr, i, t.atomic_rresp[i].name(), want.name()))
      end
    endfunction

    function void report_phase(uvm_phase phase);
      `uvm_info(get_type_name(), $sformatf("atomics: %0d carried out, %0d refused, %0d wrong responses; %0d R beats with EXOKAY (known adapter deviation)",
                supported, rejected, wrong, r_exokay), UVM_NONE)
    endfunction
  endclass

  class pulp_base_test extends uvm_test;
    `uvm_component_utils(pulp_base_test)

  `ifdef VERILATOR
    virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) up_vif, dn_vif;
  `else
    typedef virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) vif_t;
    vif_t up_vif, dn_vif;
  `endif

    axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W) up_cfg, dn_cfg;
    axi5_env#(ADDR_W, DATA_W, ID_W, USER_W)     env_up, env_dn;
    axi5_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W) sb_up, sb_dn;
    pulp_atomic_resp_checker resp_chk;

    // Set by tests that must see both kinds of answer.
    bit expect_supported = 1'b1;
    bit expect_rejected  = 1'b0;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    function axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) mcfg(); return up_cfg.agent_cfgs[0]; endfunction
    function axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) scfg(); return dn_cfg.agent_cfgs[0]; endfunction

    virtual function void tune();
    endfunction

    function void build_phase(uvm_phase phase);
      axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m, s;
      super.build_phase(phase);
`ifdef VERILATOR
      uvm_root::get().set_report_id_action("OBJTN_CLEAR", UVM_NO_ACTION);
      begin
        pulp_objtn_clear_catcher c;
        c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
      if (!uvm_config_db#(virtual interface axi5_if #(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "up_vif", up_vif))
        `uvm_fatal(get_type_name(), "missing up_vif")
      if (!uvm_config_db#(virtual interface axi5_if #(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "dn_vif", dn_vif))
        `uvm_fatal(get_type_name(), "missing dn_vif")

      up_cfg = axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("up_cfg");
      dn_cfg = axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("dn_cfg");

      m = axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("m_cfg");
      m.set_role_master();
      m.vif = up_vif;
      m.monitor_enable = 1'b1;
      m.atomic_transactions = 1'b1;
      m.atomic_id_both_channels = 1'b1;   // third known deviation, see the header
      if ($test$plusargs("VIP_COV")) m.coverage_enable = 1'b1;
      if ($test$plusargs("VIP_TRACE")) m.trace_enable = 1'b1;
      up_cfg.add_agent_cfg(m);

      s = axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("s_cfg");
      s.set_role_slave();
      s.vif = dn_vif;
      s.monitor_enable = 1'b1;
      s.slave_mem_enable = 1'b1;
      s.slave_mem_bytes  = 256*1024;
      s.atomic_transactions = 1'b0;   // the adapter must never pass an atomic on
      dn_cfg.add_agent_cfg(s);

      tune();
      // The known EXOKAY deviation, upstream only: see the header.
      up_vif.kvips_axi5_expect_rule = 18;

      uvm_config_db#(axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "env_up", "cfg", up_cfg);
      uvm_config_db#(axi5_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "env_dn", "cfg", dn_cfg);
      env_up = axi5_env#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env_up", this);
      env_dn = axi5_env#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env_dn", this);
      sb_up = axi5_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("sb_up", this);
      sb_dn = axi5_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("sb_dn", this);
      resp_chk = pulp_atomic_resp_checker::type_id::create("resp_chk", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      env_up.ap.connect(sb_up.analysis_export);
      env_up.ap.connect(resp_chk.analysis_export);
      env_dn.ap.connect(sb_dn.analysis_export);
    endfunction

    function axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr();
      axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) q;
      q = env_up.get_master_sequencer(0);
      if (q == null) `uvm_fatal(get_type_name(), "no master sequencer")
      return q;
    endfunction

    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if (sb_up.sum_atomics == 0) `uvm_error(get_type_name(), "no atomic reached the scoreboard")
      if (sb_dn.sum_rd_txns == 0 || sb_dn.sum_wr_txns == 0)
        `uvm_error(get_type_name(), "the downstream link saw no reads or no writes")
      if (expect_supported && resp_chk.supported == 0) `uvm_error(get_type_name(), "no supported atomic was issued")
      if (expect_rejected && resp_chk.rejected == 0) `uvm_error(get_type_name(), "no unsupported atomic was issued")
      if (up_vif.kvips_axi5_hits[18] != resp_chk.r_exokay)
        `uvm_error(get_type_name(), $sformatf("A18 fired %0d times upstream but only %0d were atomic R beats with EXOKAY",
                   up_vif.kvips_axi5_hits[18], resp_chk.r_exokay))
      if (resp_chk.supported != 0 && resp_chk.r_exokay == 0)
        `uvm_error(get_type_name(), "the adapter no longer returns EXOKAY on atomic R beats: remove the A18 waiver")
    endfunction
  endclass

  // Every atomic kind, operation, byte order and size, each after a known
  // starting value and followed by a read-back.  The adapter carries out the
  // ones it supports; the read-back shows the refused ones left memory alone.
  class axi5_pulp_atomics_sweep_test extends pulp_base_test;
    `uvm_component_utils(axi5_pulp_atomics_sweep_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void tune(); expect_rejected = 1'b1; endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("sweep");
      q.compare_max_bytes = DATA_W / 8;   // second known deviation, see the header
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // Random supported atomics mixed with plain reads and writes.
  class axi5_pulp_atomics_random_test extends pulp_base_test;
    `uvm_component_utils(axi5_pulp_atomics_random_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("rand");
      q.num_ops = 600;
      q.span = 256;                   // small, so atomics hit bytes other traffic wrote
      q.allow_compare = 1'b0;
      q.allow_big_endian = 1'b0;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // Everything, refused kinds included, at random.
  class axi5_pulp_atomics_mixed_test extends pulp_base_test;
    `uvm_component_utils(axi5_pulp_atomics_mixed_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void tune(); expect_rejected = 1'b1; endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("rand");
      q.num_ops = 600;
      q.span = 256;
      q.compare_max_bytes = DATA_W / 8;   // second known deviation, see the header
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // Pipelined master, several IDs in flight, slow downstream memory that
  // reorders and interleaves its responses.  Supported atomics only (fourth
  // known deviation, see the header).
  class axi5_pulp_atomics_pipelined_test extends pulp_base_test;
    `uvm_component_utils(axi5_pulp_atomics_pipelined_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void tune();
      axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m, s;
      m = mcfg();
      s = scfg();
      m.master_pipelined = 1'b1;
      m.rw_order_mode = AXI5_RW_ORDER_RANGE_AWARE;
      m.max_outstanding_reads  = 8;
      m.max_outstanding_writes = 8;
      s.slave_reorder_b = 1'b1;
      s.slave_reorder_r = 1'b1;
      s.slave_interleave_r = 1'b1;
      s.slave_b_accum_cycles = 2;
      s.slave_r_accum_cycles = 2;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("rand");
      q.pipelined = 1'b1;
      q.num_ops = 600;
      q.span = 4096;    // pipelined: each request gets its own 32-byte slot
      q.id_max = 7;
      q.allow_compare = 1'b0;
      q.allow_big_endian = 1'b0;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

endpackage
