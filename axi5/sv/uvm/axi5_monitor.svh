//------------------------------------------------------------------------------
// AXI5 Monitor
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_MONITOR_SVH
`define KVIPS_AXI5_MONITOR_SVH

class axi5_monitor #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_component;

  localparam string RID = "AXI5_MON";
  localparam int unsigned STRB_W = (DATA_W/8);

`ifdef VERILATOR
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) vif;
`else
  typedef virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) axi5_vif_t;
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  axi5_vif_t vif;
`endif

`ifdef VERILATOR
`define AXI5_MON_CB  vif
`define AXI5_MON_EVT posedge vif.aclk
`else
`define AXI5_MON_CB  vif.mon_cb
`define AXI5_MON_EVT vif.mon_cb
`endif

  uvm_analysis_port #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)) ap;

  // -------------------------
  // Optional performance statistics (lightweight)
  // -------------------------
  // Always-on summary counters (independent of cfg.stats_enable). These are used
  // for end-of-test reporting even when full stats are disabled.
  longint unsigned sum_aw_hs;
  longint unsigned sum_w_hs;
  longint unsigned sum_b_hs;
  longint unsigned sum_ar_hs;
  longint unsigned sum_r_hs;
  longint unsigned sum_r_last_hs;

  longint unsigned stat_cycles;
  longint unsigned stat_aw_hs;
  longint unsigned stat_w_hs;
  longint unsigned stat_b_hs;
  longint unsigned stat_ar_hs;
  longint unsigned stat_r_hs;
  longint unsigned stat_aw_stall;
  longint unsigned stat_w_stall;
  longint unsigned stat_b_stall;
  longint unsigned stat_ar_stall;
  longint unsigned stat_r_stall;
  int unsigned     stat_out_w;
  int unsigned     stat_out_r;
  int unsigned     stat_out_w_max;
  int unsigned     stat_out_r_max;

  // Latency (in cycles), keyed by ID; assumes per-ID in-order completion.
  longint unsigned wr_start_cycle[logic [ID_W-1:0]][$];
  longint unsigned rd_start_cycle[logic [ID_W-1:0]][$];
  longint unsigned wr_lat_min;
  longint unsigned wr_lat_max;
  longint unsigned wr_lat_sum;
  longint unsigned wr_lat_cnt;
  longint unsigned rd_lat_min;
  longint unsigned rd_lat_max;
  longint unsigned rd_lat_sum;
  longint unsigned rd_lat_cnt;

  // Write requests in AW order, waiting for their W data.
  axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) aw_q[$];

  // Atomics with read data, by AWID, until both B and the last R are seen
  // (A6.4.7).  The ID is unique in flight, so one entry per ID.
  class atomic_state;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr;
    int unsigned r_idx;
    int unsigned r_beats;
    bit          b_done;
    bit          r_done;
  endclass
  atomic_state atomic_open[logic [ID_W-1:0]];

  // Portable coverage (every simulator, Verilator included).
  kvips_cov_pkg::kvips_cov_model kcov;
  localparam int unsigned MAX_SIZE = $clog2(DATA_W/8);

  typedef axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) item_t;

  // Write transactions waiting for B response, keyed by BID (to allow B reordering).
  item_t wr_wait_b[logic [ID_W-1:0]][$];

  typedef struct {
    item_t        tr;
    int unsigned  beat_idx;
    int unsigned  beats;
  } rd_state_t;

  // Read transactions waiting for R data, keyed by RID (to allow R interleaving across IDs).
  rd_state_t rd_q[logic [ID_W-1:0]][$];

  // -------------------------
  // Optional functional coverage (portable subset)
  // -------------------------
`ifndef VERILATOR
  covergroup cov with function sample(
    bit          is_write,
    axi5_burst_e burst,
    int unsigned size,
    int unsigned len,
    bit          lock,
    axi5_resp_e  resp,
    logic [3:0]  qos,
    logic [2:0]  prot,
    logic [3:0]  cache,
    logic [3:0]  region,
    int unsigned strb_pop,
    bit          narrow
  );
    option.per_instance = 1;
    cp_is_write: coverpoint is_write;
    cp_burst:    coverpoint burst {
      bins fixed = {AXI5_BURST_FIXED};
      bins incr  = {AXI5_BURST_INCR};
      bins wrap  = {AXI5_BURST_WRAP};
    }
    cp_size:     coverpoint size { bins sizes[] = {[0:$clog2(DATA_W/8)]}; }
    cp_len:      coverpoint len  {
      bins len_1    = {0};    // 1 beat (AxLEN is beats-1)
      bins len_2    = {1};
      bins len_4    = {3};
      bins len_8    = {7};
      bins len_16   = {15};
      bins len_256  = {255};
      bins other    = default;
    }
    cp_lock:     coverpoint lock;
    cp_resp:     coverpoint resp {
      bins okay   = {AXI5_RESP_OKAY};
      bins exokay = {AXI5_RESP_EXOKAY};
      bins slverr = {AXI5_RESP_SLVERR};
      bins decerr = {AXI5_RESP_DECERR};
    }
    cp_qos:      coverpoint qos {
      bins qos0   = {0};
      bins qos1_3 = {[1:3]};
      bins qos4_11 = {[4:11]};
      bins qos12_14 = {[12:14]};
      bins qos15  = {15};
    }
    cp_prot:     coverpoint prot { bins vals[] = {[0:7]}; }
    cp_cache:    coverpoint cache {
      bins c0  = {4'h0};
      bins cF  = {4'hF};
      bins c_other = default;
    }
    cp_region:   coverpoint region {
      bins r0  = {0};
      bins r15 = {15};
      bins r_other = default;
    }
    cp_strb_pop: coverpoint strb_pop iff (is_write) {
      bins none   = {0};
      bins single = {1};
      bins full   = {STRB_W};
      bins some   = {[2:(STRB_W-1)]} iff (STRB_W > 2);
    }
    cp_narrow:   coverpoint narrow;

    cx_burst_size: cross cp_burst, cp_size;
    cx_write_resp: cross cp_is_write, cp_resp;
    cx_narrow_strb: cross cp_narrow, cp_strb_pop iff (is_write) {
      // A narrow transfer is defined by AxSIZE < $clog2(DATA_W/8). In that
      // case, asserting all byte-lanes (full strobe) is not meaningful/legal
      // for most AXI environments; ignore that cross bin so it doesn't become
      // an unreachable-hole magnet.
      ignore_bins narrow_full = binsof(cp_narrow) intersect {1} && binsof(cp_strb_pop.full);
    }
  endgroup
`endif

  typedef axi5_monitor#(ADDR_W, DATA_W, ID_W, USER_W) this_t;
  typedef axi5_monitor_cb#(ADDR_W, DATA_W, ID_W, USER_W) cb_t;

  `uvm_component_param_utils(axi5_monitor#(ADDR_W, DATA_W, ID_W, USER_W))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
    ap = new("ap", this);
`ifndef VERILATOR
    cov = new();
`endif
  endfunction

  function automatic void get_summary_counts(
    output longint unsigned aw_hs,
    output longint unsigned w_hs,
    output longint unsigned b_hs,
    output longint unsigned ar_hs,
    output longint unsigned r_hs,
    output longint unsigned r_last_hs
  );
    aw_hs     = sum_aw_hs;
    w_hs      = sum_w_hs;
    b_hs      = sum_b_hs;
    ar_hs     = sum_ar_hs;
    r_hs      = sum_r_hs;
    r_last_hs = sum_r_last_hs;
  endfunction

  function automatic void maybe_record(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr, string label);
`ifdef VERILATOR
    return;
`endif
    if (!cfg.tr_record_enable) return;
    void'(begin_tr(tr, cfg.tr_stream_name, label));
    tr.record();
    end_tr(tr);
  endfunction

  function string size_bin(int unsigned sz);
    return $sformatf("%0dB", 1 << sz);
  endfunction

  function string len_bin(int unsigned len);
    if (len == 0) return "1";
    if (len == 1) return "2";
    if (len <= 3) return "3_4";
    if (len <= 7) return "5_8";
    if (len <= 15) return "9_16";
    if (len <= 254) return "17_255";
    return "256";
  endfunction

  function string resp_bin(axi5_resp_e r);
    case (r)
      AXI5_RESP_OKAY:   return "okay";
      AXI5_RESP_EXOKAY: return "exokay";
      AXI5_RESP_SLVERR: return "slverr";
      default:          return "decerr";
    endcase
  endfunction

  function string burst_bin(axi5_burst_e b);
    case (b)
      AXI5_BURST_FIXED: return "fixed";
      AXI5_BURST_WRAP:  return "wrap";
      default:          return "incr";
    endcase
  endfunction

  function void build_kcov();
    string dirs[$];
    string bursts[$];
    string sizes[$];
    string resps[$];
    dirs   = '{"read", "write"};
    bursts = '{"fixed", "incr", "wrap"};
    resps  = '{"okay", "exokay", "slverr", "decerr"};
    for (int i = 0; i <= MAX_SIZE; i++) sizes.push_back(size_bin(i));
    kcov.add_bins("dir", dirs);
    kcov.add_bins("burst", bursts);
    kcov.add_bins("size", sizes);
    kcov.add_bins("len", '{"1", "2", "3_4", "5_8", "9_16", "17_255", "256"});
    kcov.add_bins("lock", '{"normal", "exclusive"});
    kcov.add_bins("resp", resps);
    kcov.add_cross("dir_x_resp", dirs, resps);
    kcov.add_cross("burst_x_size", bursts, sizes);
    kcov.add_bins("wstrb", '{"single", "partial", "full"});
    kcov.add_bins("narrow", '{"no", "yes"});
    kcov.add_range("prot", 8);
    kcov.add_bins("qos", '{"0", "1_3", "4_11", "12_14", "15"});
    kcov.add_bins("cache", '{"0", "F", "other"});
    kcov.add_bins("region", '{"0", "15", "other"});
    // AXI5 coverpoints, only for the features this link has.
    if (cfg.atomic_transactions) begin
      kcov.add_bins("atomic_kind", '{"store", "load", "swap", "compare"});
      kcov.add_bins("atomic_op", '{"add", "clr", "eor", "set", "smax", "smin", "umax", "umin"});
      kcov.add_bins("atomic_endian", '{"le", "be"});
      kcov.add_bins("atomic_kind_bytes", '{"store_1", "store_2", "store_4", "store_8",
                                           "load_1", "load_2", "load_4", "load_8",
                                           "swap_1", "swap_2", "swap_4", "swap_8",
                                           "compare_2", "compare_4", "compare_8", "compare_16", "compare_32"});
      kcov.add_bins("atomic_compare_half", '{"lower_incr", "upper_wrap"});
      kcov.add_bins("atomic_beats", '{"single", "multi"});
      kcov.add_bins("atomic_resp", '{"okay", "error"});
    end
    if (cfg.unique_id_support) kcov.add_bins("idunq", '{"write", "read", "atomic"});
    if (cfg.poison) kcov.add_bins("poison", '{"write_clean", "write_poisoned", "read_clean", "read_poisoned"});
    if (cfg.trace_signals) kcov.add_bins("trace", '{"write", "read"});
    if ((cfg.loop_w_width != 0) || (cfg.loop_r_width != 0)) kcov.add_bins("loop", '{"write_nonzero", "read_nonzero"});
    // Root is unreachable on a v1/v2 link: every request there is untranslated,
    // and no untranslated request may target Root (Table A13.14).
    if (cfg.rme_support)
      kcov.add_bins("pas", (cfg.untranslated inside {1, 2}) ? '{"secure", "non_secure", "realm"}
                                                           : '{"secure", "non_secure", "root", "realm"});
    if (cfg.mec_support) kcov.add_bins("mecid", '{"zero", "realm_nonzero"});
    if (cfg.nsaid_support) kcov.add_bins("nsaid", '{"zero", "ns_nonzero"});
    if (cfg.pbha_support) kcov.add_bins("pbha", '{"zero", "nonzero"});
    if (cfg.subsysid_width != 0) kcov.add_bins("subsysid", '{"zero", "nonzero", "max"});
    if (cfg.mpam_support != 0) kcov.add_bins("mpam", '{"partid_zero", "partid_nonzero", "pmg_0", "pmg_1"});
    if (cfg.untranslated != 0) begin
      if (cfg.untranslated >= 3) kcov.add_bins("mmu", '{"translated", "untranslated"});
      kcov.add_bins("secsid", cfg.rme_support ? '{"non_secure", "secure", "realm"} : '{"non_secure", "secure"});
      if (cfg.ssid_width != 0) kcov.add_bins("ssidv", '{"no", "yes"});
      if (cfg.mmuflow_present && (cfg.untranslated == 1)) kcov.add_bins("flow", '{"stall", "atst"});
      if (cfg.mmuflow_present && (cfg.untranslated >= 2)) kcov.add_bins("flow", '{"stall", "atst", "nostall", "pri"});
      if (cfg.mmuflow_present && (cfg.untranslated >= 2)) kcov.add_bins("transfault", '{"write", "read"});
    end
    if (cfg.busy_support) kcov.add_bins("busy", '{"b_0", "b_1", "b_2", "b_3", "r_0", "r_1", "r_2", "r_3"});
    if (cfg.qos_accept) kcov.add_bins("qos_accept", '{"aw_at_or_above", "aw_below", "ar_at_or_above", "ar_below"});
    if (cfg.parity_all) kcov.add_bins("parity_all", '{"write", "read"});
  endfunction

  function void sample_axi5_kcov(item_t t);
    string ops[8];
    ops = '{"add", "clr", "eor", "set", "smax", "smin", "umax", "umin"};
    if (cfg.atomic_transactions && t.is_atomic()) begin
      axi5_atomic_kind_e k;
      longint unsigned total;
      string kn;
      k = axi5_atop_kind(t.atop);
      total = axi5_atomic_out_bytes(int'(t.size), int'(t.len));
      case (k)
        AXI5_ATOMIC_STORE:   kn = "store";
        AXI5_ATOMIC_LOAD:    kn = "load";
        AXI5_ATOMIC_SWAP:    kn = "swap";
        default:             kn = "compare";
      endcase
      kcov.hit("atomic_kind", kn);
      kcov.hit("atomic_kind_bytes", $sformatf("%s_%0d", kn, total));
      if (k inside {AXI5_ATOMIC_STORE, AXI5_ATOMIC_LOAD}) begin
        kcov.hit("atomic_op", ops[t.atop[2:0]]);
        if (axi5_atop_is_arith(t.atop)) kcov.hit("atomic_endian", t.atop[3] ? "be" : "le");
      end
      if (k == AXI5_ATOMIC_COMPARE) kcov.hit("atomic_compare_half", (t.burst == AXI5_BURST_WRAP) ? "upper_wrap" : "lower_incr");
      kcov.hit("atomic_beats", (t.len == 0) ? "single" : "multi");
      kcov.hit("atomic_resp", (t.bresp inside {AXI5_RESP_OKAY, AXI5_RESP_EXOKAY}) ? "okay" : "error");
    end
    if (cfg.unique_id_support && t.idunq) kcov.hit("idunq", t.is_atomic() ? "atomic" : (t.is_write ? "write" : "read"));
    if (cfg.poison) begin
      bit any;
      any = 1'b0;
      foreach (t.poison[i]) if (t.poison[i] != '0) any = 1'b1;
      kcov.hit("poison", {t.is_write ? "write_" : "read_", any ? "poisoned" : "clean"});
    end
    if (cfg.trace_signals && t.trace) kcov.hit("trace", t.is_write ? "write" : "read");
    if (((cfg.loop_w_width != 0) || (cfg.loop_r_width != 0)) && (t.loop != '0))
      kcov.hit("loop", t.is_write ? "write_nonzero" : "read_nonzero");
    sample_ext_kcov(t);
    if (cfg.parity_all) kcov.hit("parity_all", t.is_write ? "write" : "read");
  endfunction

  // Coverage of the AXI5 extension attributes of one request.
  function void sample_ext_kcov(item_t t);
    axi5_pas_e pas;
    axi5_req_ext_t e;
    int unsigned mw;
    bit err;
    e = t.ext;
    pas = axi5_pas(t.prot, e.nse);
    if (cfg.rme_support)
      case (pas)
        AXI5_PAS_SECURE: kcov.hit("pas", "secure");
        AXI5_PAS_NS:     kcov.hit("pas", "non_secure");
        AXI5_PAS_ROOT:   kcov.hit("pas", "root");
        default:         kcov.hit("pas", "realm");
      endcase
    if (cfg.mec_support) kcov.hit("mecid", (e.mecid == '0) ? "zero" : "realm_nonzero");
    if (cfg.nsaid_support) kcov.hit("nsaid", (e.nsaid == '0) ? "zero" : "ns_nonzero");
    if (cfg.pbha_support) kcov.hit("pbha", (e.pbha == '0) ? "zero" : "nonzero");
    if (cfg.subsysid_width != 0)
      kcov.hit("subsysid", (e.subsysid == '0) ? "zero" :
                           ((e.subsysid == 8'((1 << cfg.subsysid_width) - 1)) ? "max" : "nonzero"));
    if (cfg.mpam_support != 0) begin
      // PARTID sits above MPAM_NS (1 bit) or MPAM_SP (2 bits); PMG is the top bit.
      mw = cfg.mpam_width();
      kcov.hit("mpam", ((e.mpam >> (cfg.rme_support ? 2 : 1)) & 15'((1 << cfg.mpam_support) - 1)) == '0 ?
                       "partid_zero" : "partid_nonzero");
      kcov.hit("mpam", e.mpam[mw-1] ? "pmg_1" : "pmg_0");
    end
    err = 1'b0;
    if (t.is_write) err = (t.bresp == AXI5_RESP_TRANSFAULT);
    else foreach (t.rresp[i]) if (t.rresp[i] == AXI5_RESP_TRANSFAULT) err = 1'b1;
    if (cfg.untranslated != 0) begin
      if (cfg.untranslated >= 3) kcov.hit("mmu", e.mmuvalid ? "untranslated" : "translated");
      if (cfg.req_untranslated(e)) begin
        case (e.mmusecsid)
          AXI5_SECSID_NS:     kcov.hit("secsid", "non_secure");
          AXI5_SECSID_SECURE: kcov.hit("secsid", "secure");
          AXI5_SECSID_REALM:  if (cfg.rme_support) kcov.hit("secsid", "realm");
          default: ;
        endcase
        if (cfg.ssid_width != 0) kcov.hit("ssidv", e.mmussidv ? "yes" : "no");
        if (cfg.mmuflow_present && (cfg.untranslated == 1)) kcov.hit("flow", e.mmuatst ? "atst" : "stall");
        if (cfg.mmuflow_present && (cfg.untranslated >= 2)) begin
          string fl[4];
          fl = '{"stall", "atst", "nostall", "pri"};
          kcov.hit("flow", fl[e.mmuflow]);
          if (err) kcov.hit("transfault", t.is_write ? "write" : "read");
        end
      end
    end
  endfunction

  // Hand a completed transaction to coverage, recording, callbacks and the port.
  function void publish(item_t t);
    if (cfg.coverage_enable) begin
      sample_kcov(t, t.is_write, t.is_write ? t.bresp : ((t.rresp.size() != 0) ? t.rresp[0] : AXI5_RESP_OKAY));
      sample_axi5_kcov(t);
    end
    maybe_record(t, t.is_write ? "axi5_write" : "axi5_read");
    `uvm_do_callbacks(this_t, cb_t, observed(this, t))
    ap.write(t);
    if (cfg.trace_enable) `uvm_info(RID, {t.is_write ? "MON write:\n" : "MON read:\n", t.sprint()}, UVM_LOW)
  endfunction

  function void sample_kcov(item_t t, bit is_write, axi5_resp_e r);
    string d;
    d = is_write ? "write" : "read";
    kcov.hit("dir", d);
    kcov.hit("burst", burst_bin(t.burst));
    kcov.hit("size", size_bin(int'(t.size)));
    kcov.hit("len", len_bin(int'(t.len)));
    kcov.hit("lock", t.lock ? "exclusive" : "normal");
    if (r inside {AXI5_RESP_OKAY, AXI5_RESP_EXOKAY, AXI5_RESP_SLVERR, AXI5_RESP_DECERR}) begin
      kcov.hit("resp", resp_bin(r));
      kcov.hit_cross("dir_x_resp", d, resp_bin(r));
    end
    kcov.hit_cross("burst_x_size", burst_bin(t.burst), size_bin(int'(t.size)));
    if (is_write && (t.strb.size() != 0) && ($countones(t.strb[0]) != 0))
      kcov.hit("wstrb", kvips_cov_pkg::kvips_cov_strb_bin($countones(t.strb[0]), STRB_W));
    kcov.hit("narrow", (int'(t.size) < MAX_SIZE) ? "yes" : "no");
    kcov.hit("prot", $sformatf("%0d", t.prot));
    if (t.qos == 0) kcov.hit("qos", "0");
    else if (t.qos <= 3) kcov.hit("qos", "1_3");
    else if (t.qos <= 11) kcov.hit("qos", "4_11");
    else if (t.qos <= 14) kcov.hit("qos", "12_14");
    else kcov.hit("qos", "15");
    kcov.hit("cache", (t.cache == 4'h0) ? "0" : ((t.cache == 4'hF) ? "F" : "other"));
    kcov.hit("region", (t.region == 4'h0) ? "0" : ((t.region == 4'hF) ? "15" : "other"));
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
    kcov = kvips_cov_pkg::kvips_cov_model::type_id::create({get_parent().get_name(), "_axi5_cov"});
    kcov.configure();
    build_kcov();

    sum_aw_hs = 0;
    sum_w_hs = 0;
    sum_b_hs = 0;
    sum_ar_hs = 0;
    sum_r_hs = 0;
    sum_r_last_hs = 0;

    stat_cycles = 0;
    stat_aw_hs = 0;
    stat_w_hs  = 0;
    stat_b_hs  = 0;
    stat_ar_hs = 0;
    stat_r_hs  = 0;
    stat_aw_stall = 0;
    stat_w_stall  = 0;
    stat_b_stall  = 0;
    stat_ar_stall = 0;
    stat_r_stall  = 0;
    stat_out_w = 0;
    stat_out_r = 0;
    stat_out_w_max = 0;
    stat_out_r_max = 0;
    wr_lat_min = '1;
    wr_lat_max = 0;
    wr_lat_sum = 0;
    wr_lat_cnt = 0;
    rd_lat_min = '1;
    rd_lat_max = 0;
    rd_lat_sum = 0;
    rd_lat_cnt = 0;

  endfunction

  task run_phase(uvm_phase phase);
    if (!cfg.monitor_enable) begin
      // Keep component alive but inactive.
      forever @(`AXI5_MON_EVT);
    end
    fork
      stats_loop();
      monitor_aw_w_b();
      monitor_ar_r();
    join
  endtask

  task automatic stats_loop();
    longint unsigned last_cycles;
    longint unsigned last_aw_hs;
    longint unsigned last_w_hs;
    longint unsigned last_b_hs;
    longint unsigned last_ar_hs;
    longint unsigned last_r_hs;
    longint unsigned last_aw_stall;
    longint unsigned last_w_stall;
    longint unsigned last_b_stall;
    longint unsigned last_ar_stall;
    longint unsigned last_r_stall;

    if (!cfg.stats_enable) begin
      // Keep thread alive but idle to avoid fork/join termination ordering surprises.
      forever @(`AXI5_MON_EVT);
    end
    while (vif.areset_n !== 1'b1) @(`AXI5_MON_EVT);

    last_cycles   = 0;
    last_aw_hs    = 0;
    last_w_hs     = 0;
    last_b_hs     = 0;
    last_ar_hs    = 0;
    last_r_hs     = 0;
    last_aw_stall = 0;
    last_w_stall  = 0;
    last_b_stall  = 0;
    last_ar_stall = 0;
    last_r_stall  = 0;

    forever begin
      @(`AXI5_MON_EVT);
      stat_cycles++;
      if (`AXI5_MON_CB.awvalid && !`AXI5_MON_CB.awready) stat_aw_stall++;
      if (`AXI5_MON_CB.wvalid  && !`AXI5_MON_CB.wready)  stat_w_stall++;
      if (`AXI5_MON_CB.bvalid  && !`AXI5_MON_CB.bready)  stat_b_stall++;
      if (`AXI5_MON_CB.arvalid && !`AXI5_MON_CB.arready) stat_ar_stall++;
      if (`AXI5_MON_CB.rvalid  && !`AXI5_MON_CB.rready)  stat_r_stall++;

      if (cfg.stats_window_cycles != 0) begin
        longint unsigned win_size;
        longint unsigned win_cycles;
        win_size = longint'(cfg.stats_window_cycles);
        if ((stat_cycles % win_size) == 0) begin
        win_cycles = stat_cycles - last_cycles;
        `uvm_info(RID,
          $sformatf("AXI5 STATS WINDOW cycles=%0d AW=%0d W=%0d B=%0d AR=%0d R=%0d | stalls AW=%0d W=%0d B=%0d AR=%0d R=%0d",
            win_cycles,
            (stat_aw_hs - last_aw_hs), (stat_w_hs - last_w_hs), (stat_b_hs - last_b_hs),
            (stat_ar_hs - last_ar_hs), (stat_r_hs - last_r_hs),
            (stat_aw_stall - last_aw_stall), (stat_w_stall - last_w_stall), (stat_b_stall - last_b_stall),
            (stat_ar_stall - last_ar_stall), (stat_r_stall - last_r_stall)),
          UVM_LOW)
        last_cycles   = stat_cycles;
        last_aw_hs    = stat_aw_hs;
        last_w_hs     = stat_w_hs;
        last_b_hs     = stat_b_hs;
        last_ar_hs    = stat_ar_hs;
        last_r_hs     = stat_r_hs;
        last_aw_stall = stat_aw_stall;
        last_w_stall  = stat_w_stall;
        last_b_stall  = stat_b_stall;
        last_ar_stall = stat_ar_stall;
        last_r_stall  = stat_r_stall;
        end
      end
    end
  endtask

  task automatic monitor_aw_w_b();
    item_t tr;
    int unsigned beat_idx;
    bit have_aw = 0;

    while (vif.areset_n !== 1'b1) @(`AXI5_MON_EVT);
    forever begin
      @(`AXI5_MON_EVT);

      if (vif.areset_n !== 1'b1) begin
        // Reset terminates any partially observed burst.  Do not let stale
        // AW/AR state associate post-reset traffic with pre-reset responses.
        aw_q.delete();
        foreach (wr_wait_b[id]) wr_wait_b[id].delete();
        wr_wait_b.delete();
        atomic_open.delete();
        have_aw = 1'b0;
        tr = null;
        continue;
      end

      if (`AXI5_MON_CB.awvalid && `AXI5_MON_CB.awready) begin
        item_t tmp;
        sum_aw_hs++;
        tmp = new("mon_wr");
        tmp.is_write = 1;
        tmp.id    = `AXI5_MON_CB.awid;
        tmp.addr  = `AXI5_MON_CB.awaddr;
        tmp.len   = `AXI5_MON_CB.awlen;
        tmp.size  = `AXI5_MON_CB.awsize;
        tmp.burst = axi5_burst_e'(`AXI5_MON_CB.awburst);
        tmp.lock  = `AXI5_MON_CB.awlock;
        tmp.cache  = `AXI5_MON_CB.awcache;
        tmp.prot   = `AXI5_MON_CB.awprot;
        tmp.qos    = `AXI5_MON_CB.awqos;
        tmp.region = `AXI5_MON_CB.awregion;
        tmp.user  = `AXI5_MON_CB.awuser;
        tmp.atop  = `AXI5_MON_CB.awatop;
        tmp.idunq = `AXI5_MON_CB.awidunq;
        tmp.trace = `AXI5_MON_CB.awtrace;
        tmp.loop  = `AXI5_MON_CB.awloop;
        tmp.ext   = axi5_req_ext_t'(`AXI5_MON_CB.aw_ext);
        if (cfg.coverage_enable && cfg.qos_accept)
          kcov.hit("qos_accept", (`AXI5_MON_CB.awqos >= `AXI5_MON_CB.vawqosaccept) ? "aw_at_or_above" : "aw_below");
        tmp.allocate_payload();
        aw_q.push_back(tmp);
        if (tmp.num_r_beats() != 0) begin
          atomic_state st;
          st = new();
          st.tr = tmp;
          st.r_idx = 0;
          st.r_beats = tmp.num_r_beats();
          st.b_done = 1'b0;
          st.r_done = 1'b0;
          atomic_open[tmp.id] = st;
        end
        if (cfg.stats_enable) begin
          stat_aw_hs++;
          wr_start_cycle[tmp.id].push_back(stat_cycles);
          stat_out_w++;
          if (stat_out_w > stat_out_w_max) stat_out_w_max = stat_out_w;
        end
      end

      if (!have_aw && (aw_q.size() != 0)) begin
        tr = aw_q.pop_front();
        have_aw = 1;
        beat_idx = 0;
      end

      if (have_aw && (tr != null) && (`AXI5_MON_CB.wvalid && `AXI5_MON_CB.wready)) begin
        sum_w_hs++;
        if (cfg.stats_enable) stat_w_hs++;
        if (beat_idx < tr.num_beats()) begin
          tr.data[beat_idx] = `AXI5_MON_CB.wdata;
          if (tr.strb.size() == tr.num_beats()) tr.strb[beat_idx] = `AXI5_MON_CB.wstrb;
          tr.poison[beat_idx] = `AXI5_MON_CB.wpoison;
        end
        beat_idx++;
        if (`AXI5_MON_CB.wlast) begin
          wr_wait_b[tr.id].push_back(tr);
          tr = null;
          have_aw = 0;
        end
      end

      if (`AXI5_MON_CB.bvalid && `AXI5_MON_CB.bready && cfg.coverage_enable && cfg.busy_support)
        kcov.hit("busy", $sformatf("b_%0d", `AXI5_MON_CB.bbusy));
      if (`AXI5_MON_CB.rvalid && `AXI5_MON_CB.rready && cfg.coverage_enable && cfg.busy_support)
        kcov.hit("busy", $sformatf("r_%0d", `AXI5_MON_CB.rbusy));
      if (`AXI5_MON_CB.bvalid && `AXI5_MON_CB.bready) begin
        logic [ID_W-1:0] bid;
        item_t trb;
        int unsigned spop;
        bit is_narrow;
        sum_b_hs++;
        bid = `AXI5_MON_CB.bid;
        if (cfg.stats_enable) begin
          longint unsigned start_c;
          longint unsigned lat;
          stat_b_hs++;
          if (stat_out_w != 0) stat_out_w--;
          if (wr_start_cycle.exists(bid) && (wr_start_cycle[bid].size() != 0)) begin
            start_c = wr_start_cycle[bid].pop_front();
            lat = (stat_cycles >= start_c) ? (stat_cycles - start_c) : 0;
            if (lat < wr_lat_min) wr_lat_min = lat;
            if (lat > wr_lat_max) wr_lat_max = lat;
            wr_lat_sum += lat;
            wr_lat_cnt++;
          end
        end
        if (wr_wait_b.exists(bid) && (wr_wait_b[bid].size() != 0)) begin
          trb = wr_wait_b[bid].pop_front();
          trb.bresp = axi5_resp_e'(`AXI5_MON_CB.bresp);
          trb.resp_idunq = `AXI5_MON_CB.bidunq;
          trb.resp_trace = `AXI5_MON_CB.btrace;
          trb.resp_loop  = `AXI5_MON_CB.bloop;
          trb.resp_busy  = `AXI5_MON_CB.bbusy;
`ifndef VERILATOR
          if (cfg.coverage_enable) begin
            spop = (trb.strb.size() != 0) ? $countones(trb.strb[0]) : STRB_W;
            is_narrow = (int'(trb.size) < $clog2(DATA_W/8));
            cov.sample(1'b1, trb.burst, int'(trb.size), int'(trb.len), trb.lock, trb.bresp,
              trb.qos, trb.prot, trb.cache, trb.region, spop, is_narrow);
          end
`endif
          // An atomic with read data is published once its R data is in too.
          if (atomic_open.exists(bid) && (atomic_open[bid].tr == trb)) begin
            atomic_open[bid].b_done = 1'b1;
            if (atomic_open[bid].r_done) begin
              void'(atomic_open.delete(bid));
              publish(trb);
            end
          end else begin
            publish(trb);
          end
        end else begin
          `uvm_warning(RID, $sformatf("Observed B (bid=0x%0h) with no matching outstanding write", bid))
        end
      end
    end
  endtask

  task automatic monitor_ar_r();
    while (vif.areset_n !== 1'b1) @(`AXI5_MON_EVT);
    forever begin
      @(`AXI5_MON_EVT);

      if (vif.areset_n !== 1'b1) begin
        foreach (rd_q[id]) rd_q[id].delete();
        rd_q.delete();
        continue;
      end

      if (`AXI5_MON_CB.arvalid && `AXI5_MON_CB.arready) begin
        rd_state_t st;
        sum_ar_hs++;
        st.tr = new("mon_rd");
        st.tr.is_write = 0;
        st.tr.id    = `AXI5_MON_CB.arid;
        st.tr.addr  = `AXI5_MON_CB.araddr;
        st.tr.len   = `AXI5_MON_CB.arlen;
        st.tr.size  = `AXI5_MON_CB.arsize;
        st.tr.burst = axi5_burst_e'(`AXI5_MON_CB.arburst);
        st.tr.lock  = `AXI5_MON_CB.arlock;
        st.tr.cache  = `AXI5_MON_CB.arcache;
        st.tr.prot   = `AXI5_MON_CB.arprot;
        st.tr.qos    = `AXI5_MON_CB.arqos;
        st.tr.region = `AXI5_MON_CB.arregion;
        st.tr.user  = `AXI5_MON_CB.aruser;
        st.tr.idunq = `AXI5_MON_CB.aridunq;
        st.tr.trace = `AXI5_MON_CB.artrace;
        st.tr.loop  = `AXI5_MON_CB.arloop;
        st.tr.ext   = axi5_req_ext_t'(`AXI5_MON_CB.ar_ext);
        if (cfg.coverage_enable && cfg.qos_accept)
          kcov.hit("qos_accept", (`AXI5_MON_CB.arqos >= `AXI5_MON_CB.varqosaccept) ? "ar_at_or_above" : "ar_below");
        st.tr.allocate_payload();
        st.beat_idx = 0;
        st.beats    = st.tr.num_beats();
        rd_q[st.tr.id].push_back(st);
        if (cfg.stats_enable) begin
          stat_ar_hs++;
          rd_start_cycle[st.tr.id].push_back(stat_cycles);
          stat_out_r++;
          if (stat_out_r > stat_out_r_max) stat_out_r_max = stat_out_r;
        end
      end

      if (`AXI5_MON_CB.rvalid && `AXI5_MON_CB.rready) begin
        logic [ID_W-1:0] rid;
        sum_r_hs++;
        rid = `AXI5_MON_CB.rid;
        if (cfg.stats_enable) stat_r_hs++;
        if (atomic_open.exists(rid) && !atomic_open[rid].r_done) begin
          atomic_state ast;
          ast = atomic_open[rid];
          if (ast.r_idx < ast.r_beats) begin
            ast.tr.atomic_rdata[ast.r_idx]   = `AXI5_MON_CB.rdata;
            ast.tr.atomic_rresp[ast.r_idx]   = axi5_resp_e'(`AXI5_MON_CB.rresp);
            ast.tr.atomic_rpoison[ast.r_idx] = `AXI5_MON_CB.rpoison;
          end else begin
            `uvm_error(RID, $sformatf("Atomic read beat overflow rid=0x%0h beats=%0d", rid, ast.r_beats))
          end
          ast.r_idx++;
          ast.tr.resp_idunq = `AXI5_MON_CB.ridunq;
          ast.tr.resp_trace = `AXI5_MON_CB.rtrace;
          ast.tr.resp_loop  = `AXI5_MON_CB.rloop;
          ast.tr.resp_busy  = `AXI5_MON_CB.rbusy;
          if (`AXI5_MON_CB.rlast) begin
            sum_r_last_hs++;
            ast.r_done = 1'b1;
            if (ast.b_done) begin
              void'(atomic_open.delete(rid));
              publish(ast.tr);
            end
          end
        end else if (!(rd_q.exists(rid)) || (rd_q[rid].size() == 0)) begin
          `uvm_warning(RID, $sformatf("Observed R (rid=0x%0h) with no matching outstanding read", rid))
        end else begin
          rd_state_t st;
          st = rd_q[rid][0];
          if (st.beat_idx >= st.beats) begin
            `uvm_error(RID, $sformatf("Read beat overflow rid=0x%0h beat_idx=%0d beats=%0d", rid, st.beat_idx, st.beats))
          end else begin
            st.tr.data[st.beat_idx]  = `AXI5_MON_CB.rdata;
            st.tr.rresp[st.beat_idx] = axi5_resp_e'(`AXI5_MON_CB.rresp);
            st.tr.poison[st.beat_idx] = `AXI5_MON_CB.rpoison;
          end
          st.tr.resp_idunq = `AXI5_MON_CB.ridunq;
          st.tr.resp_trace = `AXI5_MON_CB.rtrace;
          st.tr.resp_loop  = `AXI5_MON_CB.rloop;
          st.tr.resp_busy  = `AXI5_MON_CB.rbusy;
          st.beat_idx++;
          rd_q[rid][0] = st;

          if (`AXI5_MON_CB.rlast) begin
            sum_r_last_hs++;
            st = rd_q[rid].pop_front();
            if (cfg.stats_enable) begin
              longint unsigned start_c;
              longint unsigned lat;
              if (stat_out_r != 0) stat_out_r--;
              if (rd_start_cycle.exists(rid) && (rd_start_cycle[rid].size() != 0)) begin
                start_c = rd_start_cycle[rid].pop_front();
                lat = (stat_cycles >= start_c) ? (stat_cycles - start_c) : 0;
                if (lat < rd_lat_min) rd_lat_min = lat;
                if (lat > rd_lat_max) rd_lat_max = lat;
                rd_lat_sum += lat;
                rd_lat_cnt++;
              end
            end
`ifndef VERILATOR
          if (cfg.coverage_enable) begin
            axi5_resp_e resp0;
            int unsigned spop;
            bit is_narrow;
            resp0 = (st.tr.rresp.size() != 0) ? st.tr.rresp[0] : AXI5_RESP_OKAY;
            spop = STRB_W;
            is_narrow = (int'(st.tr.size) < $clog2(DATA_W/8));
            cov.sample(1'b0, st.tr.burst, int'(st.tr.size), int'(st.tr.len), st.tr.lock, resp0,
              st.tr.qos, st.tr.prot, st.tr.cache, st.tr.region, spop, is_narrow);
          end
`endif
          publish(st.tr);
        end
      end
      end
    end
  endtask

  function automatic longint unsigned safe_mean(longint unsigned sum, longint unsigned cnt);
    if (cnt == 0) return 0;
    return (sum / cnt);
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if (cfg.coverage_enable && cfg.monitor_enable) kcov.report_check(RID);
    if (!cfg.stats_enable) return;
    `uvm_info(RID,
      $sformatf("AXI5 STATS cycles=%0d AW=%0d W=%0d B=%0d AR=%0d R=%0d | stalls AW=%0d W=%0d B=%0d AR=%0d R=%0d | out_max W=%0d R=%0d | lat_w(min/mean/max)=%0d/%0d/%0d (n=%0d) lat_r(min/mean/max)=%0d/%0d/%0d (n=%0d)",
        stat_cycles, stat_aw_hs, stat_w_hs, stat_b_hs, stat_ar_hs, stat_r_hs,
        stat_aw_stall, stat_w_stall, stat_b_stall, stat_ar_stall, stat_r_stall,
        stat_out_w_max, stat_out_r_max,
        (wr_lat_cnt==0)?0:wr_lat_min, safe_mean(wr_lat_sum, wr_lat_cnt), wr_lat_max, wr_lat_cnt,
        (rd_lat_cnt==0)?0:rd_lat_min, safe_mean(rd_lat_sum, rd_lat_cnt), rd_lat_max, rd_lat_cnt),
      UVM_LOW)
  endfunction

endclass

`undef AXI5_MON_CB
`undef AXI5_MON_EVT

`endif // KVIPS_AXI5_MONITOR_SVH
