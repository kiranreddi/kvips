//------------------------------------------------------------------------------
// AXI4-Stream monitor
//------------------------------------------------------------------------------
// Collects transfers into packets per TID/TDEST (streams may interleave) and
// publishes each packet on TLAST, or each transfer when cfg.has_tlast = 0.
// Null bytes are dropped; position bytes are kept and flagged.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_MONITOR_SVH
`define KVIPS_AXI4_STREAM_MONITOR_SVH

class axi4_stream_monitor #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_component;

  localparam int    BYTES = DATA_W / 8;
  localparam string RID   = "AXIS_MON";

  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;
  typedef virtual axi4_stream_if #(DATA_W, ID_W, DEST_W, USER_W) vif_t;
  typedef axi4_stream_monitor#(DATA_W, ID_W, DEST_W, USER_W) this_t;
  typedef axi4_stream_monitor_cb#(DATA_W, ID_W, DEST_W, USER_W) cb_t;

  axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg;
  vif_t vif;
  uvm_analysis_port #(item_t) ap;
  kvips_cov_pkg::kvips_cov_model cov;

  item_t       open_pkts[int unsigned];
  int unsigned last_key;
  bit          have_last_key;
  longint unsigned cyc, last_hs;
  int unsigned stall, gap;

  longint unsigned n_pkts, n_beats, n_dropped, n_interleaved;

  `uvm_component_param_utils(axi4_stream_monitor#(DATA_W, ID_W, DEST_W, USER_W))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
    ap = new("ap", this);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    vif = cfg.vif;
    cfg.apply_plusargs();
    cov = kvips_cov_pkg::kvips_cov_model::type_id::create({get_parent().get_name(), "_axis_cov"});
    cov.configure();
    build_cov();
  endfunction

  function void build_cov();
    string waits[$];
    string ids[$];
    waits = '{"0", "1", "2_3", "4_7", "8_plus"};
    ids   = '{"0", "1", "2", "3", "other"};
    cov.add_bins("pkt_beats", '{"1", "2_4", "5_16", "17_64", "65_plus"});
    for (int n = 1; n <= BYTES; n++) cov.add_bin("last_bytes", $sformatf("%0d", n));
    cov.add_bins("null_bytes", '{"none", "some"});
    cov.add_bins("pos_bytes", '{"none", "some"});
    cov.add_bins("tid", ids);
    cov.add_bins("tdest", ids);
    cov.add_bins("tuser", '{"zero", "nonzero"});
    cov.add_bins("ready_stall", waits);
    cov.add_bins("valid_gap", waits);
    cov.add_bins("back_to_back", '{"yes"});
    cov.add_bins("interleave", '{"no", "yes"});
    cov.add_cp("reset_mid_packet", 0);
    cov.add_bins("reset_mid_packet", '{"yes"});
  endfunction

  function int unsigned key_of(logic [ID_W-1:0] id, logic [DEST_W-1:0] dest);
    return (int'(id) << DEST_W) | int'(dest);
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
        if (open_pkts.num() != 0) begin
          n_dropped += open_pkts.num();
          if (cfg.coverage_enable) cov.hit("reset_mid_packet", "yes");
          open_pkts.delete();
        end
        have_last_key = 1'b0;
        stall = 0;
        gap = 0;
        continue;
      end
      sample();
    end
  endtask

  function void sample();
    item_t p;
    int unsigned k;
    if (vif.tvalid !== 1'b1) begin
      gap++;
      return;
    end
    if (vif.tready !== 1'b1) begin
      stall++;
      return;
    end
    k = key_of(vif.tid, vif.tdest);
    if (!open_pkts.exists(k)) begin
      p = item_t::type_id::create("axis_mon_pkt");
      p.id = vif.tid;
      p.dest = vif.tdest;
      p.data = new[0];
      p.pos = new[0];
      p.user = new[0];
      p.start_t = $time;
      open_pkts[k] = p;
    end
    p = open_pkts[k];
    // Interleaving: a transfer for this stream while another stream's packet
    // is open.
    if (open_pkts.num() > 1) begin
      foreach (open_pkts[o]) open_pkts[o].interleaved = 1'b1;
    end
    for (int b = 0; b < BYTES; b++) begin
      if (vif.tkeep[b] !== 1'b1) continue;
      p.data = new[p.data.size() + 1](p.data);
      p.pos  = new[p.pos.size() + 1](p.pos);
      p.data[p.data.size() - 1] = vif.tdata[b*8 +: 8];
      p.pos[p.pos.size() - 1]   = (vif.tstrb[b] !== 1'b1);
    end
    p.keep.push_back(vif.tkeep);
    p.strb.push_back(vif.tstrb);
    p.user = new[p.user.size() + 1](p.user);
    p.user[p.user.size() - 1] = vif.tuser;
    p.beats++;
    p.stalls += stall;
    if (stall > p.max_stall) p.max_stall = stall;
    if ((p.beats > 1) && (gap > p.max_gap)) p.max_gap = gap;
    if (cfg.coverage_enable && (last_hs + 1 == cyc)) cov.hit("back_to_back", "yes");
    last_hs = cyc;
    stall = 0;
    gap = 0;
    n_beats++;
    if ((vif.tlast === 1'b1) || !cfg.has_tlast) begin
      p.end_t = $time;
      open_pkts.delete(k);
      publish(p);
    end
  endfunction

  function void publish(item_t p);
    n_pkts++;
    if (p.interleaved) n_interleaved++;
    if (cfg.coverage_enable) sample_cov(p);
    `uvm_do_callbacks(this_t, cb_t, observed(this, p))
    if (cfg.trace_enable) `uvm_info(RID, {"packet ", p.convert2string()}, UVM_LOW)
    ap.write(p);
  endfunction

  function string beats_bin(int unsigned n);
    if (n == 1) return "1";
    if (n <= 4) return "2_4";
    if (n <= 16) return "5_16";
    if (n <= 64) return "17_64";
    return "65_plus";
  endfunction

  function string small_bin(int unsigned v);
    if (v <= 3) return $sformatf("%0d", v);
    return "other";
  endfunction

  function void sample_cov(item_t p);
    bit has_null, has_pos, has_user;
    logic [BYTES-1:0] lk;
    has_null = 1'b0;
    has_pos = 1'b0;
    has_user = 1'b0;
    foreach (p.keep[i]) if (p.keep[i] != '1 && (i != p.keep.size() - 1)) has_null = 1'b1;
    lk = p.keep[p.keep.size() - 1];
    // A last transfer that is not low-aligned also has null bytes.
    if ((lk & (lk + 1'b1)) != '0) has_null = 1'b1;
    foreach (p.pos[i]) if (p.pos[i]) has_pos = 1'b1;
    foreach (p.user[i]) if (p.user[i] != '0) has_user = 1'b1;
    cov.hit("pkt_beats", beats_bin(p.beats));
    if ($countones(lk) != 0) cov.hit("last_bytes", $sformatf("%0d", $countones(lk)));
    cov.hit("null_bytes", has_null ? "some" : "none");
    cov.hit("pos_bytes", has_pos ? "some" : "none");
    cov.hit("tid", small_bin(p.id));
    cov.hit("tdest", small_bin(p.dest));
    cov.hit("tuser", has_user ? "nonzero" : "zero");
    cov.hit("ready_stall", kvips_cov_pkg::kvips_cov_wait_bin(p.max_stall));
    if (p.beats > 1) cov.hit("valid_gap", kvips_cov_pkg::kvips_cov_wait_bin(p.max_gap));
    cov.hit("interleave", p.interleaved ? "yes" : "no");
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if (!cfg.monitor_enable) return;
    `uvm_info(RID, $sformatf("AXI4-Stream summary: packets=%0d transfers=%0d interleaved=%0d dropped_by_reset=%0d open_at_end=%0d",
                             n_pkts, n_beats, n_interleaved, n_dropped, open_pkts.num()), UVM_LOW)
    if (cfg.coverage_enable) cov.report_check(RID);
  endfunction

endclass

`endif // KVIPS_AXI4_STREAM_MONITOR_SVH
