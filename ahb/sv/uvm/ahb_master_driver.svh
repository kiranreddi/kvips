//------------------------------------------------------------------------------
// AHB Master Driver (pipelined, beat-oriented)
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_MASTER_DRIVER_SVH
`define KVIPS_AHB_MASTER_DRIVER_SVH

class ahb_master_driver #(
  int ADDR_W  = 32,
  int DATA_W  = 32,
  int HRESP_W = 2,
  bit HAS_HMASTLOCK = 1'b0
) extends uvm_driver #(ahb_item#(ADDR_W, DATA_W, HRESP_W));

  localparam string RID = "AHB_MDRV";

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

  typedef logic [ADDR_W-1:0] addr_t;

`ifdef VERILATOR
`define AHB_M_CB  vif
`define AHB_M_EVT posedge vif.HCLK
// The cycle model schedules raw-interface NBAs at the end of the active time slot;
// advance a small amount of simulation time so HREADY/HRESP/HRDATA are visible
// before the driver samples them.  Clocking-block simulators use the standard
// clocking precision step instead.
`define AHB_M_SETTLE #1ns
`else
`define AHB_M_CB  vif.cb_m
`define AHB_M_EVT vif.cb_m
`define AHB_M_SETTLE #1step
`endif

  ahb_item#(ADDR_W, DATA_W, HRESP_W) cur_item;

  int unsigned cur_beat;
  bit          fault_fired;
  bit          restore_seq;   // AHB_FAULT_TRANS_CHANGE_IN_WAIT: put SEQ back next cycle

  // Each configured fault fires once.
  function bit fault_now(ahb_fault_e f);
    if ((cfg.fault != f) || fault_fired) return 1'b0;
    fault_fired = 1'b1;
    `uvm_info(RID, $sformatf("injecting fault %s", f.name()), UVM_LOW)
    return 1'b1;
  endfunction
  int unsigned cur_beats;
  int unsigned incr_len_eff;

  typedef ahb_master_driver#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK) this_t;
  typedef ahb_master_cb#(ADDR_W, DATA_W, HRESP_W) cb_t;

  `uvm_component_param_utils(ahb_master_driver#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function int unsigned bytes_per_beat(ahb_size_e size);
    return (1 << size);
  endfunction

  function automatic void ensure_item_payload(ref ahb_item#(ADDR_W, DATA_W, HRESP_W) t);
    int unsigned beats;
    logic [DATA_W-1:0] old_wdata[];

    beats = t.beats;
    if (beats == 0) begin
      beats = (t.burst == AHB_BURST_INCR) ? ((t.len == 0) ? 1 : t.len) : t.burst_len(t.burst, t.len);
      if (beats == 0) beats = 1;
      t.beats = beats;
    end

    if (t.write) begin
      if (t.wdata.size() != beats) begin
        old_wdata = t.wdata;
        t.wdata = new[beats];
        for (int unsigned i = 0; i < beats; i++) begin
          if (i < old_wdata.size()) t.wdata[i] = old_wdata[i];
          else t.wdata[i] = '0;
        end
      end
    end else begin
      if (t.wdata.size() != 0) t.wdata = new[0];
    end
    if (t.rdata.size() != beats) t.rdata = new[beats];
    if (t.wait_cycles.size() != beats) t.wait_cycles = new[beats];
    if (t.resp.size() != beats) t.resp = new[beats];
  endfunction

  function logic [ADDR_W-1:0] next_addr(logic [ADDR_W-1:0] base, int unsigned beat, ahb_size_e size, ahb_burst_e burst);
    int unsigned bpb;
    int unsigned blen;
    int unsigned boundary;
    int unsigned base_i;
    logic [ADDR_W-1:0] region_base;
    logic [ADDR_W-1:0] offset;
    logic [ADDR_W-1:0] a;
    bpb = bytes_per_beat(size);
    base_i = int'(base);
    a = addr_t'(base_i + beat * bpb);

    case (burst)
      AHB_BURST_WRAP4, AHB_BURST_WRAP8, AHB_BURST_WRAP16: begin
        case (burst)
          AHB_BURST_WRAP4:  blen = 4;
          AHB_BURST_WRAP8:  blen = 8;
          default:          blen = 16;
        endcase
        boundary = blen * bpb;
        region_base = addr_t'(base_i & ~(boundary-1));
        offset = addr_t'((base_i + beat * bpb) & (boundary-1));
        a = region_base | offset;
      end
      default: begin end
    endcase
    return a;
  endfunction

  task check_item_legality(ahb_item#(ADDR_W, DATA_W, HRESP_W) t);
    if (!cfg.strict_legality_enable) return;
    if (!cfg.legal_transfer(t.addr, t.size, t.burst, t.beats)) begin
      `uvm_fatal(RID, $sformatf(
        "Illegal AHB transfer addr=0x%0h size=%0d burst=%0d beats=%0d (alignment/width/1KB rule)",
        t.addr, t.size, t.burst, t.beats))
    end
  endtask

  task drive_idle();
    vif.HSEL          <= 1'b1;
    vif.HTRANS        <= AHB_TRANS_IDLE;
    vif.HADDR         <= '0;
    vif.HWRITE        <= 1'b0;
    vif.HSIZE         <= AHB_SIZE_32;
    vif.HBURST        <= AHB_BURST_SINGLE;
    vif.HPROT         <= 4'h0;
    vif.HNONSEC       <= 1'b0;
    vif.HMASTER       <= '0;
    vif.HWDATA        <= '0;
    // Optional signals default inside the interface when disabled.
    if (HAS_HMASTLOCK) vif.HMASTLOCK <= 1'b0;
  endtask

  task apply_optional_idles();
    int unsigned gap;
    if (!cfg.insert_idles) return;
    gap = (cfg.idle_gap_max >= cfg.idle_gap_min) ? $urandom_range(cfg.idle_gap_min, cfg.idle_gap_max) : cfg.idle_gap_min;
    repeat (gap) begin
      @(`AHB_M_EVT);
      if (!vif.HRESETn) return;
      if (`AHB_M_CB.HREADY === 1'b1) drive_idle();
    end
  endtask

  task run_phase(uvm_phase phase);
    super.run_phase(phase);

    if (!uvm_config_db#(ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif

    drive_idle();

    // Wait for reset release
    @(posedge vif.HCLK);
    while (!vif.HRESETn) begin
      @(posedge vif.HCLK);
      drive_idle();
    end

    forever begin
      seq_item_port.get_next_item(cur_item);

      // Apply config defaults / legality
      cfg.apply_plusargs();
      if (!cfg.allow_bursts) cur_item.burst = AHB_BURST_SINGLE;
      if (!cfg.allow_wrap && (cur_item.burst inside {AHB_BURST_WRAP4,AHB_BURST_WRAP8,AHB_BURST_WRAP16})) cur_item.burst = AHB_BURST_INCR;

      incr_len_eff = cur_item.len;
      if (cur_item.burst == AHB_BURST_INCR) begin
        if (cfg.max_incr_len != 0) begin
          // A burst must not cross a 1 KB boundary, so the re-drawn length is
          // limited to what is left in the block at this address.
          int unsigned left_beats;
          left_beats = (1024 - (int'(cur_item.addr) & 10'h3ff)) / cfg.transfer_bytes(cur_item.size);
          incr_len_eff = $urandom_range(1, cfg.max_incr_len);
          if (incr_len_eff > left_beats) incr_len_eff = (left_beats == 0) ? 1 : left_beats;
        end
        cur_item.len = incr_len_eff;
      end

      `uvm_do_callbacks(this_t, cb_t, pre_send(this, cur_item))
      ensure_item_payload(cur_item);
      check_item_legality(cur_item);
      cur_beats = cur_item.beats;
      if ((cur_beats >= 4) && !(cur_item.burst inside {AHB_BURST_SINGLE, AHB_BURST_INCR}) &&
          fault_now(AHB_FAULT_BURST_TRUNCATE)) cur_beats = 2;
      cur_beat  = 0;
      cur_item.start_t = $time;

      apply_optional_idles();
      run_item();

      drive_idle();
      cur_item.end_t = $time;
      `uvm_do_callbacks(this_t, cb_t, post_send(this, cur_item))
      seq_item_port.item_done();
    end
  endtask

  // One item, beat by beat.  Timing: HREADY, HRESP and HRDATA are the values
  // sampled at the rising edge; outputs change just after it.  An address
  // phase on the bus is accepted at an edge with HREADY high and its data
  // phase completes at the next edge with HREADY high.  Two beats can be in
  // flight: one in its address phase and one in its data phase.
  task automatic run_item();
    bit          addr_valid, dph_valid, dph_write;
    int unsigned addr_beat, dph_beat, stall_cycles;
    bit          s_ready;
    logic [HRESP_W-1:0] s_resp;
    logic [DATA_W-1:0]  s_rdata;
    logic [ADDR_W-1:0]  a;

    addr_valid = 0;
    dph_valid  = 0;
    stall_cycles = 0;

    while ((cur_beat < cur_beats) || addr_valid || dph_valid) begin
      @(`AHB_M_EVT);
      s_ready = (`AHB_M_CB.HREADY === 1'b1);
      s_resp  = `AHB_M_CB.HRESP;
      s_rdata = `AHB_M_CB.HRDATA;
      `AHB_M_SETTLE;

      if (!vif.HRESETn) begin
        drive_idle();
        return;
      end

      if (restore_seq) begin
        vif.HTRANS <= AHB_TRANS_SEQ;
        restore_seq = 0;
      end

      if (!s_ready) begin
        // Wait state: address, control and write data stay on the bus.
        stall_cycles++;
        if (addr_valid && (addr_beat > 0) && (stall_cycles == 1) && fault_now(AHB_FAULT_TRANS_CHANGE_IN_WAIT)) begin
          vif.HTRANS <= AHB_TRANS_BUSY;
          restore_seq = 1;
        end
        if (dph_valid && dph_write && fault_now(AHB_FAULT_WDATA_CHANGE_IN_WAIT)) vif.HWDATA <= ~vif.HWDATA;
        if ((cfg.handshake_timeout_cycles != 0) && (stall_cycles > cfg.handshake_timeout_cycles)) begin
          `uvm_fatal(RID, $sformatf("Timeout waiting for HREADY (HREADYOUT=%b HSEL=%b HTRANS=%b)",
            vif.HREADYOUT, vif.HSEL, vif.HTRANS))
        end
        continue;
      end
      stall_cycles = 0;

      // The data phase in progress completes at this edge.
      if (dph_valid) begin
        if (dph_beat < cur_item.resp.size()) cur_item.resp[dph_beat] = s_resp;
        if (!dph_write && (dph_beat < cur_item.rdata.size())) cur_item.rdata[dph_beat] = s_rdata;
        dph_valid = 0;
      end

      // The address phase on the bus was accepted at this edge: its data
      // phase starts now.
      if (addr_valid) begin
        dph_valid = 1;
        dph_beat  = addr_beat;
        dph_write = cur_item.write;
        addr_valid = 0;
        if (dph_write && (dph_beat < cur_item.wdata.size())) vif.HWDATA <= cur_item.wdata[dph_beat];
      end

      // Next address phase.  BUSY is a legal non-transfer between burst
      // beats; it holds the burst without advancing the beat.
      if (cur_beat < cur_beats) begin
        if ((cur_beat > 0) && cfg.insert_busy && ($urandom_range(0, 99) < cfg.busy_pct)) begin
          vif.HTRANS <= AHB_TRANS_BUSY;
        end else if ((cur_beat > 0) && (cur_item.burst == AHB_BURST_INCR) && fault_now(AHB_FAULT_SEQ_AFTER_IDLE)) begin
          vif.HTRANS <= AHB_TRANS_IDLE;
        end else begin
          a = next_addr(cur_item.addr, cur_beat, cur_item.size, cur_item.burst);
          if ((cur_beat >= 2) && fault_now(AHB_FAULT_SEQ_ADDR_JUMP))
            a = next_addr(cur_item.addr, cur_beat - 1, cur_item.size, cur_item.burst);
          vif.HSEL    <= 1'b1;
          vif.HADDR   <= a;
          vif.HWRITE  <= cur_item.write;
          vif.HSIZE   <= cur_item.size;
          vif.HBURST  <= cur_item.burst;
          vif.HPROT   <= cur_item.prot;
          vif.HNONSEC <= cur_item.nonsec;
          vif.HMASTER <= cur_item.master_id;
          if (HAS_HMASTLOCK) vif.HMASTLOCK <= cur_item.lock;
          vif.HTRANS  <= (cur_beat == 0) ? AHB_TRANS_NONSEQ : AHB_TRANS_SEQ;
          if ((cur_beat > 0) && fault_now(AHB_FAULT_SEQ_CTRL_CHANGE)) vif.HPROT <= cur_item.prot ^ 4'h1;
          if (fault_now(AHB_FAULT_X_CTRL)) vif.HWRITE <= 1'bx;
          addr_valid = 1;
          addr_beat  = cur_beat;
          cur_beat++;
        end
      end else begin
        // No more beats: the address phase goes IDLE.  HWDATA stays for the
        // write data phase still in flight.
        vif.HTRANS <= AHB_TRANS_IDLE;
        if (HAS_HMASTLOCK) vif.HMASTLOCK <= 1'b0;
      end
    end
  endtask

endclass

`undef AHB_M_CB
`undef AHB_M_EVT
`undef AHB_M_SETTLE

`endif // KVIPS_AHB_MASTER_DRIVER_SVH
