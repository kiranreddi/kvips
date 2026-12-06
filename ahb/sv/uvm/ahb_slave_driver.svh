//------------------------------------------------------------------------------
// AHB Slave Driver (single-slave responder + memory model)
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_SLAVE_DRIVER_SVH
`define KVIPS_AHB_SLAVE_DRIVER_SVH

class ahb_slave_driver #(
  int ADDR_W  = 32,
  int DATA_W  = 32,
  int HRESP_W = 2,
  bit HAS_HMASTLOCK = 1'b0
) extends uvm_component;

  localparam string RID = "AHB_SDRV";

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

  typedef logic [HRESP_W-1:0] hresp_t;

`ifdef VERILATOR
`define AHB_S_CB  vif
`define AHB_S_EVT posedge vif.HCLK
`else
`define AHB_S_CB  vif.cb_s
`define AHB_S_EVT vif.cb_s
`endif

  // Simple byte-addressed memory model
  byte unsigned mem[longint unsigned];

  // Pipeline tracking for data phase
  typedef struct packed {
    bit                valid;
    bit                write;
    logic [ADDR_W-1:0] addr;
    ahb_size_e         size;
    ahb_burst_e        burst;
    logic [3:0]        prot;
    bit                nonsec;
    bit                lock;
    ahb_resp_e         resp_kind;
  } ctrl_t;

  ctrl_t ctrl_data;   // transfer in its data phase (when valid)

  int unsigned stall_rem; // wait states still to insert for the data phase
  bit          err_first; // first cycle of a two-cycle non-OKAY response is on the bus
  bit          fault_fired;
  bit          idle_wait;  // AHB_FAULT_IDLE_WAIT: HREADYOUT goes back high next cycle

  // Each configured fault fires once.
  function bit fault_now(ahb_fault_e f);
    if ((cfg.fault != f) || fault_fired) return 1'b0;
    fault_fired = 1'b1;
    `uvm_info(RID, $sformatf("injecting fault %s", f.name()), UVM_LOW)
    return 1'b1;
  endfunction

  typedef ahb_slave_driver#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK) this_t;
  typedef ahb_slave_cb#(ADDR_W, DATA_W, HRESP_W) cb_t;

  `uvm_component_param_utils(ahb_slave_driver#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))
  `uvm_register_cb(this_t, cb_t)

  // Let callbacks change the response and wait states of an accepted beat.
  function void call_beat_cbs(ref ctrl_t c, ref int unsigned stall);
    uvm_callback_iter#(this_t, cb_t) it = new(this);
    ahb_item#(ADDR_W, DATA_W, HRESP_W) t;
    ahb_resp_e r;
    int unsigned w;
    if (it.first() == null) return;
    t = ahb_item#(ADDR_W, DATA_W, HRESP_W)::type_id::create("ahb_slv_beat");
    t.write = c.write; t.addr = c.addr; t.size = c.size; t.burst = c.burst;
    t.prot = c.prot; t.nonsec = c.nonsec; t.lock = c.lock; t.len = 1;
    t.post_randomize();
    r = c.resp_kind;
    w = stall;
    `uvm_do_callbacks(this_t, cb_t, beat_seen(this, t, r, w))
    if ((cfg.mode == AHB_MODE_LITE) && (r inside {AHB_RESP_RETRY, AHB_RESP_SPLIT})) r = AHB_RESP_ERROR;
    c.resp_kind = r;
    stall = w;
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function int unsigned data_bus_bytes();
    return (DATA_W/8);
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
    c.resp_kind = AHB_RESP_OKAY;
    return c;
  endfunction

  function int unsigned size_bytes(ahb_size_e size);
    return (1 << size);
  endfunction

  function int unsigned data_lane(logic [ADDR_W-1:0] addr, int unsigned byte_offset);
    int unsigned lane;
    lane = int'(addr) % data_bus_bytes();
    if (cfg.endian == AHB_ENDIAN_BIG)
      return (data_bus_bytes() - 1) - (lane + byte_offset);
    return lane + byte_offset;
  endfunction

  function void write_bytes(logic [ADDR_W-1:0] addr, ahb_size_e size, logic [DATA_W-1:0] wdata);
    int unsigned sb = size_bytes(size);
    int unsigned lane = int'(addr) % data_bus_bytes();
    for (int unsigned i = 0; i < sb; i++) begin
      int unsigned byte_lane;
      if ((lane + i) < data_bus_bytes()) begin
        byte_lane = data_lane(addr, i);
        mem[longint'(addr) + longint'(i)] = wdata[(8*byte_lane) +: 8];
      end
    end
  endfunction

  function logic [DATA_W-1:0] read_bytes(logic [ADDR_W-1:0] addr, ahb_size_e size);
    logic [DATA_W-1:0] r;
    int unsigned sb = size_bytes(size);
    int unsigned lane = int'(addr) % data_bus_bytes();
    r = '0;
    for (int unsigned i = 0; i < sb; i++) begin
      int unsigned byte_lane;
      if ((lane + i) < data_bus_bytes()) begin
        byte_lane = data_lane(addr, i);
        if (mem.exists(longint'(addr) + longint'(i)))
          r[(8*byte_lane) +: 8] = mem[longint'(addr) + longint'(i)];
        else
          r[(8*byte_lane) +: 8] = 8'h00;
      end
    end
    return r;
  endfunction

  function logic [HRESP_W-1:0] resp_okay();
    if (HRESP_W == 1) return hresp_t'(1'b0);
    return hresp_t'(2'b00);
  endfunction

  function logic [HRESP_W-1:0] resp_error();
    if (HRESP_W == 1) return hresp_t'(1'b1);
    return hresp_t'(2'b01);
  endfunction

  function logic [HRESP_W-1:0] resp_signal(ahb_resp_e r);
    if (HRESP_W == 1) return hresp_t'((r == AHB_RESP_OKAY) ? 1'b0 : 1'b1);
    case (r)
      AHB_RESP_RETRY: return hresp_t'(2'b10);
      AHB_RESP_SPLIT: return hresp_t'(2'b11);
      AHB_RESP_ERROR: return hresp_t'(2'b01);
      default:        return hresp_t'(2'b00);
    endcase
  endfunction

  function ahb_resp_e choose_response(
    logic [ADDR_W-1:0] addr,
    bit                nonsec,
    logic [3:0]        prot,
    bit                write
  );
    int unsigned r;
    if (!cfg.access_allowed(addr, nonsec, prot, write)) return AHB_RESP_ERROR;
    if ((cfg.mode == AHB_MODE_LITE) && (HRESP_W == 2) && fault_now(AHB_FAULT_RETRY_IN_LITE)) return AHB_RESP_RETRY;
    if (cfg.force_resp_enable) begin
      if ((cfg.mode == AHB_MODE_LITE) && (cfg.force_resp inside {AHB_RESP_RETRY, AHB_RESP_SPLIT}))
        return AHB_RESP_ERROR;
      return cfg.force_resp;
    end
    if (cfg.addr_in_error_range(addr)) return AHB_RESP_ERROR;
    if (cfg.mode == AHB_MODE_FULL && cfg.allow_retry_split) begin
      r = $urandom_range(0, 99);
      if (r < cfg.split_pct) return AHB_RESP_SPLIT;
      if (r < (cfg.split_pct + cfg.retry_pct)) return AHB_RESP_RETRY;
    end
    return AHB_RESP_OKAY;
  endfunction

  function ctrl_t sample_ctrl();
    ctrl_t c;
    c.valid = ((`AHB_S_CB.HSEL === 1'b1) && (`AHB_S_CB.HTRANS[1] === 1'b1) && (`AHB_S_CB.HREADY === 1'b1));
    c.write = `AHB_S_CB.HWRITE;
    c.addr  = `AHB_S_CB.HADDR;
    c.size  = ahb_size_e'(`AHB_S_CB.HSIZE);
    c.burst = ahb_burst_e'(`AHB_S_CB.HBURST);
    c.prot  = `AHB_S_CB.HPROT;
    c.nonsec = `AHB_S_CB.HNONSEC;
    c.lock  = `AHB_S_CB.HMASTLOCK;
    c.resp_kind = c.valid ? choose_response(c.addr, c.nonsec, c.prot, c.write) : AHB_RESP_OKAY;
    return c;
  endfunction

  task run_phase(uvm_phase phase);
    super.run_phase(phase);

    if (!uvm_config_db#(ahb_cfg#(ADDR_W, DATA_W, HRESP_W, HAS_HMASTLOCK))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif

    // Defaults
    ctrl_data = clear_ctrl();
    stall_rem = 0;
    err_first = 0;
    drive_ready_okay();

    @(posedge vif.HCLK);
    while (!vif.HRESETn) begin
      @(posedge vif.HCLK);
      drive_ready_okay();
      ctrl_data = clear_ctrl();
      stall_rem = 0;
      err_first = 0;
    end

    // Timing: every decision uses the bus values sampled at the rising edge
    // (before this edge's updates), and every output is a nonblocking update
    // at that edge, so it is what the master samples at the next edge.  The
    // data phase of a transfer is the cycle after its address phase is
    // accepted; HREADYOUT low in that cycle inserts a wait state.
    forever begin
      bit ready;
      @(`AHB_S_EVT);

      if (!vif.HRESETn) begin
        ctrl_data = clear_ctrl();
        stall_rem = 0;
        err_first = 0;
        drive_ready_okay();
        continue;
      end

      ready = (`AHB_S_CB.HREADY === 1'b1);

      if (!ready) begin
        // The data phase (ours, or another slave's) is extended.
        if (idle_wait) begin
          idle_wait = 0;
          drive_ready_okay();
        end else if (ctrl_data.valid) begin
          if (err_first && fault_now(AHB_FAULT_ERR_FIRST_EXTEND)) begin
            // Fault: the first cycle repeats; the second cycle follows next.
          end else if (err_first) begin
            // Second cycle of the two-cycle response.
            err_first = 0;
            vif.HREADYOUT <= 1'b1;
            vif.HRESP     <= resp_signal(ctrl_data.resp_kind);
          end else if (stall_rem != 0) begin
            stall_rem--;
            if (stall_rem == 0) drive_final_response(ctrl_data);
          end
        end
        continue;
      end

      // HREADY high: the data phase in progress completes at this edge.
      if (ctrl_data.valid && ctrl_data.write && (ctrl_data.resp_kind == AHB_RESP_OKAY)) begin
        write_bytes(ctrl_data.addr, ctrl_data.size, `AHB_S_CB.HWDATA);
      end
      ctrl_data = clear_ctrl();

      // An address phase accepted at this edge starts its data phase now.
      ctrl_data = sample_ctrl();
      if (ctrl_data.valid) begin
        stall_rem = 0;
        if (cfg.allow_wait_states) begin
          stall_rem = (cfg.max_wait >= cfg.min_wait) ? $urandom_range(cfg.min_wait, cfg.max_wait) : cfg.min_wait;
        end
        call_beat_cbs(ctrl_data, stall_rem);
        if (stall_rem != 0) begin
          vif.HREADYOUT <= 1'b0;
          vif.HRESP     <= resp_okay();
          vif.HRDATA    <= '0;
        end else begin
          drive_final_response(ctrl_data);
        end
      end else begin
        drive_ready_okay();
        if (fault_now(AHB_FAULT_IDLE_WAIT)) begin
          vif.HREADYOUT <= 1'b0;
          idle_wait = 1;
        end
      end
    end
  endtask

  // Data-phase outputs once the wait states are over: OKAY completes in this
  // cycle; ERROR/RETRY/SPLIT starts the two-cycle response.
  task automatic drive_final_response(ctrl_t c);
    if (c.resp_kind == AHB_RESP_OKAY) begin
      vif.HREADYOUT <= 1'b1;
      vif.HRESP     <= resp_okay();
      vif.HRDATA    <= c.write ? '0 : read_bytes(c.addr, c.size);
    end else if (fault_now(AHB_FAULT_ERR_SINGLE_CYCLE)) begin
      vif.HREADYOUT <= 1'b1;
      vif.HRESP     <= resp_signal(c.resp_kind);
      vif.HRDATA    <= '0;
    end else begin
      vif.HREADYOUT <= 1'b0;
      vif.HRESP     <= resp_signal(c.resp_kind);
      vif.HRDATA    <= '0;
      err_first = 1'b1;
    end
  endtask

  task automatic drive_ready_okay();
    vif.HREADYOUT <= 1'b1;
    vif.HRESP     <= resp_okay();
    vif.HRDATA    <= '0;
  endtask

endclass

`undef AHB_S_CB
`undef AHB_S_EVT

`endif // KVIPS_AHB_SLAVE_DRIVER_SVH
