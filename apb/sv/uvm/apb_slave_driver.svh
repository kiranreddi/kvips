//------------------------------------------------------------------------------
// APB Slave Driver (Responder + optional memory model)
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_SLAVE_DRIVER_SVH
`define KVIPS_APB_SLAVE_DRIVER_SVH

class apb_slave_driver #(
  int ADDR_W = 32,
  int DATA_W = 32,
  int NSEL   = 1
) extends uvm_component;

  localparam int STRB_W = (DATA_W/8);
  localparam string RID = "APB_SDRV";

  typedef virtual apb_if #(ADDR_W, DATA_W, NSEL) apb_vif_t;
  apb_cfg#(ADDR_W, DATA_W, NSEL) cfg;
  apb_vif_t vif;

`ifdef VERILATOR
  `define APB_S_CB vif
  `define APB_S_EVT @(posedge vif.PCLK)
`else
  `define APB_S_CB vif.cb_s
  `define APB_S_EVT @(vif.cb_s)
`endif

  // Simple word-addressed backing store.
  logic [DATA_W-1:0] mem[longint unsigned];

  typedef struct packed {
    logic [ADDR_W-1:0] addr;
    bit                write;
    logic [DATA_W-1:0] wdata;
    logic [STRB_W-1:0] strb;
    logic [2:0]        prot;
    bit                slv_err;
    logic [`KVIPS_APB_USER_W-1:0] auser;
    logic [`KVIPS_APB_USER_W-1:0] wuser;
  } req_t;

  // APB5: PWUSER stored with each word and returned as PRUSER on reads.
  logic [`KVIPS_APB_USER_W-1:0] umem[longint unsigned];

  req_t pending;
  bit   have_pending;
  int unsigned wait_left;
  bit          completed_last;  // the response went out on the previous edge

  typedef apb_slave_driver#(ADDR_W, DATA_W, NSEL) this_t;
  typedef apb_slave_cb#(ADDR_W, DATA_W) cb_t;
  typedef apb_item#(ADDR_W, DATA_W) item_t;

  `uvm_component_param_utils(apb_slave_driver#(ADDR_W, DATA_W, NSEL))
  `uvm_register_cb(this_t, cb_t)

  // Callback view of the pending request.
  function automatic item_t pending_item();
    item_t t = item_t::type_id::create("apb_slv_req");
    t.addr = pending.addr; t.write = pending.write; t.wdata = pending.wdata;
    t.strb = pending.strb; t.prot = pending.prot; t.slverr = pending.slv_err;
    t.auser = pending.auser; t.wuser = pending.wuser; t.buser = cfg.default_buser;
    t.wait_cycles = wait_left;
    return t;
  endfunction

  function bit have_cbs();
    uvm_callback_iter#(this_t, cb_t) it = new(this);
    return (it.first() != null);
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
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
  endfunction

  function automatic longint unsigned word_idx(logic [ADDR_W-1:0] addr);
    return longint'(addr) / longint'(STRB_W);
  endfunction

  function automatic logic [DATA_W-1:0] apply_strb(
    logic [DATA_W-1:0] old_d,
    logic [DATA_W-1:0] new_d,
    logic [STRB_W-1:0] strb
  );
    logic [DATA_W-1:0] out;
    out = old_d;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      if (strb[b]) out[8*b +: 8] = new_d[8*b +: 8];
    end
    return out;
  endfunction

  function automatic bit addr_in_err_range(logic [ADDR_W-1:0] a);
    if (!cfg.slverr_enable) return 0;
    if (a < cfg.slverr_start) return 0;
    if (a > cfg.slverr_end)   return 0;
    return 1;
  endfunction

  function automatic bit should_slverr(logic [ADDR_W-1:0] a);
    int unsigned roll;
    if (!addr_in_err_range(a)) return 0;
    if (cfg.slverr_pct == 0) return 0;
    if (cfg.slverr_pct >= 100) return 1;
    roll = $urandom_range(0, 99);
    return (roll < cfg.slverr_pct);
  endfunction

  task automatic drive_idle();
    vif.PREADY  <= 1'b1;
    vif.PSLVERR <= 1'b0;
    vif.PRDATA  <= '0;
    vif.PRUSER  <= '0;
    vif.PBUSER  <= '0;
  endtask

  task automatic wait_reset_release();
    drive_idle();
    have_pending = 0;
    wait_left = 0;
    while (vif.PRESETn !== 1'b1) `APB_S_EVT;
    `APB_S_EVT;
  endtask

  task automatic capture_setup();
    pending.addr  = `APB_S_CB.PADDR;
    pending.write = (`APB_S_CB.PWRITE === 1'b1);
    pending.wdata = `APB_S_CB.PWDATA;
    pending.prot  = `APB_S_CB.PPROT;
    pending.strb  = cfg.is_apb4() ? `APB_S_CB.PSTRB : '1;
    pending.slv_err = should_slverr(`APB_S_CB.PADDR);
    pending.auser = cfg.is_apb5() ? `APB_S_CB.PAUSER : '0;
    pending.wuser = cfg.is_apb5() ? `APB_S_CB.PWUSER : '0;
    have_pending = 1;

    if (cfg.allow_wait_states && (cfg.max_wait_cycles != 0)) begin
      wait_left = cfg.min_wait_cycles;
      if (cfg.max_wait_cycles > cfg.min_wait_cycles) begin
        wait_left = $urandom_range(cfg.min_wait_cycles, cfg.max_wait_cycles);
      end
    end else begin
      wait_left = 0;
    end

    if (have_cbs()) begin
      item_t t = pending_item();
      `uvm_do_callbacks(this_t, cb_t, setup_seen(this, t))
      pending.slv_err = t.slverr;
      wait_left = t.wait_cycles;
    end
  endtask

  task automatic respond_access();
    longint unsigned wi;
    logic [DATA_W-1:0] old_d;
    logic [DATA_W-1:0] new_d;
    logic [`KVIPS_APB_USER_W-1:0] ru, bu;

    vif.PSLVERR <= pending.slv_err;

    wi = word_idx(pending.addr);
    old_d = mem.exists(wi) ? mem[wi] : '0;
    ru = umem.exists(wi) ? umem[wi] : '0;
    bu = cfg.default_buser;

    if (have_cbs()) begin
      item_t t = pending_item();
      t.rdata = old_d;
      t.ruser = ru;
      `uvm_do_callbacks(this_t, cb_t, pre_respond(this, t))
      pending.slv_err = t.slverr;
      vif.PSLVERR <= t.slverr;
      if (!pending.write) begin
        old_d = t.rdata;
        ru = t.ruser;
      end
      bu = t.buser;
    end

    if (cfg.is_apb5()) begin
      vif.PBUSER <= bu;
      vif.PRUSER <= pending.write ? '0 : ru;
      if (pending.write) umem[wi] = pending.wuser;
    end

    if (pending.write) begin
      // Model choice: even when PSLVERR is asserted, a slave may still have side
      // effects (e.g. register write partially commits). Keep a simple, robust
      // model by committing writes regardless of PSLVERR.
      if (cfg.is_apb4()) new_d = apply_strb(old_d, pending.wdata, pending.strb);
      else               new_d = pending.wdata;
      mem[wi] = new_d;
      vif.PRDATA <= '0;
    end else begin
      vif.PRDATA <= old_d;
    end
  endtask

  task run_phase(uvm_phase phase);
    wait_reset_release();

    forever begin
      bit done;
      `APB_S_EVT;
      done = 0;

      if (vif.PRESETn !== 1'b1) begin
        drive_idle();
        have_pending = 0;
        wait_left = 0;
        completed_last = 0;
        continue;
      end

      // Setup observed
      if ((|`APB_S_CB.PSEL) && (`APB_S_CB.PENABLE === 1'b0)) begin
        capture_setup();
        // Outputs driven here are seen in the first ACCESS cycle.  With no
        // wait states the response goes out now, so the transfer completes
        // in that first ACCESS cycle (zero wait states).  Otherwise PREADY
        // stays low for exactly wait_left ACCESS cycles.
        if (wait_left == 0) begin
          vif.PREADY <= 1'b1;
          respond_access();
          have_pending = 0;
          completed_last = 1;
        end else begin
          completed_last = 0;
          vif.PREADY  <= 1'b0;
          vif.PSLVERR <= 1'b0;
          vif.PRDATA  <= '0;
          wait_left--;
        end
        continue;
      end

      // Access phase
      if ((|`APB_S_CB.PSEL) && (`APB_S_CB.PENABLE === 1'b1)) begin
        if (!have_pending) begin
          if (completed_last) begin
            // The completion cycle the master samples: hold the response.
            completed_last = 0;
            continue;
          end
          // Defensive: ACCESS without a SETUP (a protocol error the SVA
          // reports); serve it so the master does not hang.
          capture_setup();
        end
        completed_last = 0;

        // Stall for wait_left cycles with PREADY low, then complete with PREADY high.
        if (wait_left > 0) begin
          vif.PREADY  <= 1'b0;
          vif.PSLVERR <= 1'b0;
          wait_left--;
        end else begin
          vif.PREADY <= 1'b1;
          respond_access();
          have_pending = 0;
          completed_last = 1;
        end
      end else begin
        completed_last = 0;
        // Idle: keep ready high, error low.
        vif.PREADY  <= 1'b1;
        vif.PSLVERR <= 1'b0;
      end
    end
  endtask

endclass

`undef APB_S_CB
`undef APB_S_EVT

`endif // KVIPS_APB_SLAVE_DRIVER_SVH
