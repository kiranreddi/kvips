//------------------------------------------------------------------------------
// AXI5 Slave Driver (Reactive, with optional memory model)
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_SLAVE_DRIVER_SVH
`define KVIPS_AXI5_SLAVE_DRIVER_SVH

class axi5_slave_mem #(
  int ADDR_W = 32,
  int DATA_W = 64
) extends uvm_object;

  localparam int STRB_W = DATA_W/8;

  byte unsigned mem[];
  bit           valid[];
  // Poisoned 64-bit granules (A16.1), keyed by address / 8.
  bit           poisoned[longint unsigned];
  int unsigned  mem_bytes;
  longint unsigned mem_base;
  bit             mem_wrap;

  function new(
    string name = "axi5_slave_mem",
    int unsigned bytes = 64*1024,
    longint unsigned base = 0,
    bit wrap = 1'b0
  );
    super.new(name);
    mem_bytes = bytes;
    mem_base  = base;
    mem_wrap  = wrap;
    mem = new[mem_bytes];
    valid = new[mem_bytes];
    foreach (mem[i]) mem[i] = 8'h00;
    foreach (valid[i]) valid[i] = 1'b0;
  endfunction

  function automatic bit map_addr(longint unsigned addr, output int unsigned idx);
    longint unsigned idx_l;
    if ((mem_bytes == 0) || (addr < mem_base)) return 1'b0;
    idx_l = addr - mem_base;
    if (mem_wrap) idx_l = idx_l % longint'(mem_bytes);
    if (idx_l >= longint'(mem_bytes)) return 1'b0;
    idx = int'(idx_l);
    return 1'b1;
  endfunction

  function void clear();
    foreach (mem[i]) mem[i] = 8'h00;
    foreach (valid[i]) valid[i] = 1'b0;
    poisoned.delete();
  endfunction

  function bit granule_poisoned(longint unsigned addr);
    return poisoned.exists(addr >> 3) && poisoned[addr >> 3];
  endfunction

  function void set_granule_poison(longint unsigned addr, bit p);
    if (p) poisoned[addr >> 3] = 1'b1;
    else if (poisoned.exists(addr >> 3)) poisoned.delete(addr >> 3);
  endfunction

  function byte unsigned read_byte_policy(longint unsigned addr, axi5_uninit_read_policy_e policy,
                                          logic [7:0] fill, output bit had_uninit);
    int unsigned idx;
    had_uninit = 1'b0;
    if (map_addr(addr, idx) && valid[idx]) return mem[idx];
    had_uninit = 1'b1;
    case (policy)
      AXI5_UNINIT_FILL:   return fill;
      AXI5_UNINIT_RANDOM: return 8'($urandom_range(255, 0));
      default:            return 8'h00;
    endcase
  endfunction

  function void backdoor_write_byte(longint unsigned addr, byte unsigned data);
    int unsigned idx;
    if (map_addr(addr, idx)) begin
      mem[idx] = data;
      valid[idx] = 1'b1;
    end
  endfunction

  function byte unsigned backdoor_read_byte(longint unsigned addr);
    int unsigned idx;
    if (map_addr(addr, idx)) return mem[idx];
    return '0;
  endfunction

  function void write_beat(logic [ADDR_W-1:0] addr, logic [DATA_W-1:0] data, logic [STRB_W-1:0] strb);
    longint unsigned base;
    longint unsigned stride;
    base = longint'(addr);
    stride = longint'(STRB_W);
    base = (base / stride) * stride; // align to data-bus word
    for (int unsigned b = 0; b < STRB_W; b++) begin
      if (strb[b]) begin
        longint unsigned a;
        int unsigned idx;
        a = base + longint'(b);
        if (map_addr(a, idx)) begin
          mem[idx] = data[8*b +: 8];
          valid[idx] = 1'b1;
        end
      end
    end
  endfunction

  function logic [DATA_W-1:0] read_beat(logic [ADDR_W-1:0] addr);
    bit ignored;
    return read_beat_policy(addr, AXI5_UNINIT_ZERO, 8'h00, ignored);
  endfunction

  function logic [DATA_W-1:0] read_beat_policy(
    logic [ADDR_W-1:0] addr,
    axi5_uninit_read_policy_e policy,
    logic [7:0] fill,
    output bit had_uninit
  );
    logic [DATA_W-1:0] data;
    longint unsigned base;
    longint unsigned stride;
    base = longint'(addr);
    stride = longint'(STRB_W);
    base = (base / stride) * stride; // align to data-bus word
    data = '0;
    had_uninit = 1'b0;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      longint unsigned a;
      int unsigned idx;
      a = base + longint'(b);
      if (map_addr(a, idx) && valid[idx]) begin
        data[8*b +: 8] = mem[idx];
      end else begin
        had_uninit = 1'b1;
        case (policy)
          AXI5_UNINIT_FILL:   data[8*b +: 8] = fill;
          AXI5_UNINIT_RANDOM: data[8*b +: 8] = $urandom_range(255, 0);
          AXI5_UNINIT_X:      data[8*b +: 8] = 'x;
          default:             data[8*b +: 8] = '0;
        endcase
      end
    end
    return data;
  endfunction

  `uvm_object_param_utils(axi5_slave_mem#(ADDR_W, DATA_W))

endclass

class axi5_slave_driver #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_component;

  localparam int STRB_W = DATA_W/8;
  localparam string RID = "AXI5_SDRV";

`ifdef VERILATOR
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) vif;
`else
  typedef virtual axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) axi5_vif_t;
  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  axi5_vif_t vif;
`endif
  axi5_slave_mem#(ADDR_W, DATA_W) mem;

  typedef struct packed {
    logic [ID_W-1:0]      id;
    logic [ADDR_W-1:0]    addr;
    logic [7:0]           len;
    logic [2:0]           size;
    axi5_burst_e          burst;
    logic                 lock;
    logic                 err;
    axi5_resp_e           err_resp;
    logic [USER_W-1:0]    user;
    logic [5:0]           atop;
    logic                 idunq;
    logic                 trace;
    logic [7:0]           loop;
    logic                 pri;      // untranslated, PRI flow (A13.6.4)
  } aw_t;

  typedef struct packed {
    logic [ID_W-1:0]      id;
    logic [ADDR_W-1:0]    addr;
    logic [7:0]           len;
    logic [2:0]           size;
    axi5_burst_e          burst;
    logic                 lock;
    axi5_resp_e           resp;
    logic [USER_W-1:0]    user;
    logic                 idunq;
    logic                 trace;
    logic [7:0]           loop;
    // Read data of an atomic: its R beats come from atomic_rdata[id].
    logic                 is_atomic;
    int unsigned          nbeats;
    logic                 pri;
    logic                 tf_first; // fault[8]: TRANSFAULT on the first beat only
  } ar_t;

  localparam int POISON_W = (DATA_W + 63) / 64;
  // Atomic read data and poison waiting to go out, per ID.  The ID of an
  // atomic with read data is unique in flight (A6.4.4), so one queue per ID
  // never mixes two atomics.
  logic [DATA_W-1:0]   atomic_rdata[logic [ID_W-1:0]][$];
  logic [POISON_W-1:0] atomic_rpoison[logic [ID_W-1:0]][$];

  aw_t aw_q[$];
  ar_t ar_q[$];
  int unsigned outstanding_w;
  int unsigned outstanding_r;

  typedef struct {
    bit              valid;
    logic [ADDR_W-1:0] addr;
    logic [7:0]         len;
    logic [2:0]         size;
    axi5_burst_e        burst;
    longint unsigned    start_b;
    longint unsigned    end_b;
  } excl_res_t;

  excl_res_t excl_by_id[logic [ID_W-1:0]];

  typedef axi5_slave_driver#(ADDR_W, DATA_W, ID_W, USER_W) this_t;
  typedef axi5_slave_cb#(ADDR_W, DATA_W, ID_W, USER_W) cb_t;

  `uvm_component_param_utils(axi5_slave_driver#(ADDR_W, DATA_W, ID_W, USER_W))
  `uvm_register_cb(this_t, cb_t)

  // Let callbacks change the response of an accepted AW or AR.
  function automatic axi5_resp_e call_resp_cbs(bit is_write, logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr,
                                               logic [7:0] len, logic [2:0] size, axi5_burst_e burst,
                                               logic lock, axi5_resp_e resp);
    uvm_callback_iter#(this_t, cb_t) it = new(this);
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) t;
    axi5_resp_e r = resp;
    if (it.first() == null) return resp;
    t = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("axi5_slv_req");
    t.is_write = is_write; t.id = id; t.addr = addr; t.len = len; t.size = size;
    t.burst = burst; t.lock = lock;
    `uvm_do_callbacks(this_t, cb_t, pick_resp(this, t, r))
    return r;
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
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
    if (cfg.slave_mem_enable) mem = new("mem", cfg.slave_mem_bytes, cfg.slave_mem_base, cfg.slave_mem_wrap);
  endfunction

  task automatic drive_idle();
    vif.awready <= 1'b0;
    vif.wready  <= 1'b0;
    vif.bvalid  <= 1'b0;
    vif.bid     <= '0;
    vif.bresp   <= AXI5_RESP_OKAY;
    vif.buser   <= '0;
    vif.arready <= 1'b0;
    vif.rvalid  <= 1'b0;
    vif.rid     <= '0;
    vif.rdata   <= '0;
    vif.rresp   <= AXI5_RESP_OKAY;
    vif.rlast   <= 1'b0;
    vif.ruser   <= '0;
    vif.bidunq  <= 1'b0;
    vif.btrace  <= 1'b0;
    vif.bloop   <= '0;
    vif.ridunq  <= 1'b0;
    vif.rpoison <= '0;
    vif.rdatachk <= '0;
    vif.rtrace  <= 1'b0;
    vif.rloop   <= '0;
    vif.bbusy   <= '0;
    vif.rbusy   <= '0;
    vif.vawqosaccept <= '0;
    vif.varqosaccept <= '0;
  endtask

  // ---------------------------------------------------------------------------
  // AXI5 extensions: TRANSFAULT, Busy, QoS accept
  // ---------------------------------------------------------------------------
  // TRANSFAULT for an untranslated PRI-flow request, slave_transfault_pct of
  // the time (A13.6.4).  fault[7] sends it for any request instead.
  function automatic bit pick_transfault(bit pri);
    if (cfg.slave_axi5_fault[7] && !pri) return 1'b1;
    return pri && (cfg.slave_transfault_pct != 0) && ($urandom_range(99, 0) < cfg.slave_transfault_pct);
  endfunction

  // BBUSY/RBUSY (A3.3.3): queued responses as a level, or random.
  function automatic logic [1:0] busy_level();
    int unsigned n;
    if (!cfg.busy_support) return cfg.slave_axi5_fault[9] ? 2'b01 : 2'b00;
    if (cfg.slave_busy_random) return 2'($urandom_range(3, 0));
    n = b_q.size() + ar_q.size();
    if (n == 0) return 2'b00;
    if (n <= 2) return 2'b01;
    if (n <= 5) return 2'b10;
    return 2'b11;
  endfunction

  // Check_Type = Odd_Parity_Byte_All (A16.2.3): the subordinate's check
  // signals follow what it drives.  RDATACHK is driven with each beat.
  // fault[11] flips BRESPCHK, [12] RIDCHK[0], [13] leaves RVALIDCHK equal to
  // RVALID.
  task automatic chk_gen_loop();
    if (!cfg.parity_all) begin
      set_sub_chk(1'b0);
      return;
    end
    forever begin
      set_sub_chk(1'b1);
      @(vif.sub_out);
    end
  endtask

  function automatic void set_sub_chk(bit on);
    logic [31:0] rid_p;
    vif.awreadychk = on ? ~vif.awready : 1'b0;
    vif.wreadychk  = on ? ~vif.wready  : 1'b0;
    vif.arreadychk = on ? ~vif.arready : 1'b0;
    vif.bvalidchk  = on ? ~vif.bvalid  : 1'b0;
    vif.rvalidchk  = on ? (cfg.slave_axi5_fault[13] ? vif.rvalid : ~vif.rvalid) : 1'b0;
    vif.vawqosacceptchk = on ? axi5_par1(256'(vif.vawqosaccept)) : 1'b0;
    vif.varqosacceptchk = on ? axi5_par1(256'(vif.varqosaccept)) : 1'b0;
    vif.bidchk    = on ? axi5_par8(256'({vif.bidunq, vif.bid})) : '0;
    vif.brespchk  = on ? (axi5_par1(256'({vif.bbusy, vif.bresp})) ^ cfg.slave_axi5_fault[11]) : 1'b0;
    vif.buserchk  = on ? axi5_par8(256'(vif.buser)) : '0;
    vif.btracechk = on ? ~vif.btrace : 1'b0;
    vif.bloopchk  = on ? axi5_par1(256'(vif.bloop)) : 1'b0;
    rid_p = axi5_par8(256'({vif.ridunq, vif.rid}));
    rid_p[0] ^= cfg.slave_axi5_fault[12];
    vif.ridchk    = on ? rid_p : '0;
    vif.rrespchk  = on ? axi5_par1(256'({vif.rbusy, vif.rresp})) : 1'b0;
    vif.rlastchk  = on ? ~vif.rlast : 1'b0;
    vif.ruserchk  = on ? axi5_par8(256'(vif.ruser)) : '0;
    vif.rpoisonchk = on ? axi5_par8(256'(vif.rpoison)) : '0;
    vif.rtracechk = on ? ~vif.rtrace : 1'b0;
    vif.rloopchk  = on ? axi5_par1(256'(vif.rloop)) : 1'b0;
  endfunction

  // VAWQOSACCEPT and VARQOSACCEPT (A4.8.2).
  task automatic qos_accept_loop();
    forever begin
      @(negedge vif.aclk);
      if (vif.areset_n !== 1'b1) begin
        vif.vawqosaccept <= '0;
        vif.varqosaccept <= '0;
        continue;
      end
      if (!cfg.qos_accept) begin
        vif.vawqosaccept <= cfg.slave_axi5_fault[10] ? 4'h1 : 4'h0;
        vif.varqosaccept <= '0;
      end else if (cfg.slave_qos_accept_period == 0) begin
        vif.vawqosaccept <= cfg.slave_qos_accept_max;
        vif.varqosaccept <= cfg.slave_qos_accept_max;
      end else begin
        vif.vawqosaccept <= 4'($urandom_range(int'(cfg.slave_qos_accept_max), 0));
        vif.varqosaccept <= 4'($urandom_range(int'(cfg.slave_qos_accept_max), 0));
        repeat (cfg.slave_qos_accept_period - 1) @(negedge vif.aclk);
      end
    end
  endtask

  // ---------------------------------------------------------------------------
  // AXI5 helpers
  // ---------------------------------------------------------------------------
  task automatic wait_wakeup();
    if (!(cfg.wakeup_signals && cfg.slave_wait_wakeup)) return;
    while ((vif.areset_n === 1'b1) && (vif.awakeup !== 1'b1)) @(posedge vif.aclk);
  endtask

  function automatic logic [STRB_W-1:0] r_datachk(logic [DATA_W-1:0] d);
    logic [STRB_W-1:0] p;
    if (!cfg.data_check) return '0;
    for (int b = 0; b < STRB_W; b++) p[b] = axi5_odd_parity8(d[8*b +: 8]);
    if (cfg.slave_axi5_fault[4]) p[0] = ~p[0];
    return p;
  endfunction

  // RPOISON for a read beat at beat_addr: bit p covers byte lanes 8p..8p+7.
  function automatic logic [POISON_W-1:0] r_poison(logic [ADDR_W-1:0] beat_addr);
    logic [POISON_W-1:0] p;
    longint unsigned base;
    p = '0;
    if (!cfg.poison || (mem == null)) return p;
    base = (longint'(beat_addr) / STRB_W) * STRB_W;
    for (int unsigned i = 0; i < POISON_W; i++) p[i] = mem.granule_poisoned(base + 8*i);
    return p;
  endfunction

  // Poison collected over one write burst, applied at WLAST.  A granule the
  // burst fully overwrites takes the burst's poison; a partly written granule
  // keeps any poison it had.  The spec leaves memory behavior to the design
  // (A16.1); the scoreboard uses the same rule.
  byte unsigned pz_cover[longint unsigned];
  bit           pz_bit[longint unsigned];

  function automatic void pz_note_beat(logic [ADDR_W-1:0] beat_addr, logic [STRB_W-1:0] strb,
                                       logic [POISON_W-1:0] wp);
    longint unsigned base;
    if (!cfg.poison) return;
    base = (longint'(beat_addr) / STRB_W) * STRB_W;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      longint unsigned a, g;
      if (!strb[b]) continue;
      a = base + b;
      g = a >> 3;
      if (!pz_cover.exists(g)) begin
        pz_cover[g] = 8'h00;
        pz_bit[g] = 1'b0;
      end
      pz_cover[g] |= 8'(1 << (a & 7));
      if (wp[b / 8]) pz_bit[g] = 1'b1;
    end
  endfunction

  function automatic void pz_apply(bit commit);
    if (commit && (mem != null)) begin
      foreach (pz_cover[g]) begin
        if (pz_cover[g] == 8'hff) mem.set_granule_poison(g << 3, pz_bit[g]);
        else if (pz_bit[g])       mem.set_granule_poison(g << 3, 1'b1);
      end
    end
    pz_cover.delete();
    pz_bit.delete();
  endfunction

  // Execute an atomic on the memory model (A6.4.1, A6.4.2) and queue its
  // read data.  wd/ws are the write beats.  Returns nothing; the original
  // value goes to atomic_rdata[aw.id] when the atomic has read data.
  function automatic void exec_atomic(aw_t aw, logic [DATA_W-1:0] wd[], logic [STRB_W-1:0] ws[],
                                      logic [POISON_W-1:0] wpz[], bit is_err);
    axi5_atomic_kind_e k;
    longint unsigned total, base, n, offs;
    byte unsigned stream[];
    byte unsigned orig[];
    byte unsigned res[];
    bit any_poison, orig_poison[];
    bit do_write;
    int unsigned rbeats;
    k = axi5_atop_kind(aw.atop);
    total = axi5_atomic_out_bytes(int'(aw.size), int'(aw.len));
    base  = (longint'(aw.addr) / total) * total;
    n     = (k == AXI5_ATOMIC_COMPARE) ? total / 2 : total;
    offs  = longint'(aw.addr) - base;
    // Outbound bytes, container order (lowest address first).
    stream = new[total];
    any_poison = 1'b0;
    for (int unsigned j = 0; j < total; j++) begin
      int unsigned beat, lane;
      if (aw.len == 0) begin
        beat = 0;
        lane = int'((base % STRB_W) + j);
      end else begin
        beat = j / STRB_W;
        lane = j % STRB_W;
      end
      stream[j] = (beat < wd.size()) ? wd[beat][8*lane +: 8] : 8'h00;
      if ((beat < wpz.size()) && wpz[beat][lane / 8]) any_poison = 1'b1;
    end
    orig = new[n];
    res  = new[n];
    orig_poison = new[n];
    for (int unsigned j = 0; j < n; j++) begin
      bit u;
      orig[j] = (mem != null) ? mem.read_byte_policy(longint'(aw.addr) + j, cfg.slave_uninit_read_policy,
                                                     cfg.slave_uninit_fill, u) : 8'h00;
      orig_poison[j] = (mem != null) && cfg.poison && mem.granule_poisoned(longint'(aw.addr) + j);
    end
    do_write = !is_err;
    case (k)
      AXI5_ATOMIC_SWAP: for (int unsigned j = 0; j < n; j++) res[j] = stream[j];
      AXI5_ATOMIC_COMPARE: begin
        bit match;
        match = 1'b1;
        for (int unsigned j = 0; j < n; j++) if (orig[j] != stream[offs + j]) match = 1'b0;
        for (int unsigned j = 0; j < n; j++) res[j] = stream[(offs + n + j) % total];
        if (!match) do_write = 1'b0;
      end
      default: begin   // AtomicStore / AtomicLoad
        axi5_atomic_op_e op;
        bit be;
        longint unsigned a, b, r, sign;
        op = axi5_atomic_op_e'(aw.atop[2:0]);
        be = aw.atop[3];
        a = 0;
        b = 0;
        for (int unsigned j = 0; j < n; j++) begin
          int unsigned sh;
          sh = be ? int'(8 * (n - 1 - j)) : int'(8 * j);
          a |= longint'(orig[j]) << sh;
          b |= longint'(stream[j]) << sh;
        end
        sign = longint'(1) << (8 * n - 1);
        case (op)
          AXI5_AOP_ADD:  r = a + b;
          AXI5_AOP_CLR:  r = a & ~b;
          AXI5_AOP_EOR:  r = a ^ b;
          AXI5_AOP_SET:  r = a | b;
          AXI5_AOP_UMAX: r = (a > b) ? a : b;
          AXI5_AOP_UMIN: r = (a < b) ? a : b;
          // Flip the sign bit to compare two's-complement values as unsigned.
          AXI5_AOP_SMAX: r = ((a ^ sign) > (b ^ sign)) ? a : b;
          default:       r = ((a ^ sign) < (b ^ sign)) ? a : b;   // SMIN
        endcase
        for (int unsigned j = 0; j < n; j++) begin
          int unsigned sh;
          sh = be ? int'(8 * (n - 1 - j)) : int'(8 * j);
          res[j] = 8'(r >> sh);
        end
      end
    endcase
    if (do_write && cfg.slave_mem_enable && (mem != null)) begin
      for (int unsigned j = 0; j < n; j++) mem.backdoor_write_byte(longint'(aw.addr) + j, res[j]);
      if (cfg.poison && any_poison)
        for (int unsigned j = 0; j < n; j++) mem.set_granule_poison(longint'(aw.addr) + j, 1'b1);
    end
    // Read data: the original value at AWADDR, on the lanes a read of n bytes
    // there would use.
    rbeats = axi5_atomic_r_beats(aw.atop, int'(aw.len));
    if (rbeats == 0) return;
    if (cfg.slave_axi5_fault[6] && (rbeats > 1)) rbeats--;
    for (int unsigned bt = 0; bt < rbeats; bt++) begin
      logic [DATA_W-1:0] d;
      logic [POISON_W-1:0] pz;
      d = '0;
      pz = '0;
      for (int unsigned j = 0; j < n; j++) begin
        int unsigned beat, lane;
        beat = (n <= STRB_W) ? 0 : (j / STRB_W);
        lane = int'((longint'(aw.addr) + j) % STRB_W);
        if ((beat == bt) && !is_err) begin
          d[8*lane +: 8] = orig[j];
          if (orig_poison[j]) pz[lane / 8] = 1'b1;
        end
      end
      atomic_rdata[aw.id].push_back(d);
      atomic_rpoison[aw.id].push_back(pz);
    end
  endfunction

  task automatic wait_reset_release();
    drive_idle();
    while (vif.areset_n !== 1'b1) @(posedge vif.aclk);
    @(posedge vif.aclk);
  endtask

  function automatic int unsigned rand_in_range(int unsigned lo, int unsigned hi);
    int unsigned v;
    if (hi <= lo) return lo;
`ifdef VERILATOR
    v = $urandom_range(hi, lo);
`else
    void'(std::randomize(v) with { v inside {[lo:hi]}; });
`endif
    return v;
  endfunction

  task automatic maybe_wait_cycles(int unsigned min_c, int unsigned max_c);
    int unsigned c = rand_in_range(min_c, max_c);
    repeat (c) @(posedge vif.aclk);
  endtask

  task automatic maybe_wait_channel_cycles(
    int unsigned channel_min,
    int unsigned channel_max,
    int unsigned fallback_min,
    int unsigned fallback_max
  );
    if ((channel_min != 0) || (channel_max != 0)) begin
      maybe_wait_cycles(channel_min, channel_max);
    end else begin
      maybe_wait_cycles(fallback_min, fallback_max);
    end
  endtask

  function automatic bit txn_outside_regions(
    logic [ADDR_W-1:0] addr,
    logic [7:0] len,
    logic [2:0] size,
    axi5_burst_e burst
  );
    if (!cfg.slave_region_decode_enable) return 1'b0;
    for (int unsigned i = 0; i <= int'(len); i++) begin
      longint unsigned beat_addr;
      int unsigned bytes_per_beat;
      beat_addr = axi5_beat_addr(longint'(addr), int'(size), int'(len), burst, i);
      bytes_per_beat = axi5_size_to_bytes(int'(size));
      for (int unsigned b = 0; b < bytes_per_beat; b++) begin
        bit mapped;
        mapped = 1'b0;
        for (int unsigned r = 0; r < cfg.slave_region_start.size(); r++) begin
          longint unsigned start_addr;
          longint unsigned end_addr;
          start_addr = longint'(cfg.slave_region_start[r]);
          end_addr = longint'(cfg.slave_region_end[r]);
          if (end_addr < start_addr) begin
            longint unsigned tmp;
            tmp = start_addr;
            start_addr = end_addr;
            end_addr = tmp;
          end
          if (((beat_addr + b) >= start_addr) && ((beat_addr + b) <= end_addr)) mapped = 1'b1;
        end
        if (!mapped) return 1'b1;
      end
    end
    return 1'b0;
  endfunction

  function automatic bit choose_rate_error(bit is_read, output axi5_resp_e resp);
    int unsigned roll;
    int unsigned decerr_rate;
    int unsigned slverr_rate;
    decerr_rate = is_read ? cfg.slave_rd_decerr_rate_pct : cfg.slave_wr_decerr_rate_pct;
    slverr_rate = is_read ? cfg.slave_rd_slverr_rate_pct : cfg.slave_wr_slverr_rate_pct;
    if (decerr_rate > 100) decerr_rate = 100;
    if (slverr_rate > (100 - decerr_rate)) slverr_rate = 100 - decerr_rate;
    roll = $urandom_range(99, 0);
    if (roll < decerr_rate) begin
      resp = AXI5_RESP_DECERR;
      return 1'b1;
    end
    if (roll < (decerr_rate + slverr_rate)) begin
      resp = AXI5_RESP_SLVERR;
      return 1'b1;
    end
    resp = AXI5_RESP_OKAY;
    return 1'b0;
  endfunction

  function automatic logic [DATA_W-1:0] read_mem_beat(logic [ADDR_W-1:0] addr);
    logic [DATA_W-1:0] data;
    bit had_uninit;
    data = mem.read_beat_policy(addr, cfg.slave_uninit_read_policy, cfg.slave_uninit_fill, had_uninit);
    if (had_uninit && cfg.slave_uninit_read_warn) begin
      `uvm_warning(RID, $sformatf("Read from unwritten slave memory at 0x%0h", addr))
    end
    return data;
  endfunction

  function void backdoor_write_byte(longint unsigned addr, byte unsigned data);
    if (mem == null) `uvm_fatal(RID, "backdoor_write_byte requires cfg.slave_mem_enable=1")
    mem.backdoor_write_byte(addr, data);
  endfunction

  function byte unsigned backdoor_read_byte(longint unsigned addr);
    if (mem == null) `uvm_fatal(RID, "backdoor_read_byte requires cfg.slave_mem_enable=1")
    return mem.backdoor_read_byte(addr);
  endfunction

  function automatic bit exclusive_req_legal(logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size, axi5_burst_e burst);
    longint unsigned bytes_per_beat;
    longint unsigned total_bytes;
    bytes_per_beat = longint'(axi5_size_to_bytes(int'(size)));
    total_bytes    = longint'(axi5_total_bytes(int'(size), int'(len)));
    if (!cfg.slave_exclusive_enable) return 1'b0;
    if (burst != AXI5_BURST_INCR) return 1'b0;
    if (total_bytes == 0) return 1'b0;
    if (total_bytes > longint'(cfg.slave_exclusive_max_bytes)) return 1'b0;
    if ((longint'(addr) % bytes_per_beat) != 0) return 1'b0;
    if (axi5_crosses_4kb(longint'(addr), int'(size), int'(len))) return 1'b0;
    return 1'b1;
  endfunction

  function automatic bit txn_overlaps_err_range(logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size, axi5_burst_e burst);
    longint unsigned beat_addr;
    longint unsigned cfg_start_b;
    longint unsigned cfg_end_b;
    longint unsigned bytes_per_beat;
    if (!cfg.slave_err_enable) return 1'b0;
    bytes_per_beat = axi5_size_to_bytes(int'(size));
    cfg_start_b = longint'(cfg.slave_err_start);
    cfg_end_b   = longint'(cfg.slave_err_end);
    if (cfg_end_b < cfg_start_b) begin
      longint unsigned t;
      t = cfg_start_b;
      cfg_start_b = cfg_end_b;
      cfg_end_b   = t;
    end
    // A WRAP burst is not a contiguous range from AxADDR.  Check each byte of
    // each actual beat address so error injection matches the memory accesses
    // for INCR, FIXED, and WRAP transfers alike.
    for (int unsigned i = 0; i <= int'(len); i++) begin
      beat_addr = axi5_beat_addr(longint'(addr), int'(size), int'(len), burst, i);
      for (int unsigned b = 0; b < bytes_per_beat; b++) begin
        if (((beat_addr + b) >= cfg_start_b) && ((beat_addr + b) <= cfg_end_b)) return 1'b1;
      end
    end
    return 1'b0;
  endfunction

  function automatic void excl_set_reservation(logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size, axi5_burst_e burst);
    excl_res_t res;
    longint unsigned total_bytes;
    total_bytes = axi5_total_bytes(int'(size), int'(len));
    res.valid  = 1'b1;
    res.addr   = addr;
    res.len    = len;
    res.size   = size;
    res.burst  = burst;
    res.start_b = longint'(addr);
    res.end_b   = longint'(addr) + total_bytes - 1;
    excl_by_id[id] = res;
  endfunction

  function automatic void excl_clear_reservation(logic [ID_W-1:0] id);
    if (excl_by_id.exists(id)) begin
      excl_by_id[id].valid = 1'b0;
    end
  endfunction

  function automatic bit excl_match_and_valid(logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size, axi5_burst_e burst);
    if (!excl_by_id.exists(id)) return 1'b0;
    if (!excl_by_id[id].valid)  return 1'b0;
    if (excl_by_id[id].addr  != addr)  return 1'b0;
    if (excl_by_id[id].len   != len)   return 1'b0;
    if (excl_by_id[id].size  != size)  return 1'b0;
    if (excl_by_id[id].burst != burst) return 1'b0;
    return 1'b1;
  endfunction

  function automatic void excl_invalidate_overlapping(longint unsigned wr_start_b, longint unsigned wr_end_b);
    foreach (excl_by_id[id]) begin
      if (!excl_by_id[id].valid) continue;
      if ((wr_start_b <= excl_by_id[id].end_b) && (wr_end_b >= excl_by_id[id].start_b)) begin
        excl_by_id[id].valid = 1'b0;
      end
    end
  endfunction

  task run_phase(uvm_phase phase);
    drive_idle();
    fork
      aw_accept_loop();
      w_accept_loop();
      b_respond_loop();
      ar_accept_loop();
      r_respond_loop();
      slave_reset_loop();
      qos_accept_loop();
      chk_gen_loop();
    join
  endtask

  task automatic slave_reset_loop();
    forever begin
      @(negedge vif.areset_n);
      drive_idle();
      aw_q.delete();
      ar_q.delete();
      b_q.delete();
      excl_by_id.delete();
      atomic_rdata.delete();
      atomic_rpoison.delete();
      pz_cover.delete();
      pz_bit.delete();
      outstanding_w = 0;
      outstanding_r = 0;
      if (cfg.slave_clear_mem_on_reset && (mem != null)) mem.clear();
    end
  endtask

  task automatic aw_accept_loop();
    aw_t aw;
    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        wait_reset_release();
        continue;
      end
      if (cfg.slave_force_aw_stall) begin
        vif.awready <= 1'b0;
        @(posedge vif.aclk);
        continue;
      end
      while ((cfg.slave_max_outstanding_wr != 0) &&
             (outstanding_w >= cfg.slave_max_outstanding_wr)) begin
        if (vif.areset_n !== 1'b1) break;
        @(posedge vif.aclk);
      end
      if (vif.areset_n !== 1'b1) continue;
      maybe_wait_channel_cycles(cfg.slave_aw_ready_min, cfg.slave_aw_ready_max, cfg.ready_min, cfg.ready_max);
      wait_wakeup();
      if (vif.areset_n !== 1'b1) continue;
      @(negedge vif.aclk);
      vif.awready <= 1'b1;
      if (cfg.slave_aw_random_ready) begin
        forever begin
          @(posedge vif.aclk);
          if (vif.areset_n !== 1'b1) break;
          if (vif.awvalid && vif.awready) break;
          @(negedge vif.aclk);
          vif.awready <= 1'b0;
          maybe_wait_channel_cycles(cfg.slave_aw_ready_min, cfg.slave_aw_ready_max, cfg.ready_min, cfg.ready_max);
          @(negedge vif.aclk);
          vif.awready <= 1'b1;
        end
      end else begin
        do @(posedge vif.aclk); while ((vif.areset_n === 1'b1) && !(vif.awvalid && vif.awready));
      end
      if (vif.areset_n !== 1'b1) begin
        vif.awready <= 1'b0;
        continue;
      end
      aw.id    = vif.awid;
      aw.addr  = vif.awaddr;
      aw.len   = vif.awlen;
      aw.size  = vif.awsize;
      aw.burst = axi5_burst_e'(vif.awburst);
      aw.lock  = vif.awlock;
      aw.err_resp = cfg.slave_err_resp;
      aw.err = 1'b0;
      if (txn_outside_regions(aw.addr, aw.len, aw.size, aw.burst)) begin
        aw.err = 1'b1;
        aw.err_resp = AXI5_RESP_DECERR;
      end else if (cfg.slave_err_on_write && txn_overlaps_err_range(aw.addr, aw.len, aw.size, aw.burst)) begin
        aw.err = 1'b1;
      end else if (choose_rate_error(1'b0, aw.err_resp)) begin
        aw.err = 1'b1;
      end
      aw.user  = vif.awuser;
      aw.atop  = vif.awatop;
      aw.idunq = vif.awidunq;
      aw.trace = vif.awtrace;
      aw.loop  = vif.awloop;
      aw.pri   = cfg.req_pri(axi5_req_ext_t'(vif.aw_ext));
      if (!aw.err && pick_transfault(aw.pri)) begin
        aw.err = 1'b1;
        aw.err_resp = AXI5_RESP_TRANSFAULT;
      end
      // A subordinate without atomic support answers an atomic with an error
      // (A6.4.8), on both B and R.
      if ((aw.atop != '0) && !cfg.atomic_transactions && !aw.err) begin
        aw.err = 1'b1;
        aw.err_resp = AXI5_RESP_SLVERR;
      end
      begin
        axi5_resp_e r0, r;
        r0 = aw.err ? aw.err_resp : AXI5_RESP_OKAY;
        r  = call_resp_cbs(1'b1, aw.id, aw.addr, aw.len, aw.size, aw.burst, aw.lock, r0);
        if ((r != r0) && (r != AXI5_RESP_EXOKAY)) begin
          aw.err = (r != AXI5_RESP_OKAY);
          aw.err_resp = r;
        end
      end
      aw_q.push_back(aw);
      outstanding_w++;
      if (cfg.trace_enable) `uvm_info(RID, $sformatf("AW accepted id=0x%0h addr=0x%0h len=%0d", aw.id, aw.addr, aw.len), UVM_MEDIUM)
      @(negedge vif.aclk);
      vif.awready <= 1'b0;
    end
  endtask

  task automatic w_accept_loop();
    aw_t cur_aw;
    bit  have_aw = 0;
    int unsigned beat_idx = 0;
    logic [ADDR_W-1:0] beat_addr;
    logic [DATA_W-1:0] buf_data[];
    logic [STRB_W-1:0] buf_strb[];
    bit                is_excl;
    bit                excl_legal;
    bit                is_err;
    bit                is_atomic;
    logic [POISON_W-1:0] buf_pz[];
    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        have_aw = 1'b0;
        wait_reset_release();
        continue;
      end
      if (!have_aw) begin
        if (aw_q.size() == 0) begin
          @(posedge vif.aclk);
          continue;
        end
        cur_aw = aw_q.pop_front();
        have_aw = 1;
        beat_idx = 0;
        is_excl = (cur_aw.lock && cfg.slave_exclusive_enable);
        excl_legal = is_excl ? exclusive_req_legal(cur_aw.addr, cur_aw.len, cur_aw.size, cur_aw.burst) : 1'b0;
        is_err = cur_aw.err;
        is_atomic = (cur_aw.atop != '0);
        if (is_excl || is_err || is_atomic) begin
          int unsigned beats;
          beats = int'(cur_aw.len) + 1;
          buf_data = new[beats];
          buf_strb = new[beats];
          buf_pz   = new[beats];
        end else begin
          buf_data = new[0];
          buf_strb = new[0];
          buf_pz   = new[0];
        end
        pz_apply(1'b0);
      end

      maybe_wait_channel_cycles(cfg.slave_w_ready_min, cfg.slave_w_ready_max, cfg.ready_min, cfg.ready_max);
      wait_wakeup();
      if (vif.areset_n !== 1'b1) begin
        have_aw = 1'b0;
        continue;
      end
      @(negedge vif.aclk);
      vif.wready <= 1'b1;
      if (cfg.slave_w_random_ready) begin
        forever begin
          @(posedge vif.aclk);
          if (vif.areset_n !== 1'b1) break;
          if (vif.wvalid && vif.wready) break;
          @(negedge vif.aclk);
          vif.wready <= 1'b0;
          maybe_wait_channel_cycles(cfg.slave_w_ready_min, cfg.slave_w_ready_max, cfg.ready_min, cfg.ready_max);
          @(negedge vif.aclk);
          vif.wready <= 1'b1;
        end
      end else begin
        do @(posedge vif.aclk); while ((vif.areset_n === 1'b1) && !(vif.wvalid && vif.wready));
      end
      if (vif.areset_n !== 1'b1) begin
        vif.wready <= 1'b0;
        have_aw = 1'b0;
        continue;
      end
      begin
        longint unsigned a;
        a = axi5_beat_addr(longint'(cur_aw.addr), int'(cur_aw.size), int'(cur_aw.len), cur_aw.burst, beat_idx);
        beat_addr = a[ADDR_W-1:0];
      end
      if (is_excl || is_err || is_atomic) begin
        if (beat_idx < buf_data.size()) begin
          buf_data[beat_idx] = vif.wdata;
          buf_strb[beat_idx] = vif.wstrb;
          buf_pz[beat_idx]   = vif.wpoison;
        end
      end else if (cfg.slave_mem_enable) begin
        mem.write_beat(beat_addr, vif.wdata, vif.wstrb);
      end
      if (!is_atomic) pz_note_beat(beat_addr, vif.wstrb, vif.wpoison);
      beat_idx++;
      if (vif.wlast) begin
        longint unsigned wr_start_b;
        longint unsigned wr_end_b;
        longint unsigned total_bytes;
        bit excl_success;
        axi5_resp_e bresp;

        total_bytes = axi5_total_bytes(int'(cur_aw.size), int'(cur_aw.len));
        wr_start_b  = longint'(cur_aw.addr);
        wr_end_b    = (total_bytes == 0) ? wr_start_b : (wr_start_b + total_bytes - 1);

        excl_success = 1'b0;
        bresp        = AXI5_RESP_OKAY;
        if (is_err) begin
          bresp = cur_aw.err_resp;
        end else if (is_excl && excl_legal) begin
          excl_success = excl_match_and_valid(cur_aw.id, cur_aw.addr, cur_aw.len, cur_aw.size, cur_aw.burst);
          bresp        = excl_success ? AXI5_RESP_EXOKAY : AXI5_RESP_OKAY;
        end

        // Any write invalidates any outstanding exclusive reservations to overlapping addresses.
        excl_invalidate_overlapping(wr_start_b, wr_end_b);
        // Clear this ID's reservation after an exclusive write attempt.
        if (is_excl) excl_clear_reservation(cur_aw.id);

        // Exclusive write updates memory only if the exclusive access succeeded.
        if (cfg.slave_mem_enable) begin
          if (!is_err) begin
            if (is_excl) begin
              if (excl_success) begin
                for (int unsigned i = 0; i < buf_data.size(); i++) begin
                  longint unsigned a;
                  a = axi5_beat_addr(longint'(cur_aw.addr), int'(cur_aw.size), int'(cur_aw.len), cur_aw.burst, i);
                  beat_addr = a[ADDR_W-1:0];
                  mem.write_beat(beat_addr, buf_data[i], buf_strb[i]);
                  pz_note_beat(beat_addr, buf_strb[i], buf_pz[i]);
                end
              end
            end else begin
              // Non-exclusive writes are written beat-by-beat (already committed).
            end
          end
        end
        // Poison of a plain write, or of a successful exclusive write.
        pz_apply(!is_err && !is_atomic && (!is_excl || excl_success));

        // An atomic runs once all its write data is in (A6.4.7) and queues its
        // read data; an atomic that failed decode still sends every R beat.
        if (is_atomic) begin
          exec_atomic(cur_aw, buf_data, buf_strb, buf_pz, is_err);
          if (axi5_atop_has_rdata(cur_aw.atop)) begin
            ar_t ar;
            ar.id    = cur_aw.id;
            ar.addr  = cur_aw.addr;
            ar.len   = cur_aw.len;
            ar.size  = cur_aw.size;
            ar.burst = cur_aw.burst;
            ar.lock  = 1'b0;
            ar.resp  = is_err ? cur_aw.err_resp : AXI5_RESP_OKAY;
            ar.user  = cur_aw.user;
            ar.idunq = cur_aw.idunq;
            ar.trace = cur_aw.trace;
            ar.loop  = cur_aw.loop;
            ar.is_atomic = 1'b1;
            ar.nbeats = atomic_rdata[cur_aw.id].size();
            ar.pri   = cur_aw.pri;
            ar.tf_first = 1'b0;
            ar_q.push_back(ar);
            outstanding_r++;
          end
        end

        have_aw = 0;
        beat_idx = 0;
        b_push(cur_aw.id, bresp, cur_aw.user, cur_aw.idunq, cur_aw.trace, cur_aw.loop);
      end
      @(negedge vif.aclk);
      vif.wready <= 1'b0;
    end
  endtask

  typedef struct packed {
    logic [ID_W-1:0]   id;
    axi5_resp_e        resp;
    logic [USER_W-1:0] user;
    logic              idunq;
    logic              trace;
    logic [7:0]        loop;
  } b_t;

  b_t b_q[$];

  // AXI5 permits response reordering between IDs, but preserves issue order
  // for transactions that share an ID.  Return a random queue entry that is
  // the oldest pending response for its ID.
  function automatic int find_b_eligible_idx();
    int eligible[$];
    foreach (b_q[i]) begin
      bit older_same_id;
      older_same_id = 1'b0;
      for (int j = 0; j < i; j++) begin
        if (b_q[j].id == b_q[i].id) older_same_id = 1'b1;
      end
      if (!older_same_id) eligible.push_back(i);
    end
    if (eligible.size() == 0) return -1;
    return eligible[$urandom_range(0, eligible.size()-1)];
  endfunction

  function void b_push(logic [ID_W-1:0] id, axi5_resp_e resp, logic [USER_W-1:0] user,
                       logic idunq = 1'b0, logic trace = 1'b0, logic [7:0] loop = '0);
    b_t b;
    b.id   = id;
    b.resp = resp;
    b.user = user;
    b.idunq = idunq;
    b.trace = trace;
    b.loop  = loop;
    b_q.push_back(b);
  endfunction

  function automatic int find_r_eligible_idx();
    int eligible[$];
    foreach (ar_q[i]) begin
      bit older_same_id;
      older_same_id = 1'b0;
      for (int j = 0; j < i; j++) begin
        if (ar_q[j].id == ar_q[i].id) older_same_id = 1'b1;
      end
      if (!older_same_id) eligible.push_back(i);
    end
    if (eligible.size() == 0) return -1;
    return eligible[$urandom_range(0, eligible.size()-1)];
  endfunction

  task automatic maybe_wait_r_beat(int unsigned beat_idx);
    if (beat_idx < cfg.slave_r_beat_delays.size()) begin
      repeat (cfg.slave_r_beat_delays[beat_idx]) @(posedge vif.aclk);
    end else if (beat_idx == 0) begin
      maybe_wait_channel_cycles(cfg.slave_r_resp_min, cfg.slave_r_resp_max, cfg.resp_min, cfg.resp_max);
    end
  endtask

  task automatic b_respond_loop();
    b_t b;
    int unsigned cycles;
    bit reset_abort;
    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        wait_reset_release();
        continue;
      end
      if (b_q.size() == 0) begin
        @(posedge vif.aclk);
        continue;
      end
      if (cfg.slave_reorder_b && (cfg.slave_b_accum_cycles != 0)) begin
        repeat (cfg.slave_b_accum_cycles) @(posedge vif.aclk);
      end
      maybe_wait_channel_cycles(cfg.slave_b_resp_min, cfg.slave_b_resp_max, cfg.resp_min, cfg.resp_max);
      if (vif.areset_n !== 1'b1) continue;
      if (cfg.slave_reorder_b && (b_q.size() > 1)) begin
        int idx;
        idx = find_b_eligible_idx();
        if (idx < 0) begin
          @(posedge vif.aclk);
          continue;
        end
        b = b_q[idx];
        b_q.delete(idx);
      end else begin
        b = b_q.pop_front();
      end
      @(negedge vif.aclk);
      vif.bid    <= b.id;
      vif.bresp  <= b.resp;
      vif.buser  <= b.user;
      // AXI5 echoes (A5.2, A12.3, A12.4), with optional negative-test faults.
      vif.bidunq <= cfg.unique_id_support ? (b.idunq ^ cfg.slave_axi5_fault[2]) : 1'b0;
      vif.btrace <= cfg.trace_signals ? (b.trace ^ cfg.slave_axi5_fault[5]) : 1'b0;
      vif.bloop  <= (b.loop ^ {7'b0, cfg.slave_axi5_fault[0]}) & cfg.loop_w_mask();
      vif.bbusy  <= busy_level();
      vif.bvalid <= 1'b1;

      cycles = 0;
      reset_abort = 1'b0;
      while (1) begin
        @(posedge vif.aclk);
        if (vif.areset_n !== 1'b1) begin
          reset_abort = 1'b1;
          break;
        end
        if (vif.bvalid && vif.bready) break;
        cycles++;
        if ((cfg.handshake_timeout_cycles != 0) && (cycles > cfg.handshake_timeout_cycles)) begin
          `uvm_fatal(RID, "Timeout waiting for BREADY")
        end
      end
      if (reset_abort) begin
        drive_idle();
        continue;
      end
      @(negedge vif.aclk);
      vif.bvalid <= 1'b0;
      if (outstanding_w != 0) outstanding_w--;
    end
  endtask

  task automatic ar_accept_loop();
    ar_t ar;
    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        wait_reset_release();
        continue;
      end
      while ((cfg.slave_max_outstanding_rd != 0) &&
             (outstanding_r >= cfg.slave_max_outstanding_rd)) begin
        if (vif.areset_n !== 1'b1) break;
        @(posedge vif.aclk);
      end
      if (vif.areset_n !== 1'b1) continue;
      maybe_wait_channel_cycles(cfg.slave_ar_ready_min, cfg.slave_ar_ready_max, cfg.ready_min, cfg.ready_max);
      wait_wakeup();
      if (vif.areset_n !== 1'b1) continue;
      @(negedge vif.aclk);
      vif.arready <= 1'b1;
      if (cfg.slave_ar_random_ready) begin
        forever begin
          @(posedge vif.aclk);
          if (vif.areset_n !== 1'b1) break;
          if (vif.arvalid && vif.arready) break;
          @(negedge vif.aclk);
          vif.arready <= 1'b0;
          maybe_wait_channel_cycles(cfg.slave_ar_ready_min, cfg.slave_ar_ready_max, cfg.ready_min, cfg.ready_max);
          @(negedge vif.aclk);
          vif.arready <= 1'b1;
        end
      end else begin
        do @(posedge vif.aclk); while ((vif.areset_n === 1'b1) && !(vif.arvalid && vif.arready));
      end
      if (vif.areset_n !== 1'b1) begin
        vif.arready <= 1'b0;
        continue;
      end
      ar.id    = vif.arid;
      ar.addr  = vif.araddr;
      ar.len   = vif.arlen;
      ar.size  = vif.arsize;
      ar.burst = axi5_burst_e'(vif.arburst);
      ar.lock  = vif.arlock;
      ar.user  = vif.aruser;
      ar.idunq = vif.aridunq;
      ar.trace = vif.artrace;
      ar.loop  = vif.arloop;
      ar.is_atomic = 1'b0;
      ar.nbeats = int'(vif.arlen) + 1;
      ar.resp  = AXI5_RESP_OKAY;
      ar.pri   = cfg.req_pri(axi5_req_ext_t'(vif.ar_ext));
      ar.tf_first = cfg.slave_axi5_fault[8] && ar.pri && (vif.arlen != 0);
      if (txn_outside_regions(ar.addr, ar.len, ar.size, ar.burst)) begin
        ar.resp = AXI5_RESP_DECERR;
        excl_clear_reservation(ar.id);
      end else if (cfg.slave_err_on_read && txn_overlaps_err_range(ar.addr, ar.len, ar.size, ar.burst)) begin
        ar.resp = cfg.slave_err_resp;
        excl_clear_reservation(ar.id);
      end else if (choose_rate_error(1'b1, ar.resp)) begin
        excl_clear_reservation(ar.id);
      end else if (ar.lock && cfg.slave_exclusive_enable) begin
        if (exclusive_req_legal(ar.addr, ar.len, ar.size, ar.burst)) begin
          ar.resp = AXI5_RESP_EXOKAY;
          excl_set_reservation(ar.id, ar.addr, ar.len, ar.size, ar.burst);
        end else begin
          ar.resp = AXI5_RESP_OKAY;
          excl_clear_reservation(ar.id);
        end
      end
      ar.resp = call_resp_cbs(1'b0, ar.id, ar.addr, ar.len, ar.size, ar.burst, ar.lock, ar.resp);
      if ((ar.resp == AXI5_RESP_OKAY) && pick_transfault(ar.pri)) ar.resp = AXI5_RESP_TRANSFAULT;
      ar_q.push_back(ar);
      outstanding_r++;
      if (cfg.trace_enable) `uvm_info(RID, $sformatf("AR accepted id=0x%0h addr=0x%0h len=%0d", ar.id, ar.addr, ar.len), UVM_MEDIUM)
      @(negedge vif.aclk);
      vif.arready <= 1'b0;
    end
  endtask

  // Drive one R beat: memory data for a read, queued data for an atomic.
  task automatic drive_r_beat(ar_t ar, int unsigned i, int unsigned beats, logic [ADDR_W-1:0] beat_addr);
    logic [DATA_W-1:0] d;
    logic [POISON_W-1:0] pz;
    bit is_err;
    is_err = axi5_resp_is_error(ar.resp) || ar.tf_first;
    if (ar.is_atomic) begin
      d  = (atomic_rdata.exists(ar.id) && (atomic_rdata[ar.id].size() != 0)) ? atomic_rdata[ar.id].pop_front() : '0;
      pz = (atomic_rpoison.exists(ar.id) && (atomic_rpoison[ar.id].size() != 0)) ? atomic_rpoison[ar.id].pop_front() : '0;
    end else begin
      d  = is_err ? '0 : (cfg.slave_mem_enable ? read_mem_beat(beat_addr) : '0);
      pz = is_err ? '0 : r_poison(beat_addr);
    end
    vif.rid    <= ar.id;
    vif.rdata  <= d;
    vif.rresp  <= ar.tf_first ? ((i == 0) ? AXI5_RESP_TRANSFAULT : AXI5_RESP_OKAY) : ar.resp;
    vif.rbusy  <= busy_level();
    vif.rlast  <= (i == (beats-1));
    vif.ruser  <= ar.user;
    vif.rpoison  <= cfg.poison ? pz : '0;
    vif.rdatachk <= r_datachk(d);
    vif.ridunq <= cfg.unique_id_support ? (ar.idunq ^ cfg.slave_axi5_fault[3]) : 1'b0;
    vif.rtrace <= cfg.trace_signals ? (ar.trace ^ cfg.slave_axi5_fault[5]) : 1'b0;
    vif.rloop  <= (ar.loop ^ {7'b0, cfg.slave_axi5_fault[1]}) &
                  (ar.is_atomic ? (cfg.loop_w_mask() & cfg.loop_r_mask()) : cfg.loop_r_mask());
    vif.rvalid <= 1'b1;
  endtask

  task automatic r_respond_loop_inorder();
    ar_t ar;
    int unsigned beats;
    logic [ADDR_W-1:0] beat_addr;
    int unsigned cycles;
    int idx;
    bit reset_abort;
    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        wait_reset_release();
        continue;
      end
      if (ar_q.size() == 0) begin
        @(posedge vif.aclk);
        continue;
      end
      if (cfg.slave_reorder_r && (cfg.slave_r_accum_cycles != 0)) begin
        repeat (cfg.slave_r_accum_cycles) @(posedge vif.aclk);
      end
      if (cfg.slave_reorder_r && (ar_q.size() > 1)) begin
        idx = find_r_eligible_idx();
        if (idx < 0) begin
          @(posedge vif.aclk);
          continue;
        end
        ar = ar_q[idx];
        ar_q.delete(idx);
      end else begin
        ar = ar_q.pop_front();
      end
      beats = ar.nbeats;
      reset_abort = 1'b0;
      for (int unsigned i = 0; i < beats; i++) begin
        longint unsigned a;
        if (vif.areset_n !== 1'b1) begin
          reset_abort = 1'b1;
          break;
        end
        maybe_wait_r_beat(i);
        if (vif.areset_n !== 1'b1) begin
          reset_abort = 1'b1;
          break;
        end
        a = axi5_beat_addr(longint'(ar.addr), int'(ar.size), int'(ar.len), ar.burst, i);
        beat_addr = a[ADDR_W-1:0];
        @(negedge vif.aclk);
        drive_r_beat(ar, i, beats, beat_addr);

        cycles = 0;
        while (1) begin
          @(posedge vif.aclk);
          if (vif.areset_n !== 1'b1) begin
            reset_abort = 1'b1;
            break;
          end
          if (vif.rvalid && vif.rready) break;
          cycles++;
          if ((cfg.handshake_timeout_cycles != 0) && (cycles > cfg.handshake_timeout_cycles)) begin
            `uvm_fatal(RID, "Timeout waiting for RREADY")
          end
        end
        if (reset_abort) begin
          drive_idle();
          break;
        end
        @(negedge vif.aclk);
        vif.rvalid <= 1'b0;
      end
      if (reset_abort) continue;
      if (outstanding_r != 0) outstanding_r--;
    end
  endtask

  task automatic r_respond_loop_interleave();
    // Interleave beats across IDs while maintaining per-ID ordering.
    typedef struct {
      ar_t          ar;
      int unsigned  beat_idx;
      int unsigned  beats;
    } rd_state_t;

    ar_t rd_by_id[logic [ID_W-1:0]][$];
    rd_state_t active[logic [ID_W-1:0]];

    wait_reset_release();
    forever begin
      if (vif.areset_n !== 1'b1) begin
        rd_by_id.delete();
        active.delete();
        wait_reset_release();
        continue;
      end
      // Move any newly accepted ARs into per-ID queues.
      while (ar_q.size() != 0) begin
        ar_t tmp;
        tmp = ar_q.pop_front();
        rd_by_id[tmp.id].push_back(tmp);
      end

      // Activate one pending burst per ID.
      foreach (rd_by_id[id]) begin
        if ((!active.exists(id)) && (rd_by_id[id].size() != 0)) begin
          rd_state_t st;
          st.ar = rd_by_id[id].pop_front();
          st.beat_idx = 0;
          st.beats = st.ar.nbeats;
          active[id] = st;
        end
      end

      if (active.num() == 0) begin
        @(posedge vif.aclk);
        continue;
      end

      if (cfg.slave_r_accum_cycles != 0) begin
        repeat (cfg.slave_r_accum_cycles) @(posedge vif.aclk);
      end

      begin
        logic [ID_W-1:0] ids[$];
        logic [ID_W-1:0] pick_id;
        rd_state_t st;
        logic [ADDR_W-1:0] beat_addr;
        int unsigned cycles;
        longint unsigned a;
        bit reset_abort;

        foreach (active[id]) ids.push_back(id);
        pick_id = ids[$urandom_range(0, ids.size()-1)];
        st = active[pick_id];

        if (vif.areset_n !== 1'b1) continue;
        maybe_wait_r_beat(st.beat_idx);
        if (vif.areset_n !== 1'b1) continue;
        a = axi5_beat_addr(longint'(st.ar.addr), int'(st.ar.size), int'(st.ar.len), st.ar.burst, st.beat_idx);
        beat_addr = a[ADDR_W-1:0];

        @(negedge vif.aclk);
        drive_r_beat(st.ar, st.beat_idx, st.beats, beat_addr);

        cycles = 0;
        reset_abort = 1'b0;
        while (1) begin
          @(posedge vif.aclk);
          if (vif.areset_n !== 1'b1) begin
            reset_abort = 1'b1;
            break;
          end
          if (vif.rvalid && vif.rready) break;
          cycles++;
          if ((cfg.handshake_timeout_cycles != 0) && (cycles > cfg.handshake_timeout_cycles)) begin
            `uvm_fatal(RID, "Timeout waiting for RREADY")
          end
        end
        if (reset_abort) begin
          drive_idle();
          continue;
        end
        @(negedge vif.aclk);
        vif.rvalid <= 1'b0;

        st.beat_idx++;
        if (st.beat_idx >= st.beats) begin
          void'(active.delete(pick_id));
          if (outstanding_r != 0) outstanding_r--;
        end else begin
          active[pick_id] = st;
        end
      end
    end
  endtask

  task automatic r_respond_loop();
    if (cfg.slave_interleave_r) r_respond_loop_interleave();
    else                       r_respond_loop_inorder();
  endtask

endclass

`endif // KVIPS_AXI5_SLAVE_DRIVER_SVH
