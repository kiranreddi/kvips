//------------------------------------------------------------------------------
// AXI5 feature tests (included in tb_pkg)
//------------------------------------------------------------------------------
// Back-to-back master and slave agents with the AXI5 features this VIP
// supports.  Section numbers refer to AMBA AXI Issue L (ARM IHI 0022).
//------------------------------------------------------------------------------

  // Common setup: both agents get the same link properties (they are
  // properties of the link, A1/B2), the scoreboard checks poison when the
  // link has it.
  class axi5_feat_base_test extends axi5_b2b_base_test;
    `uvm_component_utils(axi5_feat_base_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    // Override to pick the features; the default is every one.
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.enable_all_axi5(8);
    endfunction

    // Override for per-test agent knobs.
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
    endfunction

    virtual function void post_build_cfg();
      axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m, s;
      m = env_cfg.agent_cfgs[0];
      s = env_cfg.agent_cfgs[1];
      set_props(m);
      set_props(s);
      tune(m, s);
      if (m.poison) uvm_config_db#(bit)::set(this, "sb", "check_poison", 1'b1);
    endfunction

    function axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) mcfg(); return env_cfg.agent_cfgs[0]; endfunction
    function axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) scfg(); return env_cfg.agent_cfgs[1]; endfunction

    function axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr();
      axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) q;
      q = env.get_master_sequencer(0);
      if (q == null) `uvm_fatal(get_type_name(), "no master sequencer")
      return q;
    endfunction

    // Run one item to completion (non-pipelined master: the item is updated
    // in place).
    task do_item(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it);
      axi5_item_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      q = new("one");
      q.item = it;
      q.start(seqr());
    endtask

    // Write bytes v[8j+:8] to a+j, one byte at a time.
    task poke(logic [ADDR_W-1:0] a, logic [255:0] v, int unsigned n);
      for (int unsigned j = 0; j < n; j++) begin
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
        it = new("poke");
        it.is_write = 1'b1; it.addr = a + j; it.size = 0; it.len = 0; it.burst = AXI5_BURST_INCR;
        it.allocate_payload();
        it.data[0] = '0;
        it.data[0][8*((a + j) % (DATA_W/8)) +: 8] = v[8*j +: 8];
        it.strb[0] = (DATA_W/8)'(1) << ((a + j) % (DATA_W/8));
        do_item(it);
      end
    endtask

    // Read n bytes from a, one at a time; byte j lands in v[8j+:8].
    task peek(logic [ADDR_W-1:0] a, int unsigned n, output logic [255:0] v);
      v = '0;
      for (int unsigned j = 0; j < n; j++) begin
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
        it = new("peek");
        it.is_write = 1'b0; it.addr = a + j; it.size = 0; it.len = 0; it.burst = AXI5_BURST_INCR;
        it.allocate_payload();
        do_item(it);
        v[8*j +: 8] = it.data[0][8*((a + j) % (DATA_W/8)) +: 8];
      end
    endtask

    // The scoreboard must have seen traffic and no mismatch.
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if ((sb.sum_wr_txns + sb.sum_rd_txns) == 0) `uvm_error(get_type_name(), "the scoreboard saw no traffic")
    endfunction
  endclass

  // ---------------------------------------------------------------------------
  // Atomics
  // ---------------------------------------------------------------------------

  // Every kind, operation, byte order and size (axi5_atomic_sweep_seq), then
  // results worked out by hand, so the slave and the scoreboard, which agree
  // with each other, are also checked against the spec's definitions (A6.4.2).
  class axi5_atomic_sweep_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_atomic_sweep_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.atomic_transactions = 1'b1;
    endfunction

    axi5_atomic_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W) sw;
    int unsigned kat_count;

    // One known-answer check: memory starts as init (bytes, lowest address
    // first), the atomic runs, then the returned original and the memory
    // after are compared with what the spec says.
    task kat(string name, logic [5:0] atop, logic [ADDR_W-1:0] a, int unsigned bytes,
             logic [255:0] init, logic [255:0] value, logic [255:0] cmp,
             logic [255:0] exp_mem, int unsigned mem_bytes, logic [ADDR_W-1:0] mem_at);
      axi5_atomic_seq#(ADDR_W, DATA_W, ID_W, USER_W) at;
      logic [255:0] got, orig_exp, orig_got;
      int unsigned n;
      n = (axi5_atop_kind(atop) == AXI5_ATOMIC_COMPARE) ? bytes / 2 : bytes;
      poke(a, init, n);
      at = new({"kat_", name});
      at.atop = atop;
      at.addr = a;
      at.out_bytes = bytes;
      at.value = value;
      at.compare = cmp;
      at.id = 4'(kat_count);
      at.start(seqr());
      kat_count++;
      peek(mem_at, mem_bytes, got);
      if ((got & ((256'(1) << (8 * mem_bytes)) - 1)) !== (exp_mem & ((256'(1) << (8 * mem_bytes)) - 1)))
        `uvm_error("KAT", $sformatf("%s: memory after is 0x%0h, expected 0x%0h", name, got, exp_mem))
      if (axi5_atop_has_rdata(atop)) begin
        // atomic_original() reads the value back in the AWATOP byte order.
        orig_got = at.result.atomic_original() & ((256'(1) << (8 * n)) - 1);
        orig_exp = '0;
        for (int unsigned j = 0; j < n; j++) begin
          if ((axi5_atop_kind(atop) == AXI5_ATOMIC_LOAD) && atop[3]) orig_exp[8*(n-1-j) +: 8] = init[8*j +: 8];
          else                                                        orig_exp[8*j +: 8] = init[8*j +: 8];
        end
        if (orig_got !== orig_exp)
          `uvm_error("KAT", $sformatf("%s: returned 0x%0h, expected the original 0x%0h", name, orig_got, orig_exp))
      end
    endtask

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      sw = new("sweep");
      sw.start(seqr());
      `uvm_info(get_type_name(), $sformatf("swept %0d atomics", sw.count), UVM_LOW)
      kat_count = 0;
      // Values are little-endian byte strings: byte j of init is at a+j.
      // ADD wraps: 0xFF + 1 = 0x00 in one byte.
      kat("add8_wrap", axi5_atop_load(AXI5_AOP_ADD), 32'hA000, 1, 'hFF, 'h01, '0, 'h00, 1, 32'hA000);
      // ADD, little-endian: bytes {00,FF} = 0xFF00; + 0x0001 = 0xFF01 = bytes {01,FF}.
      kat("add16_le", axi5_atop_load(AXI5_AOP_ADD), 32'hA010, 2, 'hFF00, 'h0001, '0, 'hFF01, 2, 32'hA010);
      // ADD, big-endian: bytes {00,FF} = 0x00FF; + 0x0001 = 0x0100 = bytes {01,00}.
      // The operand 0x0001 big-endian is bytes {00,01}.
      kat("add16_be", axi5_atop_load(AXI5_AOP_ADD, 1'b1), 32'hA020, 2, 'hFF00, 'h0001, '0, 'h0001, 2, 32'hA020);
      // SMAX of -128 (0x80) and 127 (0x7F) is 127; UMAX is 0x80.
      kat("smax8", axi5_atop_store(AXI5_AOP_SMAX), 32'hA030, 1, 'h80, 'h7F, '0, 'h7F, 1, 32'hA030);
      kat("umax8", axi5_atop_store(AXI5_AOP_UMAX), 32'hA040, 1, 'h80, 'h7F, '0, 'h80, 1, 32'hA040);
      // SMIN of -2 and 1 is -2; UMIN is 1 (32-bit, little-endian).
      kat("smin32", axi5_atop_load(AXI5_AOP_SMIN), 32'hA050, 4, 'hFFFF_FFFE, 'h0000_0001, '0, 'hFFFF_FFFE, 4, 32'hA050);
      kat("umin32", axi5_atop_load(AXI5_AOP_UMIN), 32'hA060, 4, 'hFFFF_FFFE, 'h0000_0001, '0, 'h0000_0001, 4, 32'hA060);
      // SMAX big-endian 16-bit: bytes {80,00} = 0x8000 (-32768) vs operand 0x0001 -> 0x0001 = bytes {00,01}.
      kat("smax16_be", axi5_atop_load(AXI5_AOP_SMAX, 1'b1), 32'hA070, 2, 'h0080, 'h0001, '0, 'h0100, 2, 32'hA070);
      // Bitwise ops ignore byte order.
      kat("clr16", axi5_atop_store(AXI5_AOP_CLR), 32'hA080, 2, 'hF0F0, 'h00FF, '0, 'hF000, 2, 32'hA080);
      kat("set16", axi5_atop_load(AXI5_AOP_SET), 32'hA090, 2, 'h00F0, 'h0F00, '0, 'h0FF0, 2, 32'hA090);
      kat("eor16_be", axi5_atop_load(AXI5_AOP_EOR, 1'b1), 32'hA0A0, 2, 'hFFFF, 'h0F0F, '0, 'hF0F0, 2, 32'hA0A0);
      // 64-bit ADD carries all the way: all ones + 1 = 0.
      kat("add64", axi5_atop_store(AXI5_AOP_ADD), 32'hA0B0, 8, 64'hFFFF_FFFF_FFFF_FFFF, 'h1, '0, 'h0, 8, 32'hA0B0);
      // Swap: memory takes the value, the original comes back.
      kat("swap64", AXI5_ATOP_SWAP, 32'hA0C0, 8, 64'h0123_4567_89AB_CDEF, 64'hFEDC_BA98_7654_3210, '0,
          64'hFEDC_BA98_7654_3210, 8, 32'hA0C0);
      // Compare, lower half (INCR): match writes the swap value.
      kat("cmp8_lo_hit", AXI5_ATOP_COMPARE, 32'hA0D0, 8, 'h1122_3344, 'hAABB_CCDD, 'h1122_3344, 'hAABB_CCDD, 4, 32'hA0D0);
      // Compare, upper half (WRAP): the swap value lands at AWADDR, the lower
      // half of the container is untouched.
      kat("cmp8_hi_hit", AXI5_ATOP_COMPARE, 32'hA0E4, 8, 'h5566_7788, 'h0102_0304, 'h5566_7788, 'h0102_0304, 4, 32'hA0E4);
      // Compare mismatch: memory keeps its value.
      kat("cmp8_miss", AXI5_ATOP_COMPARE, 32'hA0F0, 8, 'h1111_1111, 'h2222_2222, 'h3333_3333, 'h1111_1111, 4, 32'hA0F0);
      // Compare of 32 bytes (4 transfers on this 64-bit bus), upper half.
      kat("cmp32_hi_hit", AXI5_ATOP_COMPARE, 32'hA110, 32, 128'h0f0e0d0c0b0a09080706050403020100,
          128'hAAAA_BBBB_CCCC_DDDD_EEEE_FFFF_0000_1111, 128'h0f0e0d0c0b0a09080706050403020100,
          128'hAAAA_BBBB_CCCC_DDDD_EEEE_FFFF_0000_1111, 16, 32'hA110);
      phase.drop_objection(this);
    endtask
  endclass

  // Random atomics mixed with plain traffic, one at a time.
  class axi5_atomic_random_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_atomic_random_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.atomic_transactions = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("rand");
      q.num_ops = 400;
      q.span = 256;
      q.start(seqr());
      `uvm_info(get_type_name(), $sformatf("%0d ops, %0d atomics", q.issued, q.atomics), UVM_LOW)
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if (sb.sum_atomics < 100) `uvm_error(get_type_name(), $sformatf("only %0d atomics reached the scoreboard", sb.sum_atomics))
    endfunction
  endclass

  // Overlapping atomics and plain traffic on few IDs, with response
  // reordering and read interleaving.  The master must hold the A6.4.4 and
  // A5.2 ID rules; the assertions and the checker catch it if it does not.
  class axi5_atomic_pipelined_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_atomic_pipelined_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.atomic_transactions = 1'b1;
      c.unique_id_support   = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.master_pipelined = 1'b1;
      // A read must not pass an earlier write to the same bytes, or the
      // scoreboard cannot know which value it should see.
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
      q.num_ops = 500;
      // Pipelined, the sequence gives each request its own 32-byte slot, so
      // no two requests in flight touch the same bytes (their order would be
      // up to the interconnect, and the scoreboard could not know it).
      q.span = 4096;
      q.id_max = 3;
      q.idunq_pct = 30;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // A subordinate that does not support atomics answers them with an error
  // and still sends every R beat (A6.4.8).
  class axi5_atomic_unsupported_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_atomic_unsupported_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.atomic_transactions = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      // The link carries AWATOP; this subordinate component does not act on it.
      s.atomic_transactions = 1'b0;
      s.push_props_to_vif = 1'b0;
    endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      foreach (kinds[i]) begin
        axi5_atomic_seq#(ADDR_W, DATA_W, ID_W, USER_W) at;
        at = new("at");
        at.atop = kinds[i];
        at.addr = 32'hB000 + 64 * i;
        at.out_bytes = sizes[i];
        at.value = 'h1234;
        at.start(seqr());
        if (at.result.bresp != AXI5_RESP_SLVERR)
          `uvm_error(get_type_name(), $sformatf("%s: BRESP %0d, expected SLVERR", axi5_atop_name(kinds[i]), at.result.bresp))
        if (at.result.atomic_rresp.size() != at.result.num_r_beats())
          `uvm_error(get_type_name(), "wrong number of R beats")
        foreach (at.result.atomic_rresp[j])
          if (at.result.atomic_rresp[j] != AXI5_RESP_SLVERR)
            `uvm_error(get_type_name(), $sformatf("%s: R beat %0d RRESP %0d, expected SLVERR",
                                                 axi5_atop_name(kinds[i]), j, at.result.atomic_rresp[j]))
      end
      phase.drop_objection(this);
    endtask
    logic [5:0]  kinds[4] = '{6'b01_0_000, 6'b10_1_100, AXI5_ATOP_SWAP, AXI5_ATOP_COMPARE};
    int unsigned sizes[4] = '{4, 8, 2, 32};
    function void check_phase(uvm_phase phase);
      // No scoreboard traffic check: every transaction here is an error.
    endfunction
  endclass

  // ---------------------------------------------------------------------------
  // Unique ID, poison, parity, wakeup, trace, loopback
  // ---------------------------------------------------------------------------

  // AxIDUNQ on half the requests, two IDs, many in flight: the master has to
  // wait before reusing an ID (A5.2) and the slave must echo the flag.
  class axi5_unique_id_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_unique_id_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.unique_id_support = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.master_pipelined = 1'b1;
      // A read must not pass an earlier write to the same bytes, or the
      // scoreboard cannot know which value it should see.
      m.rw_order_mode = AXI5_RW_ORDER_RANGE_AWARE;
      m.max_outstanding_reads  = 6;
      m.max_outstanding_writes = 6;
      s.slave_reorder_b = 1'b1;
      s.slave_interleave_r = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("unq");
      q.pipelined = 1'b1;
      q.atomic_pct = 0;
      q.num_ops = 300;
      q.id_max = 1;
      q.idunq_pct = 50;
      q.span = 4096;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // Poison: random WPOISON, then directed granule cases.  The scoreboard
  // checks RPOISON against its image.
  class axi5_poison_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_poison_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.poison = 1'b1;
      c.atomic_transactions = 1'b1;
    endfunction

    task wr(logic [ADDR_W-1:0] a, logic [2:0] size, logic [DATA_W/8-1:0] strb, bit pz);
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
      it = new("wr");
      it.is_write = 1; it.addr = a; it.size = size; it.len = 0; it.burst = AXI5_BURST_INCR;
      it.allocate_payload();
      it.data[0] = {$urandom(), $urandom()};
      it.strb[0] = strb;
      it.poison[0] = pz;
      do_item(it);
    endtask

    task rd(logic [ADDR_W-1:0] a, output bit pz);
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
      it = new("rd");
      it.is_write = 0; it.addr = a; it.size = 3; it.len = 0; it.burst = AXI5_BURST_INCR;
      it.allocate_payload();
      do_item(it);
      pz = it.poison[0][0];
    endtask

    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      bit pz;
      phase.raise_objection(this);
      // Directed: a full poisoned write poisons the granule ...
      wr(32'hC000, 3, 8'hFF, 1'b1);
      rd(32'hC000, pz);
      if (!pz) `uvm_error(get_type_name(), "full poisoned write did not poison the granule")
      // ... a partial clean write leaves it poisoned ...
      wr(32'hC000, 3, 8'h0F, 1'b0);
      rd(32'hC000, pz);
      if (!pz) `uvm_error(get_type_name(), "partial clean write cleared the poison")
      // ... a full clean write clears it.
      wr(32'hC000, 3, 8'hFF, 1'b0);
      rd(32'hC000, pz);
      if (pz) `uvm_error(get_type_name(), "full clean write left the granule poisoned")
      // Random traffic with poison, atomics included.
      q = new("pz");
      q.num_ops = 300;
      q.poison_pct = 30;
      q.atomic_pct = 30;
      q.span = 256;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // WDATACHK and RDATACHK on every beat (A16.2, Odd_Parity_Byte_Data).
  class axi5_datachk_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_datachk_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.data_check = 1'b1;
      c.atomic_transactions = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("chk");
      q.num_ops = 300;
      q.atomic_pct = 30;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      for (int r = 23; r <= 33; r++)
        if (vif.kvips_axi5_hits[r] != 0) `uvm_error(get_type_name(), $sformatf("A%0d fired", r))
    endfunction
  endclass

  // AWAKEUP: idle gaps let it drop, the slave waits for it before READY, and
  // the master must raise it ahead of VALID (A14.1.1).
  class axi5_wakeup_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_wakeup_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.wakeup_signals = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.wakeup_lead_cycles = 2;
      m.wakeup_idle_cycles = 3;
      m.inter_txn_gap_min = 0;
      m.inter_txn_gap_max = 12;
      s.slave_wait_wakeup = 1'b1;
    endfunction
    int unsigned rises, valid_while_asleep;
    task watch();
      logic last;
      last = 1'b0;
      forever begin
        @(posedge vif.aclk);
        if (vif.awakeup && !last) rises++;
        if (!vif.awakeup && (vif.awvalid || vif.arvalid || vif.wvalid)) valid_while_asleep++;
        last = vif.awakeup;
      end
    endtask
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      fork watch(); join_none
      q = new("wk");
      q.num_ops = 150;
      q.atomic_pct = 0;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if (rises < 5) `uvm_error(get_type_name(), $sformatf("AWAKEUP rose only %0d times", rises))
      if (valid_while_asleep != 0)
        `uvm_error(get_type_name(), $sformatf("%0d cycles with a VALID high and AWAKEUP low", valid_while_asleep))
      `uvm_info(get_type_name(), $sformatf("AWAKEUP rose %0d times", rises), UVM_LOW)
    endfunction
  endclass

  // Trace and loopback with unequal widths (LOOP_W_WIDTH 5, LOOP_R_WIDTH 3),
  // atomics included so RLOOP must carry the low bits of AWLOOP (A12.4).
  // The trace echo is checked strictly here (A33 and the checker).
  class axi5_trace_loop_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_trace_loop_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.trace_signals = 1'b1;
      c.atomic_transactions = 1'b1;
      c.loop_w_width = 5;
      c.loop_r_width = 3;
      c.trace_echo_strict = 1'b1;
    endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_axi5_trace_checks_on = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("tl");
      q.num_ops = 300;
      q.atomic_pct = 30;
      q.trace_pct = 50;
      q.random_loop = 1'b1;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
  endclass

  // Everything at once, pipelined, with coverage: every AXI5 bin must be hit.
  class axi5_all_features_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_all_features_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.master_pipelined = 1'b1;
      // A read must not pass an earlier write to the same bytes, or the
      // scoreboard cannot know which value it should see.
      m.rw_order_mode = AXI5_RW_ORDER_RANGE_AWARE;
      m.max_outstanding_reads  = 8;
      m.max_outstanding_writes = 8;
      m.coverage_enable = 1'b1;
      s.slave_reorder_b = 1'b1;
      s.slave_interleave_r = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      axi5_atomic_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W) sw;
      phase.raise_objection(this);
      q = new("all");
      q.pipelined = 1'b1;
      q.num_ops = 800;
      q.atomic_pct = 40;
      q.idunq_pct = 25;
      q.trace_pct = 50;
      q.poison_pct = 20;
      q.random_loop = 1'b1;
      q.span = 4096;
      q.start(seqr());
      // The sweep closes the atomic size and op bins.
      sw = new("sweep");
      sw.pipelined = 1'b1;
      sw.base_addr = 32'h1_0000;
      sw.start(seqr());
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      string cps[$];
      super.check_phase(phase);
      cps = '{"atomic_kind", "atomic_op", "atomic_endian", "atomic_kind_bytes", "atomic_compare_half",
              "atomic_beats", "idunq", "poison", "trace", "loop"};
      foreach (cps[i]) begin
        int unsigned nb, nh;
        env.agents[0].monitor.kcov.cp_counts(cps[i], nb, nh);
        if ((nb == 0) || (nh != nb))
          `uvm_error(get_type_name(), $sformatf("coverpoint %s: %0d of %0d bins hit", cps[i], nh, nb))
      end
    endfunction
  endclass


  // ---------------------------------------------------------------------------
  // AXI5 extensions: RME, MEC, NSAID, PBHA, SUBSYSID, MPAM, untranslated
  // transactions (v1..v4), 3-bit responses with TRANSFAULT, Busy, QoS accept.
  // Random pipelined traffic with legal attributes from axi5_ext_gen; each
  // test must close the coverpoints of the features it turns on.
  // ---------------------------------------------------------------------------
  class axi5_ext_base_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_ext_base_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    int unsigned num_ops = 600;
    int unsigned transfault_pct = 0;
    int unsigned pri_pct = 25;
    string       cps[$];
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.master_pipelined = 1'b1;
      // A read must not pass an earlier write to the same bytes, or the
      // scoreboard cannot know which value it should see.
      m.rw_order_mode = AXI5_RW_ORDER_RANGE_AWARE;
      m.max_outstanding_reads  = 8;
      m.max_outstanding_writes = 8;
      m.coverage_enable = 1'b1;
      s.slave_reorder_b = 1'b1;
      s.slave_interleave_r = 1'b1;
      s.slave_transfault_pct = transfault_pct;
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      axi5_ext_gen#(ADDR_W, DATA_W, ID_W, USER_W) g;
      phase.raise_objection(this);
      g = new("gen");
      g.cfg = mcfg();
      g.pri_pct = pri_pct;
      q = new("ext");
      q.pipelined = 1'b1;
      q.num_ops = num_ops;
      q.atomic_pct = mcfg().atomic_transactions ? 30 : 0;
      q.idunq_pct = mcfg().unique_id_support ? 25 : 0;
      q.trace_pct = mcfg().trace_signals ? 50 : 0;
      q.poison_pct = mcfg().poison ? 20 : 0;
      q.random_loop = (mcfg().loop_w_width != 0);
      q.random_qos = 1'b1;
      q.span = 4096;
      q.ext_gen = g;
      q.start(seqr());
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      foreach (cps[i]) begin
        int unsigned nb, nh;
        env.agents[0].monitor.kcov.cp_counts(cps[i], nb, nh);
        if ((nb == 0) || (nh != nb))
          `uvm_error(get_type_name(), $sformatf("coverpoint %s: %0d of %0d bins hit", cps[i], nh, nb))
      end
    endfunction
  endclass

  // RME with MEC, NSAID, PBHA, SUBSYSID_WIDTH 5 and MPAM_9_1 (12 bits with RME).
  class axi5_ext_attrs_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_ext_attrs_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      cps = '{"pas", "mecid", "nsaid", "pbha", "subsysid", "mpam"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.rme_support = 1'b1;
      c.mec_support = 1'b1;
      c.nsaid_support = 1'b1;
      c.pbha_support = 1'b1;
      c.subsysid_width = 5;
      c.mpam_support = 9;
    endfunction
  endclass

  // Untranslated transactions v1: AxMMUATST for the ATST flow, SID 16 bits,
  // SSID 8 bits, no RME (one-bit SECSID).
  class axi5_untranslated_v1_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_untranslated_v1_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      cps = '{"secsid", "ssidv", "flow"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.untranslated = 1;
      c.mmuflow_present = 1'b1;
      c.sid_width = 16;
      c.ssid_width = 8;
    endfunction
  endclass

  // v2: AxMMUFLOW with all four flows, 3-bit responses, and TRANSFAULT for a
  // third of the PRI-flow requests.  RME gives the Realm stream context.
  class axi5_untranslated_v2_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_untranslated_v2_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      transfault_pct = 33;
      cps = '{"secsid", "ssidv", "flow", "transfault", "pas"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.untranslated = 2;
      c.mmuflow_present = 1'b1;
      c.rme_support = 1'b1;
      c.sid_width = 32;
      c.ssid_width = 20;
    endfunction
  endclass

  // v4: AxMMUVALID mixes translated and untranslated requests; the master
  // keeps them on different IDs while in flight (A13.7).  With MEC and NSAID.
  class axi5_untranslated_v4_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_untranslated_v4_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      transfault_pct = 33;
      cps = '{"mmu", "secsid", "ssidv", "flow", "transfault", "pas", "mecid", "nsaid"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.untranslated = 4;
      c.mmuflow_present = 1'b1;
      c.rme_support = 1'b1;
      c.mec_support = 1'b1;
      c.nsaid_support = 1'b1;
      c.sid_width = 24;
      c.ssid_width = 12;
    endfunction
  endclass

  // Busy (random levels) and QoS accept: the slave moves VAxQOSACCEPT every
  // 5 cycles; the master holds a request below it for up to 3 cycles.
  class axi5_busy_qos_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_busy_qos_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      cps = '{"busy", "qos_accept"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.busy_support = 1'b1;
      c.qos_accept = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      super.tune(m, s);
      m.master_qos_accept_wait = 3;
      s.slave_busy_random = 1'b1;
      s.slave_qos_accept_period = 5;
      s.slave_qos_accept_max = 4'd12;
    endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if (env.agents[0].m_drv.qos_held_cycles == 0)
        `uvm_error(get_type_name(), "the master never held a request for QoS accept")
    endfunction
  endclass

  // Every AXI5 feature KVIPS supports at once, untranslated v4.
  class axi5_all_ext_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_all_ext_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      num_ops = 1000;
      transfault_pct = 25;
      cps = '{"atomic_kind", "idunq", "poison", "trace", "loop", "pas", "mecid", "nsaid", "pbha",
              "subsysid", "mpam", "mmu", "secsid", "ssidv", "flow", "transfault", "busy", "qos_accept",
              "parity_all"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.enable_all_axi5(8);
      c.enable_all_ext(4);
      c.parity_all = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      super.tune(m, s);
      m.master_qos_accept_wait = 3;
      s.slave_busy_random = 1'b1;
      s.slave_qos_accept_period = 5;
      s.slave_qos_accept_max = 4'd12;
    endfunction
  endclass

  // ---------------------------------------------------------------------------
  // Fault injection: the slave breaks one AXI5 rule; the assertion, the
  // protocol checker and (where it applies) the scoreboard must all see it.
  // ---------------------------------------------------------------------------
  class axi5_expected_error_catcher extends uvm_report_catcher;
    string ids[$];
    int unsigned caught;
    function new(string name = "axi5_expected_error_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      if (get_severity() inside {UVM_ERROR, UVM_WARNING}) begin
        foreach (ids[i]) begin
          if (get_id() == ids[i]) begin
            caught++;
            set_severity(UVM_INFO);
            set_message({"[expected] ", get_message()});
            return THROW;
          end
        end
      end
      return THROW;
    endfunction
  endclass

  class axi5_fault_base_test extends axi5_feat_base_test;
    `uvm_component_utils(axi5_fault_base_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    int unsigned rule;
    logic [15:0] fault;
    axi5_expected_error_catcher catcher;
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      m.master_pipelined = 1'b1;
      // A read must not pass an earlier write to the same bytes, or the
      // scoreboard cannot know which value it should see.
      m.rw_order_mode = AXI5_RW_ORDER_RANGE_AWARE;
      m.max_outstanding_reads  = 4;
      m.max_outstanding_writes = 4;
      m.trace_echo_strict = 1'b1;
      s.slave_axi5_fault = fault;
    endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_axi5_expect_rule = rule;
      vif.kvips_axi5_trace_checks_on = 1'b1;
      catcher = new();
      catcher.ids = '{"AXI5_CHK", "AXI5_SCB", "AXI5_MDRV", "AXI5_MON"};
      uvm_report_cb::add(null, catcher);
    endfunction
    task run_phase(uvm_phase phase);
      axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W) q;
      phase.raise_objection(this);
      q = new("f");
      q.pipelined = 1'b1;
      q.num_ops = 60;
      q.atomic_pct = 50;
      q.allow_store = 1'b0;   // every atomic gets read data
      q.idunq_pct = 50;
      q.trace_pct = 50;
      q.random_loop = 1'b1;
      q.span = 4096;
      if (mcfg().untranslated != 0) begin
        q.ext_gen = new("gen");
        q.ext_gen.cfg = mcfg();
        q.ext_gen.pri_pct = 100;
      end
      q.start(seqr());
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      for (int r = 1; r < 64; r++)
        if ((r != rule) && (vif.kvips_axi5_hits[r] != 0))
          `uvm_error(get_type_name(), $sformatf("assertion A%0d also fired", r))
      if (vif.kvips_axi5_hits[rule] == 0) `uvm_error(get_type_name(), $sformatf("assertion A%0d did not fire", rule))
      if (catcher.caught == 0) `uvm_error(get_type_name(), "the protocol checker reported nothing")
      `uvm_info(get_type_name(), $sformatf("A%0d fired %0d time(s); %0d checker/scoreboard reports caught",
                                           rule, vif.kvips_axi5_hits[rule], catcher.caught), UVM_LOW)
    endfunction
  endclass

`define AXI5_FAULT_TEST(NAME, RULE, FAULT) \
  class NAME extends axi5_fault_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); super.new(name, parent); rule = RULE; fault = FAULT; endfunction \
  endclass

// A fault test whose link also has the extension features PROPS sets up.
`define AXI5_FAULT_EXT_TEST(NAME, RULE, FAULT, PROPS) \
  class NAME extends axi5_fault_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); super.new(name, parent); rule = RULE; fault = FAULT; endfunction \
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c); \
      c.enable_all_axi5(8); PROPS \
    endfunction \
  endclass

  `AXI5_FAULT_TEST(axi5_fault_bloop_test,     30, 8'h01)
  `AXI5_FAULT_TEST(axi5_fault_rloop_test,     30, 8'h02)
  `AXI5_FAULT_TEST(axi5_fault_bidunq_test,    29, 8'h04)
  `AXI5_FAULT_TEST(axi5_fault_ridunq_test,    29, 8'h08)
  `AXI5_FAULT_TEST(axi5_fault_rdatachk_test,  31, 8'h10)
  `AXI5_FAULT_TEST(axi5_fault_trace_test,     33, 8'h20)
  // TRANSFAULT for requests that did not use the PRI flow; TRANSFAULT on the
  // first beat only of a PRI read; BBUSY/RBUSY without Busy_Support;
  // VAxQOSACCEPT without QoS_Accept.
  `AXI5_FAULT_EXT_TEST(axi5_fault_transfault_test,         43, 16'h0080, c.untranslated = 4; c.mmuflow_present = 1;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_transfault_partial_test, 44, 16'h0100, c.untranslated = 2; c.mmuflow_present = 1;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_busy_test,               45, 16'h0200, )
  `AXI5_FAULT_EXT_TEST(axi5_fault_qos_accept_test,         46, 16'h0400, )
  // Check_Type = Odd_Parity_Byte_All with every feature: a wrong check signal
  // from the slave (RVALIDCHK, BRESPCHK, RIDCHK) or from the master
  // (AWADDRCHK, WSTRBCHK, ARLENCHK).
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_ctl_test, 47, 16'h2000, c.enable_all_ext(4); c.parity_all = 1;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_b_test,   50, 16'h0800, c.enable_all_ext(4); c.parity_all = 1;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_r_test,   52, 16'h1000, c.enable_all_ext(4); c.parity_all = 1;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_aw_test,  48, 16'h0000, c.enable_all_ext(4); c.parity_all = 1; c.master_parity_fault = 3'b001;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_w_test,   49, 16'h0000, c.enable_all_ext(4); c.parity_all = 1; c.master_parity_fault = 3'b010;)
  `AXI5_FAULT_EXT_TEST(axi5_fault_parity_ar_test,  51, 16'h0000, c.enable_all_ext(4); c.parity_all = 1; c.master_parity_fault = 3'b100;)

  // Odd_Parity_Byte_All with every other feature on: every check signal is
  // driven and checked; no rule may fire.
  class axi5_parity_all_test extends axi5_ext_base_test;
    `uvm_component_utils(axi5_parity_all_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      transfault_pct = 20;
      cps = '{"parity_all"};
    endfunction
    virtual function void set_props(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) c);
      c.enable_all_axi5(8);
      c.enable_all_ext(4);
      c.parity_all = 1'b1;
    endfunction
    virtual function void tune(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m,
                               axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s);
      super.tune(m, s);
      s.slave_qos_accept_period = 5;
      s.slave_qos_accept_max = 4'd12;
      m.master_qos_accept_wait = 3;
    endfunction
  endclass

  // One R beat short needs an atomic with more than one R beat: an
  // AtomicCompare of 32 bytes on this 64-bit bus returns 2.
  class axi5_fault_atomic_r_short_test extends axi5_fault_base_test;
    `uvm_component_utils(axi5_fault_atomic_r_short_test)
    function new(string name, uvm_component parent); super.new(name, parent); rule = 20; fault = 8'h40; endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      for (int i = 0; i < 3; i++) begin
        axi5_atomic_seq#(ADDR_W, DATA_W, ID_W, USER_W) at;
        at = new("at");
        at.pipelined = 1'b1;
        at.atop = AXI5_ATOP_COMPARE;
        at.addr = 32'hD000 + 64 * i;
        at.out_bytes = 32;
        at.id = 4'(i);
        at.start(seqr());
      end
      phase.drop_objection(this);
    endtask
  endclass
