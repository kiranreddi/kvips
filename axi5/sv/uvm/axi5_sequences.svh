//------------------------------------------------------------------------------
// AXI5 Sequences
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_SEQUENCES_SVH
`define KVIPS_AXI5_SEQUENCES_SVH

`ifdef VERILATOR
  /* verilator lint_off WIDTHEXPAND */
  /* verilator lint_off WIDTHTRUNC */
`endif

class axi5_base_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_sequence #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W));

  `uvm_object_param_utils(axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_base_seq");
    super.new(name);
  endfunction

endclass

// Sequence wrapper to send a pre-constructed item on a sequencer.
class axi5_item_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) item;

  `uvm_object_param_utils(axi5_item_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_item_seq");
    super.new(name);
  endfunction

  task body();
    if (item == null) `uvm_fatal(get_type_name(), "item is null")
    req = item;
    start_item(req);
    finish_item(req);
  endtask

endclass

// Directed single-beat response checks.  These are deliberately small
// building blocks for decode/error-rate tests and integration environments.
class axi5_write_expect_resp_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = '0;
  rand logic [ID_W-1:0] id = '0;
  rand axi5_resp_e expected_bresp = AXI5_RESP_OKAY;

  `uvm_object_param_utils(axi5_write_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_write_expect_resp_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
    wr = new("wr");
    wr.is_write = 1'b1;
    wr.id = id;
    wr.addr = addr;
    wr.len = '0;
    wr.size = $clog2(DATA_W/8);
    wr.burst = AXI5_BURST_INCR;
    wr.user = '0;
    wr.allocate_payload();
    wr.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) wr.data[0] = $urandom();
    wr.strb[0] = '1;
    start_item(wr);
    finish_item(wr);
    if (wr.bresp != expected_bresp) begin
      `uvm_fatal(get_type_name(), $sformatf("Expected BRESP=%0d, got %0d", expected_bresp, wr.bresp))
    end
  endtask
endclass

class axi5_read_expect_resp_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = '0;
  rand logic [ID_W-1:0] id = '0;
  rand axi5_resp_e expected_rresp = AXI5_RESP_OKAY;

  `uvm_object_param_utils(axi5_read_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_read_expect_resp_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
    rd = new("rd");
    rd.is_write = 1'b0;
    rd.id = id;
    rd.addr = addr;
    rd.len = '0;
    rd.size = $clog2(DATA_W/8);
    rd.burst = AXI5_BURST_INCR;
    rd.user = '0;
    rd.allocate_payload();
    start_item(rd);
    finish_item(rd);
    if ((rd.rresp.size() != 1) || (rd.rresp[0] != expected_rresp)) begin
      `uvm_fatal(get_type_name(), $sformatf("Expected RRESP=%0d, got %0d", expected_rresp,
        (rd.rresp.size() == 0) ? -1 : int'(rd.rresp[0])))
    end
  endtask
endclass

class axi5_phase_api_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);
  localparam int STRB_W = DATA_W/8;
  rand logic [ADDR_W-1:0] base_addr = 32'hD000;
  `uvm_object_param_utils(axi5_phase_api_seq#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_phase_api_seq"); super.new(name); endfunction
  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
    axi5_addr_phase_item#(ADDR_W, DATA_W, ID_W, USER_W) aw;
    axi5_addr_phase_item#(ADDR_W, DATA_W, ID_W, USER_W) ar;
    axi5_ready_ctrl_item#(ADDR_W, DATA_W, ID_W, USER_W) ready;
    wr = new("phase_wr");
    aw = new("aw");
    aw.is_write = 1'b1; aw.id = '0; aw.addr = base_addr; aw.len = 8'd3;
    aw.size = $clog2(STRB_W); aw.burst = AXI5_BURST_INCR; aw.user = '0;
    aw.apply_to(wr);
    for (int unsigned i = 0; i < wr.num_beats(); i++) begin
      axi5_wdata_beat_item#(ADDR_W, DATA_W, ID_W, USER_W) beat;
      beat = new($sformatf("wbeat_%0d", i));
      beat.beat_index = i;
      beat.data = 32'hCAFE0000 + i;
      beat.strb = '1;
      beat.apply_to(wr);
    end
    ready = new("aw_delay");
    ready.channel = AXI5_READY_AW; ready.low_min = 1; ready.low_max = 1;
    ready.apply_to_txn(wr);
    start_item(wr); finish_item(wr);
    if (wr.bresp != AXI5_RESP_OKAY) `uvm_fatal(get_type_name(), "Phase API write failed")

    rd = new("phase_rd");
    ar = new("ar");
    ar.is_write = 1'b0; ar.id = '0; ar.addr = base_addr; ar.len = 8'd3;
    ar.size = $clog2(STRB_W); ar.burst = AXI5_BURST_INCR; ar.user = '0;
    ar.apply_to(rd);
    start_item(rd); finish_item(rd);
    for (int unsigned i = 0; i < rd.num_beats(); i++) begin
      if (rd.rresp[i] != AXI5_RESP_OKAY || rd.data[i] != (32'hCAFE0000 + i)) begin
        `uvm_fatal(get_type_name(), $sformatf("Phase API readback failed at beat %0d", i))
      end
    end
  endtask
endclass

class axi5_write_readback_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand int unsigned num_txns = 50;
  rand int unsigned max_len  = 7; // AXI len is beats-1
  rand bit          enable_wrap  = 1'b1;
  rand bit          enable_fixed = 1'b1;
  rand bit          enable_incr  = 1'b1;
  rand bit          enable_narrow = 1'b1;
  rand bit          enable_random_id = 1'b0;
  // When using the KVIPS pipelined master driver, the driver completes items
  // immediately and returns results via the sequencer response queue.
  // Set this to 1 to drain expected responses at the end of the sequence.
  bit               collect_responses = 1'b0;
  // Random AxPROT, AxQOS, AxREGION and a legal AxCACHE on each pair (the
  // read copies the write's values).  Off: all zero, as before.
  bit               randomize_sideband = 1'b0;

  rand logic [ADDR_W-1:0] base_addr = 32'h1000;

  `uvm_object_param_utils(axi5_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_write_readback_seq");
    super.new(name);
  endfunction

  function automatic axi5_burst_e pick_burst();
    axi5_burst_e choices[$];
    if (enable_incr)  choices.push_back(AXI5_BURST_INCR);
    if (enable_fixed) choices.push_back(AXI5_BURST_FIXED);
    if (enable_wrap)  choices.push_back(AXI5_BURST_WRAP);
    if (choices.size() == 0) return AXI5_BURST_INCR;
    return choices[$urandom_range(0, choices.size()-1)];
  endfunction

  function automatic int unsigned pick_len(axi5_burst_e burst, int unsigned max_len);
    int unsigned cap;
    int unsigned choices[$];
    cap = max_len;
    if (cap > 255) cap = 255;
    if ((burst == AXI5_BURST_FIXED) || (burst == AXI5_BURST_WRAP)) begin
      if (cap > 15) cap = 15;
    end
    if (burst == AXI5_BURST_WRAP) begin
      if (1 <= cap)  choices.push_back(1);
      if (3 <= cap)  choices.push_back(3);
      if (7 <= cap)  choices.push_back(7);
      if (15 <= cap) choices.push_back(15);
      if (choices.size() == 0) return 1;
      return choices[$urandom_range(0, choices.size()-1)];
    end
    if (cap == 0) return 0;
    return $urandom_range(0, cap);
  endfunction

  function automatic int unsigned pick_size();
    int unsigned max_size = $clog2(DATA_W/8);
    if (!enable_narrow) return max_size;
    return $urandom_range(0, max_size);
  endfunction

  task body();
    for (int unsigned t = 0; t < num_txns; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      int unsigned size;
      axi5_burst_e burst;
      int unsigned len;

      size  = pick_size();
      burst = pick_burst();
      len   = pick_len(burst, max_len);

      // Write
      wr = new($sformatf("wr_%0d", t));
      wr.is_write = 1;
      wr.id       = enable_random_id ? $urandom() : '0;
      wr.len      = len[7:0];
      wr.size     = size[2:0];
      wr.burst    = burst;
      wr.user     = '0;
      if (randomize_sideband) begin
        logic [3:0] legal_cache[$];
        legal_cache = '{4'h0, 4'h1, 4'h2, 4'h3, 4'h6, 4'h7, 4'hA, 4'hB, 4'hE, 4'hF};
        wr.prot   = 3'($urandom);
        wr.qos    = 4'($urandom);
        wr.region = 4'($urandom);
        wr.cache  = legal_cache[$urandom_range(legal_cache.size() - 1, 0)];
      end
      // Pick an address that stays within a 4KB window for this burst.
      begin
        longint unsigned bus_bytes;
        longint unsigned bytes_per_beat;
        longint unsigned total_bytes;
        longint unsigned base4k;
        longint unsigned max_off;
        longint unsigned off;
        longint unsigned a;
        bus_bytes      = (DATA_W/8);
        bytes_per_beat = longint'(1) << size;
        total_bytes    = (longint'(len) + 1) * bytes_per_beat;
        base4k         = (longint'(base_addr) & ~longint'(12'hFFF));
        max_off        = (total_bytes >= 4096) ? 0 : (4096 - total_bytes);
        off            = (max_off == 0) ? 0 : $urandom_range(0, int'(max_off));
        // Align to transfer size
        off            = (off / bytes_per_beat) * bytes_per_beat;
        a              = base4k + off + longint'(t) * bus_bytes;
        // Re-align into 4KB window if t term pushed us over the max offset
        off            = (a & 12'hFFF);
        if ((off + total_bytes) > 4096) begin
          off = (max_off / bytes_per_beat) * bytes_per_beat;
          a   = base4k + off;
        end
        // Additional WRAP alignment to the wrap container
        if (burst == AXI5_BURST_WRAP) begin
          longint unsigned container;
          container = total_bytes;
          if (container != 0) a = (a / container) * container;
        end
        wr.addr = a[ADDR_W-1:0];
      end
      wr.allocate_payload();
      for (int unsigned i = 0; i < wr.num_beats(); i++) begin
        wr.data[i] = {$urandom(), $urandom()};
        if (DATA_W <= 32) wr.data[i] = $urandom();
        // Generate legal WSTRB for the transfer size and address lane.
        begin
          int unsigned bus_bytes;
          int unsigned bytes_per_beat;
          longint unsigned beat_a;
          int unsigned lane;
          bus_bytes      = (DATA_W/8);
          bytes_per_beat = (1 << size);
          if (bytes_per_beat >= bus_bytes) begin
            wr.strb[i] = '1;
          end else begin
            beat_a = axi5_beat_addr(longint'(wr.addr), size, len, burst, i);
            lane   = int'(beat_a % bus_bytes);
            wr.strb[i] = (((1 << bytes_per_beat) - 1) << lane);
          end
        end
      end

      start_item(wr);
      finish_item(wr);

      // Read back (same burst shape)
      rd = new($sformatf("rd_%0d", t));
      rd.is_write = 0;
      rd.id       = wr.id;
      rd.addr     = wr.addr;
      rd.len      = wr.len;
      rd.size     = wr.size;
      rd.burst    = wr.burst;
      rd.user     = wr.user;
      if (randomize_sideband) begin
        rd.prot   = wr.prot;
        rd.qos    = wr.qos;
        rd.region = wr.region;
        rd.cache  = wr.cache;
      end
      rd.allocate_payload();

      start_item(rd);
      finish_item(rd);
    end

    if (collect_responses) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
      for (int unsigned i = 0; i < (2 * num_txns); i++) begin
        get_response(rsp);
      end
    end
  endtask

endclass

class axi5_write_burst_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] start_addr = '0;
  rand int unsigned       num_txns   = 10;
  rand int unsigned       max_len    = 7; // len is beats-1
  rand logic [ID_W-1:0]   id         = '0;

  `uvm_object_param_utils(axi5_write_burst_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_write_burst_seq");
    super.new(name);
  endfunction

  task body();
    for (int unsigned t = 0; t < num_txns; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr;
      tr = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create($sformatf("wr_%0d", t));
      start_item(tr);
      if (!tr.randomize() with {
        is_write == 1;
        id       == local::id;
        addr     == local::start_addr + t*(DATA_W/8);
        len      inside {[0:local::max_len]};
        size     == $clog2(DATA_W/8);
        burst    == AXI5_BURST_INCR;
        user     == '0;
      }) `uvm_fatal(get_name(), "Randomize failed for write burst")
      tr.allocate_payload();
      for (int unsigned i = 0; i < tr.num_beats(); i++) begin
        tr.data[i] = {$urandom(), $urandom()};
        if (DATA_W <= 32) tr.data[i] = $urandom();
        tr.strb[i] = '1;
      end
      finish_item(tr);
    end
  endtask

endclass

class axi5_read_burst_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] start_addr = '0;
  rand int unsigned       num_txns   = 10;
  rand int unsigned       max_len    = 7;
  rand logic [ID_W-1:0]   id         = '0;

  `uvm_object_param_utils(axi5_read_burst_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_read_burst_seq");
    super.new(name);
  endfunction

  task body();
    for (int unsigned t = 0; t < num_txns; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr;
      tr = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create($sformatf("rd_%0d", t));
      start_item(tr);
      if (!tr.randomize() with {
        is_write == 0;
        id       == local::id;
        addr     == local::start_addr + t*(DATA_W/8);
        len      inside {[0:local::max_len]};
        size     == $clog2(DATA_W/8);
        burst    == AXI5_BURST_INCR;
        user     == '0;
      }) `uvm_fatal(get_name(), "Randomize failed for read burst")
      tr.allocate_payload();
      finish_item(tr);
    end
  endtask

endclass

// Pipelined stress: dispatch many transactions without waiting for completion,
// then drain responses from the sequencer response queue.
class axi5_pipelined_stress_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;

  rand int unsigned num_pairs = 50;
  rand int unsigned max_len   = 31;
  rand logic [ADDR_W-1:0] base_addr = 32'h1000;
  rand bit enable_wrap  = 1'b1;
  rand bit enable_fixed = 1'b1;
  rand bit enable_incr  = 1'b1;
  rand bit enable_narrow = 1'b1;

  `uvm_object_param_utils(axi5_pipelined_stress_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_pipelined_stress_seq");
    super.new(name);
  endfunction

  function automatic axi5_burst_e pick_burst();
    axi5_burst_e choices[$];
    if (enable_incr)  choices.push_back(AXI5_BURST_INCR);
    if (enable_fixed) choices.push_back(AXI5_BURST_FIXED);
    if (enable_wrap)  choices.push_back(AXI5_BURST_WRAP);
    if (choices.size() == 0) return AXI5_BURST_INCR;
    return choices[$urandom_range(0, choices.size()-1)];
  endfunction

  function automatic int unsigned pick_len(axi5_burst_e burst, int unsigned max_len_in);
    int unsigned cap;
    int unsigned choices[$];
    cap = max_len_in;
    if (cap > 255) cap = 255;
    if ((burst == AXI5_BURST_FIXED) || (burst == AXI5_BURST_WRAP)) begin
      if (cap > 15) cap = 15;
    end
    if (burst == AXI5_BURST_WRAP) begin
      if (1 <= cap)  choices.push_back(1);
      if (3 <= cap)  choices.push_back(3);
      if (7 <= cap)  choices.push_back(7);
      if (15 <= cap) choices.push_back(15);
      if (choices.size() == 0) return 1;
      return choices[$urandom_range(0, choices.size()-1)];
    end
    if (cap == 0) return 0;
    return $urandom_range(0, cap);
  endfunction

  function automatic int unsigned pick_size();
    int unsigned max_size = $clog2(DATA_W/8);
    if (!enable_narrow) return max_size;
    return $urandom_range(0, max_size);
  endfunction

  task body();
    int unsigned num_writes;
    int unsigned num_reads;
    int unsigned wr_rsp_seen;
    int unsigned rd_rsp_seen;
    bit stop_rsp_drain;
    bit rsp_drain_done;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wrs[$];
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;

    num_writes = num_pairs;
    num_reads  = num_pairs;
    wr_rsp_seen = 0;
    rd_rsp_seen = 0;
    stop_rsp_drain = 0;
    rsp_drain_done = 0;

    // Background drain of responses to avoid sequencer response queue overflow.
    fork
      begin : rsp_drain
        int unsigned total_needed;
        total_needed = num_writes + num_reads;
        while (!stop_rsp_drain && ((wr_rsp_seen + rd_rsp_seen) < total_needed)) begin
          get_response(rsp);
          if (rsp == null) continue;
          if (rsp.is_write) wr_rsp_seen++;
          else              rd_rsp_seen++;
        end
        rsp_drain_done = 1'b1;
      end
    join_none

    // Phase 1: issue many writes (multi-outstanding), drain write responses.
    for (int unsigned t = 0; t < num_writes; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      int unsigned size;
      axi5_burst_e burst;
      int unsigned len;
      logic [ID_W-1:0] id;

      size  = pick_size();
      burst = pick_burst();
      len   = pick_len(burst, max_len);
      id    = $urandom();

      wr = new($sformatf("wr_%0d", t));
      wr.is_write = 1;
      wr.id       = id;
      wr.len      = len[7:0];
      wr.size     = size[2:0];
      wr.burst    = burst;
      wr.user     = '0;
      wr.addr     = base_addr + t*(DATA_W/8);
      // Reuse the same legality shaping as axi5_write_readback_seq.
      begin
        longint unsigned bytes_per_beat;
        longint unsigned total_bytes;
        longint unsigned base4k;
        longint unsigned max_off;
        longint unsigned off;
        longint unsigned a;
        bytes_per_beat = longint'(1) << size;
        total_bytes    = (longint'(len) + 1) * bytes_per_beat;
        base4k         = (longint'(wr.addr) & ~longint'(12'hFFF));
        max_off        = (total_bytes >= 4096) ? 0 : (4096 - total_bytes);
        off            = (max_off == 0) ? 0 : $urandom_range(0, int'(max_off));
        off            = (off / bytes_per_beat) * bytes_per_beat;
        a              = base4k + off;
        if (burst == AXI5_BURST_WRAP) begin
          longint unsigned container;
          container = total_bytes;
          if (container != 0) a = (a / container) * container;
        end
        wr.addr = a[ADDR_W-1:0];
      end
      wr.allocate_payload();
      for (int unsigned i = 0; i < wr.num_beats(); i++) begin
        wr.data[i] = {$urandom(), $urandom()};
        if (DATA_W <= 32) wr.data[i] = $urandom();
        begin
          int unsigned bus_bytes;
          int unsigned bytes_per;
          longint unsigned beat_a;
          int unsigned lane;
          bus_bytes = (DATA_W/8);
          bytes_per = (1 << size);
          if (bytes_per >= bus_bytes) begin
            wr.strb[i] = '1;
          end else begin
            beat_a = axi5_beat_addr(longint'(wr.addr), size, len, burst, i);
            lane   = int'(beat_a % bus_bytes);
            wr.strb[i] = (((1 << bytes_per) - 1) << lane);
          end
        end
      end

      start_item(wr);
      finish_item(wr);

      wrs.push_back(wr);
    end

    wait (wr_rsp_seen >= num_writes);

    // Phase 2: issue reads after all writes completed (readback correctness),
    // drain read responses.
    for (int unsigned t = 0; t < num_reads; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      logic [ID_W-1:0] id;

      id    = $urandom();

      rd = new($sformatf("rd_%0d", t));
      rd.is_write = 0;
      rd.id       = id;
      rd.user     = '0;
      rd.addr     = wrs[t].addr;
      rd.len      = wrs[t].len;
      rd.size     = wrs[t].size;
      rd.burst    = wrs[t].burst;
      rd.allocate_payload();

      start_item(rd);
      finish_item(rd);
    end

    wait (rd_rsp_seen >= num_reads);
    stop_rsp_drain = 1'b1;
    wait (rsp_drain_done);
  endtask

endclass

// Directed sequence: sweep legal SIZE values and byte lanes, write then readback.
class axi5_lane_sweep_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;

  rand logic [ADDR_W-1:0] base_addr = 32'h2000;
  rand logic [ID_W-1:0]   id        = '0;

  `uvm_object_param_utils(axi5_lane_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_lane_sweep_seq");
    super.new(name);
  endfunction

  task body();
    int unsigned max_size = $clog2(STRB_W);
    for (int unsigned s = 0; s <= max_size; s++) begin
      int unsigned bytes_per = (1 << s);
      int unsigned lanes = (bytes_per >= STRB_W) ? 1 : (STRB_W / bytes_per);
      for (int unsigned lane = 0; lane < lanes; lane++) begin
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
        logic [STRB_W-1:0] strb_mask;
        logic [DATA_W-1:0] data_word;
        logic [ADDR_W-1:0] addr;

        addr = (base_addr / STRB_W) * STRB_W;
        addr = addr + (lane * bytes_per);
        strb_mask = (bytes_per >= STRB_W)
          ? '1
          : ((((1 << bytes_per) - 1) << (lane * bytes_per)));

        data_word = '0;
        for (int unsigned b = 0; b < STRB_W; b++) begin
          if (strb_mask[b]) data_word[8*b +: 8] = (8'hA0 + b[7:0]);
        end

        wr = new($sformatf("wr_s%0d_lane%0d", s, lane));
        wr.is_write = 1'b1;
        wr.id       = id;
        wr.addr     = addr;
        wr.len      = 8'd0;
        wr.size     = s[2:0];
        wr.burst    = AXI5_BURST_INCR;
        wr.user     = '0;
        wr.allocate_payload();
        wr.data[0] = data_word;
        wr.strb[0] = strb_mask;
        start_item(wr);
        finish_item(wr);

        rd = new($sformatf("rd_s%0d_lane%0d", s, lane));
        rd.is_write = 1'b0;
        rd.id       = id;
        rd.addr     = addr;
        rd.len      = 8'd0;
        rd.size     = s[2:0];
        rd.burst    = AXI5_BURST_INCR;
        rd.user     = '0;
        rd.allocate_payload();
        start_item(rd);
        finish_item(rd);
      end
    end
  endtask

endclass

// Directed WSTRB patterns, including a zero-strobe write.  Each pattern uses
// a separate bus word so the expected value is unambiguous and byte-accurate.
class axi5_strobe_patterns_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;
  rand logic [ADDR_W-1:0] base_addr = 32'h3000;
  rand logic [ID_W-1:0]   id        = '0;

  `uvm_object_param_utils(axi5_strobe_patterns_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_strobe_patterns_seq");
    super.new(name);
  endfunction

  task body();
    logic [STRB_W-1:0] masks[$];
    logic [STRB_W-1:0] alternating;
    alternating = '0;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      if ((b % 2) == 0) alternating[b] = 1'b1;
    end
    masks.push_back('1);
    masks.push_back(alternating);
    masks.push_back(~alternating);
    masks.push_back('0);

    foreach (masks[p]) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      logic [DATA_W-1:0] expected;
      logic [ADDR_W-1:0] addr;

      expected = '0;
      for (int unsigned b = 0; b < STRB_W; b++) begin
        if (masks[p][b]) expected[8*b +: 8] = 8'h40 + p + b;
      end
      addr = base_addr + p*STRB_W;

      wr = new($sformatf("strobe_wr_%0d", p));
      wr.is_write = 1'b1; wr.id = id; wr.addr = addr; wr.len = 8'd0;
      wr.size = $clog2(STRB_W); wr.burst = AXI5_BURST_INCR; wr.user = '0;
      wr.allocate_payload(); wr.data[0] = expected; wr.strb[0] = masks[p];
      start_item(wr); finish_item(wr);

      rd = new($sformatf("strobe_rd_%0d", p));
      rd.is_write = 1'b0; rd.id = id; rd.addr = addr; rd.len = 8'd0;
      rd.size = $clog2(STRB_W); rd.burst = AXI5_BURST_INCR; rd.user = '0;
      rd.allocate_payload(); start_item(rd); finish_item(rd);
      if (rd.rresp.size() != 1 || rd.rresp[0] != AXI5_RESP_OKAY)
        `uvm_fatal(get_type_name(), $sformatf("WSTRB response failed for pattern %0d", p))
      if (rd.data[0] !== expected)
        `uvm_fatal(get_type_name(), $sformatf("WSTRB mismatch pattern=%0d exp=0x%0h got=0x%0h", p, expected, rd.data[0]))
    end
  endtask
endclass

// Directed unaligned byte transfers.  The address intentionally moves across
// lanes while each transfer remains a legal one-byte AXI transfer.
class axi5_unaligned_byte_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;
  rand logic [ADDR_W-1:0] base_addr = 32'h5000;
  rand logic [ID_W-1:0]   id        = '0;

  `uvm_object_param_utils(axi5_unaligned_byte_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_unaligned_byte_seq");
    super.new(name);
  endfunction

  task body();
    for (int unsigned lane = 0; lane < STRB_W; lane++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      logic [ADDR_W-1:0] addr;
      logic [7:0] value;
      value = 8'h90 + lane;
      // Use a new bus word per lane; the byte offset within that word is
      // intentionally unaligned relative to the bus width.
      addr = base_addr + lane*STRB_W + lane;

      wr = new($sformatf("unaligned_wr_%0d", lane));
      wr.is_write = 1'b1; wr.id = id; wr.addr = addr; wr.len = 8'd0;
      wr.size = 3'd0; wr.burst = AXI5_BURST_INCR; wr.user = '0;
      wr.allocate_payload(); wr.data[0] = '0;
      wr.data[0][8*lane +: 8] = value;
      wr.strb[0] = '0;
      wr.strb[0][lane] = 1'b1;
      start_item(wr); finish_item(wr);

      rd = new($sformatf("unaligned_rd_%0d", lane));
      rd.is_write = 1'b0; rd.id = id; rd.addr = addr; rd.len = 8'd0;
      rd.size = 3'd0; rd.burst = AXI5_BURST_INCR; rd.user = '0;
      rd.allocate_payload(); start_item(rd); finish_item(rd);
      if (rd.rresp.size() != 1 || rd.rresp[0] != AXI5_RESP_OKAY)
        `uvm_fatal(get_type_name(), $sformatf("Unaligned response failed lane=%0d", lane))
      begin
        logic [DATA_W-1:0] expected;
        expected = '0;
        expected[8*lane +: 8] = value;
        if (rd.data[0] !== expected)
        `uvm_fatal(get_type_name(), $sformatf("Unaligned mismatch lane=%0d exp=0x%0h got=0x%0h", lane,
          expected, rd.data[0]))
      end
    end
  endtask
endclass

// Same-ID pipelined traffic is intentionally separate from random-ID stress:
// it makes the specification's per-ID response ordering requirement observable.
class axi5_same_id_pipeline_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;
  rand int unsigned num_txns = 32;
  rand logic [ADDR_W-1:0] base_addr = 32'h7000;
  rand logic [ID_W-1:0]   id = '0;

  `uvm_object_param_utils(axi5_same_id_pipeline_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_same_id_pipeline_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wrs[$];
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
    int unsigned seen;
    set_response_queue_depth(-1);
    seen = 0;
    fork
      begin
        while (seen < num_txns) begin
          get_response(rsp);
          if (rsp != null) seen++;
        end
      end
    join_none

    for (int unsigned i = 0; i < num_txns; i++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      wr = new($sformatf("same_id_wr_%0d", i));
      wr.is_write = 1'b1; wr.id = id; wr.addr = base_addr + i*STRB_W;
      wr.len = 8'd0; wr.size = $clog2(STRB_W); wr.burst = AXI5_BURST_INCR; wr.user = '0;
      wr.allocate_payload(); wr.data[0] = {$urandom(), $urandom()};
      if (DATA_W <= 32) wr.data[0] = $urandom();
      wr.strb[0] = '1;
      start_item(wr); finish_item(wr); wrs.push_back(wr);
    end
    wait (seen == num_txns);

    seen = 0;
    fork
      begin
        while (seen < num_txns) begin
          get_response(rsp);
          if (rsp != null) seen++;
        end
      end
    join_none
    foreach (wrs[i]) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      rd = new($sformatf("same_id_rd_%0d", i));
      rd.is_write = 1'b0; rd.id = id; rd.addr = wrs[i].addr; rd.len = 8'd0;
      rd.size = wrs[i].size; rd.burst = wrs[i].burst; rd.user = '0;
      rd.allocate_payload(); start_item(rd); finish_item(rd);
    end
    wait (seen == num_txns);
  endtask
endclass

// Reset-recovery sequence.  The pre-reset writes are intentionally independent
// of the post-reset checks: reset-aborted requests must not be treated as
// successful architectural writes.
class axi5_reset_recovery_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;
  rand int unsigned num_pre_reset = 64;
  rand int unsigned num_post_reset = 8;
  rand logic [ADDR_W-1:0] pre_base_addr = 32'h22000;
  rand logic [ADDR_W-1:0] post_base_addr = 32'h24000;

  `uvm_object_param_utils(axi5_reset_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_reset_recovery_seq");
    super.new(name);
  endfunction

  task automatic drain_responses(input int unsigned target, output int unsigned aborted);
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
    aborted = 0;
    for (int unsigned i = 0; i < target; i++) begin
      get_response(rsp);
      if ((rsp != null) && rsp.reset_aborted) aborted++;
    end
  endtask

  task body();
    int unsigned aborted;
    set_response_queue_depth(-1);

    for (int unsigned i = 0; i < num_pre_reset; i++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      wr = new($sformatf("pre_reset_wr_%0d", i));
      wr.is_write = 1'b1;
      wr.id = i[ID_W-1:0];
      wr.addr = pre_base_addr + i*STRB_W;
      wr.len = 8'd0;
      wr.size = $clog2(STRB_W);
      wr.burst = AXI5_BURST_INCR;
      wr.user = '0;
      wr.allocate_payload();
      wr.data[0] = {$urandom(), $urandom()};
      if (DATA_W <= 32) wr.data[0] = $urandom();
      wr.strb[0] = '1;
      start_item(wr);
      finish_item(wr);
    end

    drain_responses(num_pre_reset, aborted);
    if (aborted == 0) begin
      `uvm_fatal(get_type_name(), "Reset recovery test did not observe any aborted request")
    end

    // Verify that traffic can resume after reset without depending on the
    // state of any request that was interrupted.
    for (int unsigned i = 0; i < num_post_reset; i++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      wr = new($sformatf("post_reset_wr_%0d", i));
      wr.is_write = 1'b1;
      wr.id = i + 8'h8;
      wr.addr = post_base_addr + i*STRB_W;
      wr.len = 8'd0;
      wr.size = $clog2(STRB_W);
      wr.burst = AXI5_BURST_INCR;
      wr.user = '0;
      wr.allocate_payload();
      wr.data[0] = 64'h5A00_0000 + i;
      if (DATA_W <= 32) wr.data[0] = 32'h5A00_0000 + i;
      wr.strb[0] = '1;
      start_item(wr);
      finish_item(wr);
    end
    drain_responses(num_post_reset, aborted);

    for (int unsigned i = 0; i < num_post_reset; i++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      rd = new($sformatf("post_reset_rd_%0d", i));
      rd.is_write = 1'b0;
      rd.id = i + 8'h8;
      rd.addr = post_base_addr + i*STRB_W;
      rd.len = 8'd0;
      rd.size = $clog2(STRB_W);
      rd.burst = AXI5_BURST_INCR;
      rd.user = '0;
      rd.allocate_payload();
      start_item(rd);
      finish_item(rd);
    end
    drain_responses(num_post_reset, aborted);
  endtask
endclass

// Directed sequence: corner cases around burst length extremes and 4KB boundaries.
class axi5_corner_case_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] base_addr = 32'h10000;

  `uvm_object_param_utils(axi5_corner_case_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_corner_case_seq");
    super.new(name);
  endfunction

  function automatic logic [ADDR_W-1:0] pick_edge_addr(
    input logic [ADDR_W-1:0] base4k,
    input int unsigned       size,
    input int unsigned       len,
    input axi5_burst_e       burst
  );
    longint unsigned bytes_per_beat;
    longint unsigned total_bytes;
    longint unsigned max_off;
    longint unsigned off;
    longint unsigned a;

    bytes_per_beat = longint'(1) << size;
    total_bytes    = axi5_total_bytes(size, len);
    // Park the burst at the end of the 4KB window without crossing.
    max_off = (total_bytes >= 4096) ? 0 : (4096 - total_bytes);
    off     = (max_off / bytes_per_beat) * bytes_per_beat;
    a       = longint'(base4k) + off;

    if (burst == AXI5_BURST_WRAP) begin
      longint unsigned container;
      container = total_bytes;
      if (container != 0) a = (a / container) * container;
    end

    return a[ADDR_W-1:0];
  endfunction

  task body();
    logic [ADDR_W-1:0] base4k;
    base4k = logic'(longint'(base_addr) & ~longint'(12'hFFF));

    // 1) Max INCR length (256 beats) at smallest size, aligned at 4KB base.
    begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      wr = new("wr_incr_256beat");
      wr.is_write = 1;
      wr.id       = '0;
      wr.addr     = base4k;
      wr.len      = 8'd255;
      wr.size     = 3'd0; // 1 byte
      wr.burst    = AXI5_BURST_INCR;
      wr.lock     = 1'b0;
      wr.user     = '0;
      wr.allocate_payload();
      for (int unsigned i = 0; i < wr.num_beats(); i++) begin
        wr.data[i] = {$urandom(), $urandom()};
        if (DATA_W <= 32) wr.data[i] = $urandom();
        wr.strb[i] = '1;
      end
      start_item(wr);
      finish_item(wr);

      rd = new("rd_incr_256beat");
      rd.is_write = 0;
      rd.id       = wr.id;
      rd.addr     = wr.addr;
      rd.len      = wr.len;
      rd.size     = wr.size;
      rd.burst    = wr.burst;
      rd.lock     = wr.lock;
      rd.user     = wr.user;
      rd.allocate_payload();
      start_item(rd);
      finish_item(rd);
    end

    // 2) Edge-of-4KB addressing for different burst types/sizes.
    begin
      axi5_burst_e bursts[$];
      bursts.push_back(AXI5_BURST_INCR);
      bursts.push_back(AXI5_BURST_FIXED);
      bursts.push_back(AXI5_BURST_WRAP);
      foreach (bursts[i]) begin
        axi5_burst_e burst;
        int unsigned size;
        int unsigned len;
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
        burst = bursts[i];
        size  = $urandom_range(0, $clog2(DATA_W/8));
        len   = (burst == AXI5_BURST_INCR) ? 15 : 7;
        if (burst == AXI5_BURST_WRAP) len = 15;

        wr = new($sformatf("wr_edge_%0d", i));
        wr.is_write = 1;
        wr.id       = logic'(i[ID_W-1:0]);
        wr.len      = len[7:0];
        wr.size     = size[2:0];
        wr.burst    = burst;
        wr.addr     = pick_edge_addr(base4k, size, len, burst);
        wr.lock     = 1'b0;
        wr.user     = '0;
        wr.allocate_payload();
        for (int unsigned b = 0; b < wr.num_beats(); b++) begin
          wr.data[b] = {$urandom(), $urandom()};
          if (DATA_W <= 32) wr.data[b] = $urandom();
          wr.strb[b] = '1;
        end
        start_item(wr);
        finish_item(wr);

        rd = new($sformatf("rd_edge_%0d", i));
        rd.is_write = 0;
        rd.id       = wr.id;
        rd.addr     = wr.addr;
        rd.len      = wr.len;
        rd.size     = wr.size;
        rd.burst    = wr.burst;
        rd.lock     = wr.lock;
        rd.user     = wr.user;
        rd.allocate_payload();
        start_item(rd);
        finish_item(rd);
      end
    end
  endtask

endclass

class axi5_exclusive_basic_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h2000;
  rand logic [ID_W-1:0]   id   = '0;

  `uvm_object_param_utils(axi5_exclusive_basic_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_exclusive_basic_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr0;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exrd;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exwr;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;

    // Seed memory at addr.
    wr0 = new("wr0");
    wr0.is_write = 1'b1;
    wr0.lock     = 1'b0;
    wr0.id       = id;
    wr0.addr     = addr;
    wr0.len      = 8'd0;
    wr0.size     = $clog2(DATA_W/8);
    wr0.burst    = AXI5_BURST_INCR;
    wr0.user     = '0;
    wr0.allocate_payload();
    wr0.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) wr0.data[0] = $urandom();
    wr0.strb[0] = '1;
    start_item(wr0);
    finish_item(wr0);

    // Exclusive read establishes reservation; expect EXOKAY.
    exrd = new("exrd");
    exrd.is_write = 1'b0;
    exrd.lock     = 1'b1;
    exrd.id       = id;
    exrd.addr     = addr;
    exrd.len      = 8'd0;
    exrd.size     = $clog2(DATA_W/8);
    exrd.burst    = AXI5_BURST_INCR;
    exrd.user     = '0;
    exrd.allocate_payload();
    start_item(exrd);
    finish_item(exrd);
    if (exrd.rresp.size() != 1) `uvm_fatal(get_type_name(), "Exclusive read unexpected rresp size")
    if (exrd.rresp[0] != AXI5_RESP_EXOKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive read expected EXOKAY, got %0d", exrd.rresp[0]))
    end

    // Exclusive write should succeed and return EXOKAY.
    exwr = new("exwr");
    exwr.is_write = 1'b1;
    exwr.lock     = 1'b1;
    exwr.id       = id;
    exwr.addr     = addr;
    exwr.len      = 8'd0;
    exwr.size     = $clog2(DATA_W/8);
    exwr.burst    = AXI5_BURST_INCR;
    exwr.user     = '0;
    exwr.allocate_payload();
    exwr.data[0] = ~wr0.data[0];
    exwr.strb[0] = '1;
    start_item(exwr);
    finish_item(exwr);
    if (exwr.bresp != AXI5_RESP_EXOKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive write expected EXOKAY, got %0d", exwr.bresp))
    end

    // Read back and check the new value landed.
    rd = new("rd");
    rd.is_write = 1'b0;
    rd.lock     = 1'b0;
    rd.id       = id;
    rd.addr     = addr;
    rd.len      = 8'd0;
    rd.size     = $clog2(DATA_W/8);
    rd.burst    = AXI5_BURST_INCR;
    rd.user     = '0;
    rd.allocate_payload();
    start_item(rd);
    finish_item(rd);
    if (rd.data.size() != 1) `uvm_fatal(get_type_name(), "Readback unexpected data size")
    if (rd.data[0] != exwr.data[0]) begin
      `uvm_fatal(get_type_name(), $sformatf("Readback mismatch exp=0x%0h got=0x%0h", exwr.data[0], rd.data[0]))
    end
  endtask

endclass

class axi5_exclusive_fail_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h3000;
  rand logic [ID_W-1:0]   id   = '0;

  `uvm_object_param_utils(axi5_exclusive_fail_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_exclusive_fail_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr0;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exrd;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr1;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exwr;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;

    // Seed.
    wr0 = new("wr0");
    wr0.is_write = 1'b1;
    wr0.lock     = 1'b0;
    wr0.id       = id;
    wr0.addr     = addr;
    wr0.len      = 8'd0;
    wr0.size     = $clog2(DATA_W/8);
    wr0.burst    = AXI5_BURST_INCR;
    wr0.user     = '0;
    wr0.allocate_payload();
    wr0.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) wr0.data[0] = $urandom();
    wr0.strb[0] = '1;
    start_item(wr0);
    finish_item(wr0);

    // Exclusive read reservation.
    exrd = new("exrd");
    exrd.is_write = 1'b0;
    exrd.lock     = 1'b1;
    exrd.id       = id;
    exrd.addr     = addr;
    exrd.len      = 8'd0;
    exrd.size     = $clog2(DATA_W/8);
    exrd.burst    = AXI5_BURST_INCR;
    exrd.user     = '0;
    exrd.allocate_payload();
    start_item(exrd);
    finish_item(exrd);
    if (exrd.rresp.size() != 1) `uvm_fatal(get_type_name(), "Exclusive read unexpected rresp size")
    if (exrd.rresp[0] != AXI5_RESP_EXOKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive read expected EXOKAY, got %0d", exrd.rresp[0]))
    end

    // Intervening normal write to the same location invalidates the reservation.
    wr1 = new("wr1");
    wr1.is_write = 1'b1;
    wr1.lock     = 1'b0;
    wr1.id       = id;
    wr1.addr     = addr;
    wr1.len      = 8'd0;
    wr1.size     = $clog2(DATA_W/8);
    wr1.burst    = AXI5_BURST_INCR;
    wr1.user     = '0;
    wr1.allocate_payload();
    wr1.data[0] = ~wr0.data[0];
    wr1.strb[0] = '1;
    start_item(wr1);
    finish_item(wr1);

    // Exclusive write should fail (OKAY) and must not update memory.
    exwr = new("exwr");
    exwr.is_write = 1'b1;
    exwr.lock     = 1'b1;
    exwr.id       = id;
    exwr.addr     = addr;
    exwr.len      = 8'd0;
    exwr.size     = $clog2(DATA_W/8);
    exwr.burst    = AXI5_BURST_INCR;
    exwr.user     = '0;
    exwr.allocate_payload();
    exwr.data[0] = 64'hDEADBEEF_DEADBEEF;
    if (DATA_W <= 32) exwr.data[0] = 32'hDEADBEEF;
    exwr.strb[0] = '1;
    start_item(exwr);
    finish_item(exwr);
    if (exwr.bresp != AXI5_RESP_OKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive write expected OKAY (fail), got %0d", exwr.bresp))
    end

    // Read back should still be wr1's value.
    rd = new("rd");
    rd.is_write = 1'b0;
    rd.lock     = 1'b0;
    rd.id       = id;
    rd.addr     = addr;
    rd.len      = 8'd0;
    rd.size     = $clog2(DATA_W/8);
    rd.burst    = AXI5_BURST_INCR;
    rd.user     = '0;
    rd.allocate_payload();
    start_item(rd);
    finish_item(rd);
    if (rd.data.size() != 1) `uvm_fatal(get_type_name(), "Readback unexpected data size")
    if (rd.data[0] != wr1.data[0]) begin
      `uvm_fatal(get_type_name(), $sformatf("Readback mismatch exp=0x%0h got=0x%0h", wr1.data[0], rd.data[0]))
    end
  endtask

endclass

class axi5_exclusive_cross_id_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h3800;

  `uvm_object_param_utils(axi5_exclusive_cross_id_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_exclusive_cross_id_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) seed, exrd, other_wr, exwr, rd;
    logic [DATA_W-1:0] seed_data;

    seed = new("seed");
    seed.is_write = 1'b1; seed.id = '0; seed.addr = addr; seed.len = 0;
    seed.size = $clog2(DATA_W/8); seed.burst = AXI5_BURST_INCR;
    seed.allocate_payload(); seed.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) seed.data[0] = $urandom();
    seed.strb[0] = '1; seed_data = seed.data[0];
    start_item(seed); finish_item(seed);

    exrd = new("exrd");
    exrd.is_write = 1'b0; exrd.lock = 1'b1; exrd.id = 1; exrd.addr = addr;
    exrd.len = 0; exrd.size = $clog2(DATA_W/8); exrd.burst = AXI5_BURST_INCR;
    exrd.allocate_payload(); start_item(exrd); finish_item(exrd);
    if (exrd.rresp[0] != AXI5_RESP_EXOKAY)
      `uvm_fatal(get_type_name(), "Cross-ID exclusive read did not reserve")

    // A normal write from a different ID must invalidate the reservation.
    other_wr = new("other_wr");
    other_wr.is_write = 1'b1; other_wr.id = 2; other_wr.addr = addr;
    other_wr.len = 0; other_wr.size = $clog2(DATA_W/8); other_wr.burst = AXI5_BURST_INCR;
    other_wr.allocate_payload(); other_wr.data[0] = ~seed_data; other_wr.strb[0] = '1;
    start_item(other_wr); finish_item(other_wr);

    exwr = new("exwr");
    exwr.is_write = 1'b1; exwr.lock = 1'b1; exwr.id = 1; exwr.addr = addr;
    exwr.len = 0; exwr.size = $clog2(DATA_W/8); exwr.burst = AXI5_BURST_INCR;
    exwr.allocate_payload(); exwr.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) exwr.data[0] = $urandom();
    exwr.strb[0] = '1; start_item(exwr); finish_item(exwr);
    if (exwr.bresp != AXI5_RESP_OKAY)
      `uvm_fatal(get_type_name(), "Cross-ID invalidation did not fail exclusive write")

    rd = new("rd");
    rd.is_write = 1'b0; rd.id = 3; rd.addr = addr; rd.len = 0;
    rd.size = $clog2(DATA_W/8); rd.burst = AXI5_BURST_INCR;
    rd.allocate_payload(); start_item(rd); finish_item(rd);
    if (rd.data[0] != other_wr.data[0])
      `uvm_fatal(get_type_name(), "Cross-ID invalidating write was not retained")
  endtask
endclass

class axi5_nonpipelined_reset_recovery_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  `uvm_object_param_utils(axi5_nonpipelined_reset_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_nonpipelined_reset_recovery_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) pre, post, rd;
    pre = new("pre_reset_long_write");
    pre.is_write = 1'b1; pre.id = 0; pre.addr = 32'h3A000; pre.len = 8'd255;
    pre.size = $clog2(DATA_W/8); pre.burst = AXI5_BURST_INCR;
    pre.w_beat_gap_cycles = 1; pre.allocate_payload();
    for (int unsigned i = 0; i < pre.num_beats(); i++) begin
      pre.data[i] = DATA_W'(i + 32'h12340000);
      pre.strb[i] = '1;
    end
    start_item(pre); finish_item(pre);
    if (!pre.reset_aborted)
      `uvm_fatal(get_type_name(), "Non-pipelined reset did not mark the interrupted item")

    post = new("post_reset_write");
    post.is_write = 1'b1; post.id = 1; post.addr = 32'h3B000; post.len = 0;
    post.size = $clog2(DATA_W/8); post.burst = AXI5_BURST_INCR;
    post.allocate_payload(); post.data[0] = '0; post.data[0][15:0] = 16'h55AA; post.strb[0] = '1;
    start_item(post); finish_item(post);
    if (post.reset_aborted || post.timeout_aborted)
      `uvm_fatal(get_type_name(), "Post-reset write did not complete")

    rd = new("post_reset_read");
    rd.is_write = 1'b0; rd.id = 1; rd.addr = post.addr; rd.len = 0;
    rd.size = post.size; rd.burst = AXI5_BURST_INCR; rd.allocate_payload();
    start_item(rd); finish_item(rd);
    if (rd.data[0] != post.data[0])
      `uvm_fatal(get_type_name(), "Post-reset readback mismatch")
  endtask
endclass

class axi5_timeout_recovery_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  `uvm_object_param_utils(axi5_timeout_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_timeout_recovery_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
    wr = new("timeout_write");
    wr.is_write = 1'b1; wr.id = 0; wr.addr = 32'h3C000; wr.len = 0;
    wr.size = $clog2(DATA_W/8); wr.burst = AXI5_BURST_INCR;
    wr.allocate_payload(); wr.data[0] = '0; wr.data[0][15:0] = 16'h1234; wr.strb[0] = '1;
    start_item(wr); finish_item(wr);
    if (!wr.timeout_aborted)
      `uvm_fatal(get_type_name(), "Timeout recovery did not complete the item")
  endtask
endclass

class axi5_sideband_policy_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  `uvm_object_param_utils(axi5_sideband_policy_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_sideband_policy_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr, rd;
    wr = new("sideband_wr");
    wr.is_write = 1'b1; wr.id = 0; wr.addr = 32'h3D000; wr.len = 0;
    wr.size = $clog2(DATA_W/8); wr.burst = AXI5_BURST_INCR;
    wr.cache = 4; wr.prot = 3; wr.qos = 1; wr.region = 1; wr.allocate_payload();
    wr.data[0] = '0; wr.data[0][15:0] = 16'hABCD; wr.strb[0] = '1;
    start_item(wr); finish_item(wr);

    rd = new("sideband_rd");
    rd.is_write = 1'b0; rd.id = 0; rd.addr = wr.addr; rd.len = 0;
    rd.size = wr.size; rd.burst = AXI5_BURST_INCR;
    rd.cache = wr.cache; rd.prot = wr.prot; rd.qos = wr.qos; rd.region = wr.region;
    rd.allocate_payload(); start_item(rd); finish_item(rd);
    if (rd.data[0] != wr.data[0])
      `uvm_fatal(get_type_name(), "Sideband-policy readback mismatch")
  endtask
endclass

class axi5_error_write_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h4000;
  rand logic [ID_W-1:0]   id   = '0;
  rand axi5_resp_e        expected_bresp = AXI5_RESP_DECERR;

  `uvm_object_param_utils(axi5_error_write_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_error_write_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd0;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr_err;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
    logic [DATA_W-1:0] baseline;

    // Capture baseline value (read path must not be error-injected for this test).
    rd0 = new("rd0");
    rd0.is_write = 1'b0;
    rd0.lock     = 1'b0;
    rd0.id       = id;
    rd0.addr     = addr;
    rd0.len      = 8'd0;
    rd0.size     = $clog2(DATA_W/8);
    rd0.burst    = AXI5_BURST_INCR;
    rd0.user     = '0;
    rd0.allocate_payload();
    start_item(rd0);
    finish_item(rd0);
    if (rd0.data.size() != 1) `uvm_fatal(get_type_name(), "Baseline read unexpected data size")
    baseline = rd0.data[0];

    // Error-injected write must not update memory.
    wr_err = new("wr_err");
    wr_err.is_write = 1'b1;
    wr_err.lock     = 1'b0;
    wr_err.id       = id;
    wr_err.addr     = addr;
    wr_err.len      = 8'd0;
    wr_err.size     = $clog2(DATA_W/8);
    wr_err.burst    = AXI5_BURST_INCR;
    wr_err.user     = '0;
    wr_err.allocate_payload();
    wr_err.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) wr_err.data[0] = $urandom();
    wr_err.strb[0] = '1;
    start_item(wr_err);
    finish_item(wr_err);
    if (wr_err.bresp != expected_bresp) begin
      `uvm_fatal(get_type_name(), $sformatf("Expected BRESP=%0d for error write, got %0d", expected_bresp, wr_err.bresp))
    end

    rd = new("rd");
    rd.is_write = 1'b0;
    rd.lock     = 1'b0;
    rd.id       = id;
    rd.addr     = addr;
    rd.len      = 8'd0;
    rd.size     = $clog2(DATA_W/8);
    rd.burst    = AXI5_BURST_INCR;
    rd.user     = '0;
    rd.allocate_payload();
    start_item(rd);
    finish_item(rd);
    if (rd.data.size() != 1) `uvm_fatal(get_type_name(), "Readback unexpected data size")
    if (rd.data[0] != baseline) begin
      `uvm_fatal(get_type_name(), $sformatf("Error-write readback mismatch exp=0x%0h got=0x%0h", baseline, rd.data[0]))
    end
  endtask

endclass

class axi5_error_read_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h5000;
  rand logic [ID_W-1:0]   id   = '0;
  rand axi5_resp_e        expected_rresp = AXI5_RESP_DECERR;

  `uvm_object_param_utils(axi5_error_read_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_error_read_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr0;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd_err;

    // Seed memory (writes should be non-error for this test).
    wr0 = new("wr0");
    wr0.is_write = 1'b1;
    wr0.lock     = 1'b0;
    wr0.id       = id;
    wr0.addr     = addr;
    wr0.len      = 8'd0;
    wr0.size     = $clog2(DATA_W/8);
    wr0.burst    = AXI5_BURST_INCR;
    wr0.user     = '0;
    wr0.allocate_payload();
    wr0.data[0] = {$urandom(), $urandom()};
    if (DATA_W <= 32) wr0.data[0] = $urandom();
    wr0.strb[0] = '1;
    start_item(wr0);
    finish_item(wr0);

    // Read should return injected error response.
    rd_err = new("rd_err");
    rd_err.is_write = 1'b0;
    rd_err.lock     = 1'b0;
    rd_err.id       = id;
    rd_err.addr     = addr;
    rd_err.len      = 8'd0;
    rd_err.size     = $clog2(DATA_W/8);
    rd_err.burst    = AXI5_BURST_INCR;
    rd_err.user     = '0;
    rd_err.allocate_payload();
    start_item(rd_err);
    finish_item(rd_err);
    if (rd_err.rresp.size() != 1) `uvm_fatal(get_type_name(), "Error read unexpected rresp size")
    if (rd_err.rresp[0] != expected_rresp) begin
      `uvm_fatal(get_type_name(), $sformatf("Expected RRESP=%0d for error read, got %0d", expected_rresp, rd_err.rresp[0]))
    end
  endtask

endclass

class axi5_incr_256b_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand int unsigned num_txns = 6;
  rand logic [ADDR_W-1:0] base_addr = 32'h6000;
  bit full_length = 1'b0;  // 1: every burst is 256 beats (default: random 1..256)

  `uvm_object_param_utils(axi5_incr_256b_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_incr_256b_seq");
    super.new(name);
  endfunction

  task body();
    for (int unsigned t = 0; t < num_txns; t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      int unsigned len;
      int unsigned size;

      size = $clog2(DATA_W/8);
      len  = full_length ? 255 : $urandom_range(0, 255);

      wr = new($sformatf("wr_%0d", t));
      wr.is_write = 1'b1;
      wr.lock     = 1'b0;
      wr.id       = t[ID_W-1:0];
      wr.len      = len[7:0];
      wr.size     = size[2:0];
      wr.burst    = AXI5_BURST_INCR;
      wr.user     = '0;
      // Keep within a 4KB region
      begin
        longint unsigned bytes_per_beat;
        longint unsigned total_bytes;
        longint unsigned base4k;
        longint unsigned max_off;
        longint unsigned off;
        longint unsigned a;
        bytes_per_beat = longint'(1) << size;
        total_bytes    = (longint'(len) + 1) * bytes_per_beat;
        base4k         = (longint'(base_addr) & ~longint'(12'hFFF));
        max_off        = (total_bytes >= 4096) ? 0 : (4096 - total_bytes);
        off            = (max_off == 0) ? 0 : $urandom_range(0, int'(max_off));
        off            = (off / bytes_per_beat) * bytes_per_beat;
        a              = base4k + off;
        wr.addr        = a[ADDR_W-1:0];
      end
      wr.allocate_payload();
      for (int unsigned i = 0; i < wr.num_beats(); i++) begin
        wr.data[i] = {$urandom(), $urandom()};
        if (DATA_W <= 32) wr.data[i] = $urandom();
        wr.strb[i] = '1;
      end
      start_item(wr);
      finish_item(wr);

      rd = new($sformatf("rd_%0d", t));
      rd.is_write = 1'b0;
      rd.lock     = 1'b0;
      rd.id       = wr.id;
      rd.addr     = wr.addr;
      rd.len      = wr.len;
      rd.size     = wr.size;
      rd.burst    = wr.burst;
      rd.user     = wr.user;
      rd.allocate_payload();
      start_item(rd);
      finish_item(rd);
    end
  endtask

endclass

class axi5_exclusive_illegal_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  rand logic [ADDR_W-1:0] addr = 32'h7000;
  rand logic [ID_W-1:0]   id   = '0;

  `uvm_object_param_utils(axi5_exclusive_illegal_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_exclusive_illegal_seq");
    super.new(name);
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exrd;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) exwr;
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;

    // Exclusive read with parameters exceeding the configured slave max-bytes
    // should return OKAY (i.e. treated as non-exclusive by the slave model).
    exrd = new("exrd");
    exrd.is_write = 1'b0;
    exrd.lock     = 1'b1;
    exrd.id       = id;
    exrd.addr     = addr;
    exrd.len      = 8'd15;
    exrd.size     = $clog2(DATA_W/8);
    exrd.burst    = AXI5_BURST_INCR;
    exrd.user     = '0;
    exrd.allocate_payload();
    start_item(exrd);
    finish_item(exrd);
    if (exrd.rresp.size() == 0) `uvm_fatal(get_type_name(), "Exclusive read illegal: missing rresp")
    if (exrd.rresp[0] != AXI5_RESP_OKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive read illegal expected OKAY, got %0d", exrd.rresp[0]))
    end

    // Exclusive write should return OKAY and must not update memory.
    exwr = new("exwr");
    exwr.is_write = 1'b1;
    exwr.lock     = 1'b1;
    exwr.id       = id;
    exwr.addr     = addr;
    exwr.len      = 8'd15;
    exwr.size     = $clog2(DATA_W/8);
    exwr.burst    = AXI5_BURST_INCR;
    exwr.user     = '0;
    exwr.allocate_payload();
    for (int unsigned i = 0; i < exwr.num_beats(); i++) begin
      exwr.data[i] = {$urandom(), $urandom()};
      if (DATA_W <= 32) exwr.data[i] = $urandom();
      exwr.strb[i] = '1;
    end
    start_item(exwr);
    finish_item(exwr);
    if (exwr.bresp != AXI5_RESP_OKAY) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive write illegal expected OKAY, got %0d", exwr.bresp))
    end

    // Readback should be zeros (default slave init) as exclusive write should not commit.
    rd = new("rd");
    rd.is_write = 1'b0;
    rd.lock     = 1'b0;
    rd.id       = id;
    rd.addr     = addr;
    rd.len      = 8'd0;
    rd.size     = $clog2(DATA_W/8);
    rd.burst    = AXI5_BURST_INCR;
    rd.user     = '0;
    rd.allocate_payload();
    start_item(rd);
    finish_item(rd);
    if (rd.data.size() != 1) `uvm_fatal(get_type_name(), "Readback unexpected data size")
    if (rd.data[0] !== '0) begin
      `uvm_fatal(get_type_name(), $sformatf("Exclusive illegal write committed unexpectedly got=0x%0h", rd.data[0]))
    end
  endtask

endclass

class axi5_concurrent_rw_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);

  localparam int STRB_W = DATA_W/8;

  rand int unsigned num_prefill = 32;
  rand int unsigned num_mixed   = 200;
  rand int unsigned num_b_writes = 40;

  rand logic [ADDR_W-1:0] base_a = 32'hA000; // read-only region after prefill
  rand logic [ADDR_W-1:0] base_b = 32'hB000; // write-only during mixed; readback at end

  `uvm_object_param_utils(axi5_concurrent_rw_seq#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_concurrent_rw_seq");
    super.new(name);
  endfunction

  task automatic drain_responses(
    string label,
    input int unsigned target,
    ref int unsigned seen
  );
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
    int unsigned idle_polls;
    idle_polls = 0;
    while (seen < target) begin
      get_response(rsp);
      if (rsp != null) begin
        seen++;
        idle_polls = 0;
      end else begin
        #100;
        idle_polls++;
      end
      if (idle_polls > 100000) begin
        `uvm_fatal(get_type_name(),
          $sformatf("Timeout waiting for %s responses: seen=%0d target=%0d", label, seen, target))
      end
    end
  endtask

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wrs_b[$];
    int unsigned issued_total;
    int unsigned rsp_seen;

    issued_total = 0;
    rsp_seen = 0;
    set_response_queue_depth(-1);

    // Prefill region A with deterministic single-beat writes.
    for (int unsigned i = 0; i < num_prefill; i++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      wr = new($sformatf("prefill_wr_%0d", i));
      wr.is_write = 1'b1;
      wr.lock     = 1'b0;
      wr.id       = i[ID_W-1:0];
      wr.addr     = base_a + i*STRB_W;
      wr.len      = 8'd0;
      wr.size     = $clog2(STRB_W);
      wr.burst    = AXI5_BURST_INCR;
      wr.user     = '0;
      wr.allocate_payload();
      wr.data[0] = '0;
      wr.data[0][31:0] = 32'hA5A50000 + i;
      wr.strb[0] = '1;
      start_item(wr);
      finish_item(wr);
      issued_total++;
    end

    // Ensure prefill writes completed before issuing dependent reads.
    drain_responses("prefill", issued_total, rsp_seen);

    // Mixed traffic: reads from A and writes to B.
    for (int unsigned k = 0; k < num_mixed; k++) begin
      bit do_read;
      do_read = ($urandom_range(0, 1) == 0);
      if (do_read) begin
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
        int unsigned idx;
        idx = $urandom_range(0, (num_prefill == 0) ? 0 : (num_prefill-1));
        rd = new($sformatf("mix_rd_%0d", k));
        rd.is_write = 1'b0;
        rd.lock     = 1'b0;
        rd.id       = $urandom();
        rd.addr     = base_a + idx*STRB_W;
        rd.len      = 8'd0;
        rd.size     = $clog2(STRB_W);
        rd.burst    = AXI5_BURST_INCR;
        rd.user     = '0;
        rd.allocate_payload();
        start_item(rd);
        finish_item(rd);
        issued_total++;
      end else if (wrs_b.size() < num_b_writes) begin
        axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
        int unsigned len;
        len = $urandom_range(0, 15);
        wr = new($sformatf("mix_wr_%0d", k));
        wr.is_write = 1'b1;
        wr.lock     = 1'b0;
        wr.id       = $urandom();
        wr.len      = len[7:0];
        wr.size     = $clog2(STRB_W);
        wr.burst    = AXI5_BURST_INCR;
        wr.user     = '0;
        // Stay within 4KB window; spaced to reduce overlap.
        wr.addr     = base_b + (wrs_b.size() * 256);
        wr.allocate_payload();
        for (int unsigned i = 0; i < wr.num_beats(); i++) begin
          wr.data[i] = {$urandom(), $urandom()};
          if (DATA_W <= 32) wr.data[i] = $urandom();
          wr.strb[i] = '1;
        end
        start_item(wr);
        finish_item(wr);
        issued_total++;
        wrs_b.push_back(wr);
      end
    end

    // Ensure all writes to B have completed before readback.
    drain_responses("mixed", issued_total, rsp_seen);

    // Readback all B writes (same shapes/addresses).
    for (int unsigned t = 0; t < wrs_b.size(); t++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      rd = new($sformatf("b_rd_%0d", t));
      rd.is_write = 1'b0;
      rd.lock     = 1'b0;
      rd.id       = $urandom();
      rd.addr     = wrs_b[t].addr;
      rd.len      = wrs_b[t].len;
      rd.size     = wrs_b[t].size;
      rd.burst    = wrs_b[t].burst;
      rd.user     = wrs_b[t].user;
      rd.allocate_payload();
      start_item(rd);
      finish_item(rd);
      issued_total++;
    end

    drain_responses("readback", issued_total, rsp_seen);
  endtask

endclass

//==============================================================================
// AXI5 sequences (AMBA AXI Issue L)
//==============================================================================

// Send one item and return the completed copy.  In pipelined mode the driver
// returns completions through the response queue; this waits for this item's.
class axi5_send_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);
  `uvm_object_param_utils(axi5_send_seq#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_send_seq"); super.new(name); endfunction

  bit pipelined = 1'b0;

  task send(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it, output axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) done);
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
    start_item(it);
    finish_item(it);
    if (pipelined) begin
      get_response(rsp, it.get_transaction_id());
      done = rsp;
    end else begin
      done = it;
    end
  endtask
endclass

// One atomic transaction (A6.4).  Set atop with axi5_atop_store / _load or
// AXI5_ATOP_SWAP / AXI5_ATOP_COMPARE, the address, the outbound size and the
// operands; result holds the completed item (result.atomic_original() is the
// value the subordinate returned).
class axi5_atomic_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_send_seq#(ADDR_W, DATA_W, ID_W, USER_W);
  `uvm_object_param_utils(axi5_atomic_seq#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_atomic_seq"); super.new(name); endfunction

  logic [5:0]        atop      = AXI5_ATOP_SWAP;
  logic [ADDR_W-1:0] addr      = '0;
  int unsigned       out_bytes = 8;
  logic [255:0]      value     = '0;   // operand, or the swap value of AtomicCompare
  logic [255:0]      compare   = '0;   // compare value of AtomicCompare
  logic [ID_W-1:0]   id        = '0;
  bit                idunq     = 1'b0;
  bit                trace     = 1'b0;
  logic [7:0]        loop      = '0;
  bit                poisoned  = 1'b0; // set WPOISON on every beat
  axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) result;

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
    it = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("atomic");
    it.id = id;
    it.set_atomic(atop, addr, out_bytes);
    it.set_atomic_operands(value, compare);
    it.idunq = idunq;
    it.trace = trace;
    it.loop  = loop;
    foreach (it.poison[i]) it.poison[i] = poisoned ? '1 : '0;
    send(it, result);
  endtask
endclass

// Picks legal AXI5 extension attributes for a request on a link described by
// cfg: the physical address space (AxPROT[1] and AxNSE), MECID, NSAID, PBHA,
// SUBSYSID, MPAM and the untranslated-transaction signals, following
// Tables A4.7, A4.14, A13.14 and A10.1.1.
class axi5_ext_gen #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_object;
  `uvm_object_param_utils(axi5_ext_gen#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_ext_gen"); super.new(name); endfunction

  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;
  int unsigned pri_pct  = 25;   // untranslated requests that use the PRI flow (v2+)
  int unsigned edge_pct = 10;   // SUBSYSID, MPAM and SID at all-ones

  function automatic bit roll(int unsigned pct);
    return (pct != 0) && ($urandom_range(99, 0) < pct);
  endfunction

  function void apply(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it);
    axi5_req_ext_t e;
    axi5_pas_e pases[$];
    axi5_pas_e pas;
    logic [1:0] secsids[$];
    bit untr, atst;
    if (cfg == null) return;
    e = '0;
    // Untranslated?  v1/v2: always.  v3+: half the time.
    if (cfg.untranslated >= 3)      untr = $urandom_range(1, 0);
    else                            untr = (cfg.untranslated != 0);
    // Physical address space.  Root is never reached through translation
    // (Table A13.14).
    pases = '{AXI5_PAS_SECURE, AXI5_PAS_NS};
    if (cfg.rme_support) begin
      pases.push_back(AXI5_PAS_REALM);
      if (!untr) pases.push_back(AXI5_PAS_ROOT);
    end
    pas = pases[$urandom_range(pases.size() - 1, 0)];
    it.prot[1] = pas[0];
    e.nse      = pas[1];
    if (untr) begin
      e.mmuvalid = 1'b1;
      // A stream context whose PAS may be this one (A13.4.1).
      case (pas)
        AXI5_PAS_NS:     secsids = cfg.rme_support ? '{AXI5_SECSID_NS, AXI5_SECSID_SECURE, AXI5_SECSID_REALM}
                                                   : '{AXI5_SECSID_NS, AXI5_SECSID_SECURE};
        AXI5_PAS_SECURE: secsids = '{AXI5_SECSID_SECURE};
        default:         secsids = '{AXI5_SECSID_REALM};
      endcase
      e.mmusecsid = secsids[$urandom_range(secsids.size() - 1, 0)];
      atst = 1'b0;
      if (cfg.mmuflow_present && (cfg.untranslated == 1)) begin
        atst = (e.mmusecsid != AXI5_SECSID_SECURE) && $urandom_range(1, 0);
        e.mmuatst = atst;
      end
      if (cfg.mmuflow_present && (cfg.untranslated >= 2)) begin
        if (roll(pri_pct)) e.mmuflow = AXI5_FLOW_PRI;
        else e.mmuflow = 2'($urandom_range(2, 0));
        if ((e.mmuflow == AXI5_FLOW_ATST) && (e.mmusecsid == AXI5_SECSID_SECURE)) e.mmuflow = AXI5_FLOW_STALL;
        atst = (e.mmuflow == AXI5_FLOW_ATST);
      end
      e.mmusid = roll(edge_pct) ? '1 : $urandom();
      if (cfg.ssid_width != 0) begin
        e.mmussidv = $urandom_range(1, 0);
        if (atst && (cfg.untranslated <= 2)) e.mmussidv = 1'b0;   // A13.6.2
        e.mmussid = e.mmussidv ? 20'($urandom()) : '0;
      end
    end
    if (cfg.mec_support && (pas == AXI5_PAS_REALM)) e.mecid = $urandom_range(1, 0) ? 16'($urandom()) : '0;
    if (cfg.nsaid_support && (pas == AXI5_PAS_NS)) e.nsaid = 4'($urandom());
    e.pbha     = 4'($urandom());
    e.subsysid = roll(edge_pct) ? '1 : 8'($urandom());
    e.mpam     = roll(edge_pct) ? '1 : (roll(edge_pct) ? '0 : 15'($urandom()));
    it.ext = cfg.mask_ext(e);
  endfunction
endclass

// A random mix of atomics and plain writes and reads inside one window, with
// the AXI5 request attributes (IDUNQ, TRACE, LOOP, POISON) set at random.
// The scoreboard checks every read and every atomic's returned value.  In
// pipelined mode the requests overlap; the driver keeps the ID rules.
class axi5_atomic_random_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_base_seq#(ADDR_W, DATA_W, ID_W, USER_W);
  `uvm_object_param_utils(axi5_atomic_random_seq#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_atomic_random_seq"); super.new(name); endfunction

  localparam int STRB_W = DATA_W/8;
  localparam int POISON_W = (DATA_W + 63) / 64;

  int unsigned       num_ops     = 200;
  logic [ADDR_W-1:0] base_addr   = 32'h4000;  // 4KB aligned
  int unsigned       span        = 512;       // bytes, power of two, at most 4096
  bit                pipelined   = 1'b0;
  int unsigned       atomic_pct  = 50;        // the rest are plain writes and reads
  bit                allow_store = 1'b1;
  bit                allow_load  = 1'b1;
  bit                allow_swap  = 1'b1;
  bit                allow_compare = 1'b1;
  bit                allow_big_endian = 1'b1;  // AWATOP[3] for AtomicStore and AtomicLoad
  int unsigned       compare_max_bytes = 32;   // 2..32
  int unsigned       idunq_pct   = 0;
  int unsigned       trace_pct   = 0;
  int unsigned       poison_pct  = 0;
  bit                random_loop = 1'b0;
  bit                random_qos  = 1'b0;
  // When set, every request gets legal extension attributes from it.
  axi5_ext_gen#(ADDR_W, DATA_W, ID_W, USER_W) ext_gen;
  int unsigned       id_max      = (1 << ID_W) - 1;
  int unsigned       issued;
  int unsigned       completed;
  int unsigned       atomics;

  // Where the next request may go.  One at a time, anywhere in the window.
  // Pipelined, request n gets 32-byte slot n mod (span/32): no two requests in
  // flight then touch the same bytes, so the scoreboard's order is the bus
  // order.  The slot comes round again only after span/32 requests.
  int unsigned cur_op;
  function automatic logic [ADDR_W-1:0] window_base();
    if (!pipelined) return base_addr;
    return base_addr + 32 * (cur_op % (span / 32));
  endfunction
  function automatic int unsigned window_span();
    return pipelined ? 32 : span;
  endfunction

  function automatic bit roll(int unsigned pct);
    return ($urandom_range(99, 0) < pct);
  endfunction

  function automatic logic [255:0] rand256();
    logic [255:0] v;
    for (int i = 0; i < 8; i++) v[32*i +: 32] = $urandom();
    return v;
  endfunction

  function automatic void decorate(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it);
    it.id    = ID_W'($urandom_range(id_max, 0));
    it.idunq = roll(idunq_pct);
    it.trace = roll(trace_pct);
    it.loop  = random_loop ? 8'($urandom()) : 8'h00;
    foreach (it.poison[i]) it.poison[i] = roll(poison_pct) ? POISON_W'($urandom()) : '0;
    if (random_qos) it.qos = 4'($urandom());
    if (ext_gen != null) ext_gen.apply(it);
  endfunction

  function automatic axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) make_atomic();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
    axi5_atomic_kind_e kinds[$];
    axi5_atomic_kind_e k;
    int unsigned bytes, bus;
    logic [5:0] atop;
    logic [ADDR_W-1:0] a;
    logic [255:0] cmp;
    bus = STRB_W;
    if (allow_store)   kinds.push_back(AXI5_ATOMIC_STORE);
    if (allow_load)    kinds.push_back(AXI5_ATOMIC_LOAD);
    if (allow_swap)    kinds.push_back(AXI5_ATOMIC_SWAP);
    if (allow_compare) kinds.push_back(AXI5_ATOMIC_COMPARE);
    k = kinds[$urandom_range(kinds.size()-1, 0)];
    case (k)
      AXI5_ATOMIC_STORE: atop = axi5_atop_store(axi5_atomic_op_e'($urandom_range(7, 0)), $urandom_range(allow_big_endian, 0));
      AXI5_ATOMIC_LOAD:  atop = axi5_atop_load(axi5_atomic_op_e'($urandom_range(7, 0)), $urandom_range(allow_big_endian, 0));
      AXI5_ATOMIC_SWAP:  atop = AXI5_ATOP_SWAP;
      default:           atop = AXI5_ATOP_COMPARE;
    endcase
    if (k == AXI5_ATOMIC_COMPARE) begin
      bytes = 2 << $urandom_range(4, 0);                       // 2..32
      while ((bytes > bus) && (bytes / bus > 16)) bytes /= 2;  // at most 16 transfers
      while ((bytes > compare_max_bytes) && (bytes > 2)) bytes /= 2;
      // Address aligned to half the size: lower half (INCR) or upper (WRAP).
      a = window_base() + (($urandom_range(window_span() - 1, 0) / bytes) * bytes);
      if ($urandom_range(1, 0)) a += bytes / 2;
    end else begin
      bytes = 1 << $urandom_range(3, 0);                       // 1..8
      a = window_base() + (($urandom_range(window_span() - 1, 0) / bytes) * bytes);
    end
    it = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("atomic");
    it.set_atomic(atop, a, bytes);
    // A compare value that sometimes matches: the scoreboard knows the image,
    // this sequence does not, so match often by comparing against zero
    // (untouched memory) or a recent value.
    cmp = roll(40) ? '0 : rand256();
    it.set_atomic_operands(rand256(), cmp);
    decorate(it);
    return it;
  endfunction

  function automatic axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) make_plain(bit is_write);
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
    int unsigned size, len, bytes;
    it = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create(is_write ? "wr" : "rd");
    it.is_write = is_write;
    size = $urandom_range($clog2(STRB_W), 0);
    len  = $urandom_range(7, 0);
    bytes = (len + 1) << size;
    while (bytes > window_span()) begin
      len = len / 2;
      bytes = (len + 1) << size;
    end
    it.size  = 3'(size);
    it.len   = 8'(len);
    it.burst = AXI5_BURST_INCR;
    it.addr  = window_base() + ((($urandom_range(window_span() - bytes, 0)) >> size) << size);
    it.allocate_payload();
    if (is_write) begin
      foreach (it.data[i]) it.data[i] = DATA_W'(rand256());
      for (int unsigned i = 0; i < it.num_beats(); i++) begin
        longint unsigned ba;
        logic [STRB_W-1:0] m;
        ba = axi5_beat_addr(longint'(it.addr), size, len, AXI5_BURST_INCR, i);
        m = '0;
        for (int unsigned b = 0; b < (1 << size); b++) m[(ba % STRB_W) + b] = 1'b1;
        it.strb[i] = m;
      end
    end
    decorate(it);
    return it;
  endfunction

  task body();
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rsp;
    bit drain_done;
    issued = 0;
    completed = 0;
    atomics = 0;
    drain_done = 1'b0;
    if (pipelined) begin
      fork
        begin
          while (completed < num_ops) begin
            get_response(rsp);
            completed++;
          end
          drain_done = 1'b1;
        end
      join_none
    end
    for (int unsigned n = 0; n < num_ops; n++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
      cur_op = n;
      if (roll(atomic_pct)) begin
        it = make_atomic();
        atomics++;
      end else begin
        it = make_plain($urandom_range(1, 0));
      end
      start_item(it);
      finish_item(it);
      issued++;
      if (!pipelined) completed++;
    end
    if (pipelined) wait (drain_done);
  endtask
endclass

// Every atomic kind, operation, endianness and size, one at a time, each to
// its own location with a known starting value.  check_known_answers() in the
// test compares a few results against values worked out by hand.
class axi5_atomic_sweep_seq #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends axi5_send_seq#(ADDR_W, DATA_W, ID_W, USER_W);
  `uvm_object_param_utils(axi5_atomic_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_atomic_sweep_seq"); super.new(name); endfunction

  localparam int STRB_W = DATA_W/8;
  logic [ADDR_W-1:0] base_addr = 32'h8000;
  int unsigned       compare_max_bytes = 32;  // lower it for a DUT that cannot take every size
  int unsigned       count;

  function automatic logic [255:0] r256();
    logic [255:0] v;
    for (int i = 0; i < 8; i++) v[32*i +: 32] = $urandom();
    return v;
  endfunction

  // Write bytes v[0..n-1] to a, lowest address first.
  task poke(logic [ADDR_W-1:0] a, logic [255:0] v, int unsigned n);
    for (int unsigned j = 0; j < n; j++) begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it, done;
      it = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("poke");
      it.is_write = 1'b1;
      it.addr = a + j;
      it.size = 0;
      it.len = 0;
      it.burst = AXI5_BURST_INCR;
      it.allocate_payload();
      it.data[0] = '0;
      it.data[0][8*((a + j) % STRB_W) +: 8] = v[8*j +: 8];
      it.strb[0] = STRB_W'(1) << ((a + j) % STRB_W);
      send(it, done);
    end
  endtask

  task one(logic [5:0] atop, logic [ADDR_W-1:0] a, int unsigned bytes, logic [255:0] init,
           logic [255:0] value, logic [255:0] cmp);
    axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) it, done;
    int unsigned n;
    n = (axi5_atop_kind(atop) == AXI5_ATOMIC_COMPARE) ? bytes / 2 : bytes;
    poke(a, init, n);
    it = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("atomic");
    it.id = ID_W'(count);
    it.set_atomic(atop, a, bytes);
    it.set_atomic_operands(value, cmp);
    send(it, done);
    count++;
    // Read the target back so the scoreboard checks the stored result too,
    // not only the returned original.
    begin
      axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      rd = axi5_item#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("readback");
      rd.is_write = 1'b0;
      rd.addr = a;
      rd.burst = AXI5_BURST_INCR;
      if (n <= STRB_W) begin
        rd.size = 3'($clog2(n));
        rd.len = 0;
      end else begin
        rd.size = 3'($clog2(STRB_W));
        rd.len = 8'(n / STRB_W - 1);
      end
      rd.allocate_payload();
      send(rd, done);
    end
  endtask

  task body();
    logic [ADDR_W-1:0] a;
    logic [255:0] init, val;
    count = 0;
    a = base_addr;
    // AtomicStore and AtomicLoad: every op, both byte orders, every size.
    for (int k = 0; k < 2; k++)
      for (int op = 0; op < 8; op++)
        for (int be = 0; be < 2; be++)
          for (int unsigned bytes = 1; bytes <= 8; bytes *= 2) begin
            logic [5:0] atop;
            atop = (k == 0) ? axi5_atop_store(axi5_atomic_op_e'(op), be) : axi5_atop_load(axi5_atomic_op_e'(op), be);
            init = r256();
            val  = r256();
            // Make signed and carry cases likely: top bit set in one operand.
            if ($urandom_range(1, 0)) init[8*bytes-1] = 1'b1;
            if ($urandom_range(1, 0)) val[8*bytes-1]  = 1'b1;
            a = ((a + 8) / 8) * 8;
            one(atop, a, bytes, init, val, '0);
          end
    // AtomicSwap: every size.
    for (int unsigned bytes = 1; bytes <= 8; bytes *= 2) begin
      a = ((a + 8) / 8) * 8;
      one(AXI5_ATOP_SWAP, a, bytes, r256(), r256(), '0);
    end
    // AtomicCompare: every size, lower (INCR) and upper (WRAP) half, a match
    // and a mismatch.
    for (int unsigned bytes = 2; bytes <= 32; bytes *= 2) begin
      if ((bytes > STRB_W) && (bytes / STRB_W > 16)) continue;
      if (bytes > compare_max_bytes) continue;
      for (int upper = 0; upper < 2; upper++)
        for (int hit = 0; hit < 2; hit++) begin
          logic [ADDR_W-1:0] at;
          logic [255:0] c;
          a = ((a + 32) / 32) * 32;
          at = a + (upper ? bytes / 2 : 0);
          init = r256();
          c = hit ? init : ~init;
          one(AXI5_ATOP_COMPARE, at, bytes, init, r256(), c);
        end
    end
  endtask
endclass

`ifdef VERILATOR
  /* verilator lint_on WIDTHTRUNC */
  /* verilator lint_on WIDTHEXPAND */
`endif

`endif // KVIPS_AXI5_SEQUENCES_SVH
