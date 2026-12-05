//------------------------------------------------------------------------------
// AXI4-Lite sequences
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_SEQUENCES_SVH
`define KVIPS_AXI4_LITE_SEQUENCES_SVH

class axi4_lite_base_seq #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_sequence #(axi4_lite_item#(ADDR_W, DATA_W));

  localparam int STRB_W = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;

  // Address window the random sequences stay inside (inclusive, byte
  // addresses; transfers are word aligned).
  logic [ADDR_W-1:0] addr_lo = '0;
  logic [ADDR_W-1:0] addr_hi = 'h3FF;
  int unsigned       errors;

  `uvm_object_param_utils(axi4_lite_base_seq#(ADDR_W, DATA_W))

  function new(string name = "axi4_lite_base_seq");
    super.new(name);
  endfunction

  function logic [ADDR_W-1:0] rand_addr();
    longint unsigned lo, hi;
    lo = (longint'(addr_lo) + STRB_W - 1) / STRB_W;
    hi = longint'(addr_hi) / STRB_W;
    if (hi <= lo) return addr_lo;
    return ADDR_W'(longint'($urandom_range(int'(hi - lo), 0) + lo) * STRB_W);
  endfunction

  task write(input logic [ADDR_W-1:0] addr, input logic [DATA_W-1:0] data,
             input logic [STRB_W-1:0] strb = '1, input logic [2:0] prot = 3'b000,
             output axi4_lite_resp_e resp);
    item_t tr;
    tr = item_t::type_id::create("wr");
    start_item(tr);
    tr.write = 1'b1;
    tr.addr = addr;
    tr.wdata = data;
    tr.strb = strb;
    tr.prot = prot;
    tr.aw_delay = 0; tr.w_delay = 0; tr.ar_delay = 0;
    finish_item(tr);
    resp = tr.resp;
  endtask

  task read(input logic [ADDR_W-1:0] addr, output logic [DATA_W-1:0] data,
            output axi4_lite_resp_e resp, input logic [2:0] prot = 3'b000);
    item_t tr;
    tr = item_t::type_id::create("rd");
    start_item(tr);
    tr.write = 1'b0;
    tr.addr = addr;
    tr.strb = '1;
    tr.wdata = '0;
    tr.prot = prot;
    tr.aw_delay = 0; tr.w_delay = 0; tr.ar_delay = 0;
    finish_item(tr);
    data = tr.rdata;
    resp = tr.resp;
  endtask

  // Read and compare against an expected value (blocking master only).
  task check_read(input logic [ADDR_W-1:0] addr, input logic [DATA_W-1:0] exp,
                  input axi4_lite_resp_e exp_resp = AXI4L_RESP_OKAY);
    logic [DATA_W-1:0] d;
    axi4_lite_resp_e r;
    read(addr, d, r);
    if (r != exp_resp) begin
      errors++;
      `uvm_error("AXI4L_SEQ", $sformatf("read 0x%0h: expected %s, got %s", addr, exp_resp.name(), r.name()))
    end else if ((r == AXI4L_RESP_OKAY) && (d !== exp)) begin
      errors++;
      `uvm_error("AXI4L_SEQ", $sformatf("read 0x%0h: expected 0x%0h, got 0x%0h", addr, exp, d))
    end
  endtask

  task check_write(input logic [ADDR_W-1:0] addr, input logic [DATA_W-1:0] data,
                   input logic [STRB_W-1:0] strb = '1,
                   input axi4_lite_resp_e exp_resp = AXI4L_RESP_OKAY);
    axi4_lite_resp_e r;
    write(addr, data, strb, 3'b000, r);
    if (r != exp_resp) begin
      errors++;
      `uvm_error("AXI4L_SEQ", $sformatf("write 0x%0h: expected %s, got %s", addr, exp_resp.name(), r.name()))
    end
  endtask
endclass

// Write N random words, then read every one back.  The scoreboard checks the
// data; the sequence also checks it against its own copy.
class axi4_lite_write_read_seq #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends axi4_lite_base_seq #(ADDR_W, DATA_W);
  localparam int STRB_W = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  int unsigned n = 32;
  `uvm_object_param_utils(axi4_lite_write_read_seq#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_write_read_seq");
    super.new(name);
  endfunction
  task body();
    logic [DATA_W-1:0] exp[logic [ADDR_W-1:0]];
    logic [ADDR_W-1:0] a;
    logic [DATA_W-1:0] d;
    for (int i = 0; i < n; i++) begin
      // Distinct addresses where the window allows it.
      a = rand_addr();
      for (int t = 0; (t < 16) && exp.exists(a); t++) a = rand_addr();
      d = {$urandom, $urandom};
      check_write(a, d);
      exp[a] = d;
    end
    foreach (exp[k]) check_read(k, exp[k]);
  endtask
endclass

// Random mix of reads and writes with random strobes, protection and delays.
class axi4_lite_random_seq #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends axi4_lite_base_seq #(ADDR_W, DATA_W);
  localparam int STRB_W = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  int unsigned n = 200;
  int unsigned write_pct = 50;
  bit rand_prot  = 1'b1;
  bit rand_strb  = 1'b1;
  int unsigned max_delay = 3;
  `uvm_object_param_utils(axi4_lite_random_seq#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_random_seq");
    super.new(name);
  endfunction
  task body();
    item_t tr;
    for (int i = 0; i < n; i++) begin
      tr = item_t::type_id::create($sformatf("rnd%0d", i));
      start_item(tr);
      tr.write = ($urandom_range(99, 0) < write_pct);
      tr.addr  = rand_addr();
      tr.wdata = {$urandom, $urandom};
      tr.strb  = rand_strb ? STRB_W'($urandom_range((1 << STRB_W) - 1, 0)) : '1;
      tr.prot  = rand_prot ? 3'($urandom_range(7, 0)) : 3'b000;
      tr.aw_delay = $urandom_range(max_delay, 0);
      tr.w_delay  = $urandom_range(max_delay, 0);
      tr.ar_delay = $urandom_range(max_delay, 0);
      finish_item(tr);
    end
  endtask
endclass

// Every strobe pattern on one word, each followed by a read-back.
class axi4_lite_strobe_seq #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends axi4_lite_base_seq #(ADDR_W, DATA_W);
  localparam int STRB_W = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  logic [ADDR_W-1:0] addr = 'h40;
  `uvm_object_param_utils(axi4_lite_strobe_seq#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_strobe_seq");
    super.new(name);
  endfunction
  task body();
    logic [DATA_W-1:0] cur;
    logic [DATA_W-1:0] d;
    cur = {DATA_W/8{8'hA5}};
    check_write(addr, cur);
    for (int s = 0; s < (1 << STRB_W); s++) begin
      d = {$urandom, $urandom};
      check_write(addr, d, STRB_W'(s));
      for (int b = 0; b < STRB_W; b++) if (s[b]) cur[b*8 +: 8] = d[b*8 +: 8];
      check_read(addr, cur);
    end
  endtask
endclass

// Pipelined traffic: issue a burst of writes without waiting, collect their
// responses, then do the same for reads of the same addresses.  Needs a
// master with pipelined = 1 and put_responses = 1.
class axi4_lite_pipelined_seq #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends axi4_lite_base_seq #(ADDR_W, DATA_W);
  localparam int STRB_W = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  int unsigned n = 64;
  int unsigned rounds = 4;
  `uvm_object_param_utils(axi4_lite_pipelined_seq#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_pipelined_seq");
    super.new(name);
  endfunction
  task body();
    item_t tr;
    item_t rsp;
    logic [ADDR_W-1:0] addrs[$];
    logic [DATA_W-1:0] exp[logic [ADDR_W-1:0]];
    // Responses are collected after a whole burst is issued, so the default
    // response queue (8 deep) would overflow.
    set_response_queue_depth(-1);
    for (int r = 0; r < rounds; r++) begin
      addrs.delete();
      for (int i = 0; i < n; i++) begin
        logic [ADDR_W-1:0] a;
        a = ADDR_W'(longint'(addr_lo) + longint'(i) * STRB_W);
        if (a > addr_hi) break;
        addrs.push_back(a);
      end
      addrs.shuffle();
      foreach (addrs[i]) begin
        tr = item_t::type_id::create("pw");
        start_item(tr);
        tr.write = 1'b1;
        tr.addr = addrs[i];
        tr.wdata = {$urandom, $urandom};
        tr.strb = '1;
        tr.prot = 3'b000;
        tr.aw_delay = $urandom_range(2, 0); tr.w_delay = $urandom_range(2, 0); tr.ar_delay = 0;
        finish_item(tr);
        exp[addrs[i]] = tr.wdata;
      end
      foreach (addrs[i]) begin
        get_response(rsp);
        if (!rsp.is_ok()) begin
          errors++;
          `uvm_error("AXI4L_SEQ", {"pipelined write failed: ", rsp.convert2string()})
        end
      end
      addrs.shuffle();
      foreach (addrs[i]) begin
        tr = item_t::type_id::create("pr");
        start_item(tr);
        tr.write = 1'b0;
        tr.addr = addrs[i];
        tr.strb = '1;
        tr.wdata = '0;
        tr.prot = 3'b000;
        tr.aw_delay = 0; tr.w_delay = 0; tr.ar_delay = $urandom_range(2, 0);
        finish_item(tr);
      end
      foreach (addrs[i]) begin
        get_response(rsp);
        if (!rsp.is_ok() || (rsp.rdata !== exp[rsp.addr])) begin
          errors++;
          `uvm_error("AXI4L_SEQ", $sformatf("pipelined read 0x%0h: expected 0x%0h, got %s",
                                            rsp.addr, exp[rsp.addr], rsp.convert2string()))
        end
      end
    end
  endtask
endclass

`endif // KVIPS_AXI4_LITE_SEQUENCES_SVH
