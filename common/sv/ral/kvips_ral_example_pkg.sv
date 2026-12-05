//------------------------------------------------------------------------------
// KVIPS example register model
//------------------------------------------------------------------------------
// A small, protocol-neutral uvm_reg block used by the RAL tests of every
// KVIPS bus VIP.  All registers are 32 bits wide, reset to zero and read/write,
// so they can be backed by the plain memory model in each slave agent.  The
// block also carries a 16-word uvm_mem window to exercise memory sequences.
//
// Map layout (byte offsets from the map base address):
//   0x00 CTRL     EN[0] MODE[3:1] PRIO[7:4] THRESH[15:8] TAG[31:16]
//   0x04 CFG0     VALUE[31:0]
//   0x08 CFG1     VALUE[31:0]
//   0x0C CFG2     VALUE[31:0]
//   0x10 CFG3     VALUE[31:0]
//   0x14 SCRATCH  VALUE[31:0]
//   0x18 IRQ_MASK MASK[7:0]  LEVEL[15:8]  RSVD[31:16]
//   0x1C DMA_ADDR ADDR[31:0]
//   0x100-0x13F MEM (16 x 32-bit words)
//------------------------------------------------------------------------------
`ifndef KVIPS_RAL_EXAMPLE_PKG_SV
`define KVIPS_RAL_EXAMPLE_PKG_SV

package kvips_ral_example_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  class kvips_ctrl_reg extends uvm_reg;
    `uvm_object_utils(kvips_ctrl_reg)

    rand uvm_reg_field en;
    rand uvm_reg_field mode;
    rand uvm_reg_field prio;
    rand uvm_reg_field thresh;
    rand uvm_reg_field tag;

    function new(string name = "kvips_ctrl_reg");
      super.new(name, 32, UVM_NO_COVERAGE);
    endfunction

    virtual function void build();
      en     = uvm_reg_field::type_id::create("en");
      mode   = uvm_reg_field::type_id::create("mode");
      prio   = uvm_reg_field::type_id::create("prio");
      thresh = uvm_reg_field::type_id::create("thresh");
      tag    = uvm_reg_field::type_id::create("tag");
      en.configure    (this, 1,  0,  "RW", 0, 1'h0, 1, 1, 0);
      mode.configure  (this, 3,  1,  "RW", 0, 3'h0, 1, 1, 0);
      prio.configure  (this, 4,  4,  "RW", 0, 4'h0, 1, 1, 0);
      thresh.configure(this, 8,  8,  "RW", 0, 8'h0, 1, 1, 0);
      tag.configure   (this, 16, 16, "RW", 0, 16'h0, 1, 1, 0);
    endfunction
  endclass

  class kvips_word_reg extends uvm_reg;
    `uvm_object_utils(kvips_word_reg)

    rand uvm_reg_field value;

    function new(string name = "kvips_word_reg");
      super.new(name, 32, UVM_NO_COVERAGE);
    endfunction

    virtual function void build();
      value = uvm_reg_field::type_id::create("value");
      value.configure(this, 32, 0, "RW", 0, 32'h0, 1, 1, 1);
    endfunction
  endclass

  class kvips_irq_reg extends uvm_reg;
    `uvm_object_utils(kvips_irq_reg)

    rand uvm_reg_field mask;
    rand uvm_reg_field level;
    rand uvm_reg_field rsvd;

    function new(string name = "kvips_irq_reg");
      super.new(name, 32, UVM_NO_COVERAGE);
    endfunction

    virtual function void build();
      mask  = uvm_reg_field::type_id::create("mask");
      level = uvm_reg_field::type_id::create("level");
      rsvd  = uvm_reg_field::type_id::create("rsvd");
      // Bits 31:16 are reserved.  The slave memory model keeps whatever is
      // written there, so they are modelled as a reserved RW field.
      mask.configure (this, 8,  0,  "RW", 0, 8'h0,  1, 1, 0);
      level.configure(this, 8,  8,  "RW", 0, 8'h0,  1, 1, 0);
      rsvd.configure (this, 16, 16, "RW", 0, 16'h0, 1, 0, 0);
    endfunction
  endclass

  class kvips_example_reg_block extends uvm_reg_block;
    `uvm_object_utils(kvips_example_reg_block)

    rand kvips_ctrl_reg ctrl;
    rand kvips_word_reg cfg[4];
    rand kvips_word_reg scratch;
    rand kvips_irq_reg  irq_mask;
    rand kvips_word_reg dma_addr;
    uvm_mem             mem;

    uvm_reg_map bus_map;

    function new(string name = "kvips_example_reg_block");
      super.new(name, UVM_NO_COVERAGE);
    endfunction

    // base_addr: where the block sits on the bus.
    // bus_bytes: width of the bus in bytes (4 for 32-bit, 8 for 64-bit).
    virtual function void build_block(uvm_reg_addr_t base_addr = 'h0,
                                      int unsigned   bus_bytes = 4);
      bus_map = create_map("bus_map", base_addr, bus_bytes, UVM_LITTLE_ENDIAN, 1);
      default_map = bus_map;

      ctrl = kvips_ctrl_reg::type_id::create("ctrl");
      ctrl.configure(this, null, "");
      ctrl.build();
      bus_map.add_reg(ctrl, 'h00, "RW");

      foreach (cfg[i]) begin
        cfg[i] = kvips_word_reg::type_id::create($sformatf("cfg%0d", i));
        cfg[i].configure(this, null, "");
        cfg[i].build();
        bus_map.add_reg(cfg[i], 'h04 + (4 * i), "RW");
      end

      scratch = kvips_word_reg::type_id::create("scratch");
      scratch.configure(this, null, "");
      scratch.build();
      bus_map.add_reg(scratch, 'h14, "RW");

      irq_mask = kvips_irq_reg::type_id::create("irq_mask");
      irq_mask.configure(this, null, "");
      irq_mask.build();
      bus_map.add_reg(irq_mask, 'h18, "RW");

      dma_addr = kvips_word_reg::type_id::create("dma_addr");
      dma_addr.configure(this, null, "");
      dma_addr.build();
      bus_map.add_reg(dma_addr, 'h1C, "RW");

      mem = new("mem", 16, 32, "RW", UVM_NO_COVERAGE);
      mem.configure(this, "");
      bus_map.add_mem(mem, 'h100, "RW");

      lock_model();
    endfunction

    // Every register, for loops in tests.
    function void all_regs(ref uvm_reg regs[$]);
      regs.delete();
      get_registers(regs);
    endfunction
  endclass

  //----------------------------------------------------------------------------
  // Reusable register test sequences (protocol neutral)
  //----------------------------------------------------------------------------

  class kvips_ral_base_seq extends uvm_reg_sequence #(uvm_sequence #(uvm_reg_item));
    `uvm_object_utils(kvips_ral_base_seq)
    kvips_example_reg_block blk;
    int unsigned errors;

    function new(string name = "kvips_ral_base_seq");
      super.new(name);
    endfunction

    function void check_status(uvm_status_e st, string what);
      if (st != UVM_IS_OK) begin
        errors++;
        `uvm_error("KVIPS_RAL", $sformatf("%s returned status %s", what, st.name()))
      end
    endfunction

    function void check_value(uvm_reg_data_t got, uvm_reg_data_t exp, string what);
      if (got !== exp) begin
        errors++;
        `uvm_error("KVIPS_RAL", $sformatf("%s: got 0x%0h expected 0x%0h", what, got, exp))
      end
    endfunction
  endclass

  // Write a random value to every register through the front door, then
  // read each back with mirror(UVM_CHECK).  Exercises the adapter in both
  // directions and the predictor.
  class kvips_ral_mirror_seq extends kvips_ral_base_seq;
    `uvm_object_utils(kvips_ral_mirror_seq)
    int unsigned rounds = 4;

    function new(string name = "kvips_ral_mirror_seq");
      super.new(name);
    endfunction

    virtual task body();
      uvm_reg regs[$];
      uvm_status_e st;
      blk.all_regs(regs);
      repeat (rounds) begin
        regs.shuffle();
        foreach (regs[i]) begin
          uvm_reg_data_t v = {$urandom(), $urandom()};
          regs[i].write(st, v & ((64'h1 << regs[i].get_n_bits()) - 1), .parent(this));
          check_status(st, {"write ", regs[i].get_name()});
        end
        regs.shuffle();
        foreach (regs[i]) begin
          regs[i].mirror(st, UVM_CHECK, .parent(this));
          check_status(st, {"mirror ", regs[i].get_name()});
        end
      end
    endtask
  endclass

  // Field-level access: set()/update() writes only changed registers,
  // get_mirrored_value() tracks the bus, read() returns field values.
  class kvips_ral_field_seq extends kvips_ral_base_seq;
    `uvm_object_utils(kvips_ral_field_seq)

    function new(string name = "kvips_ral_field_seq");
      super.new(name);
    endfunction

    virtual task body();
      uvm_status_e   st;
      uvm_reg_data_t rv;

      // Program CTRL field by field and push it with one update().
      blk.ctrl.en.set(1'b1);
      blk.ctrl.mode.set(3'h5);
      blk.ctrl.prio.set(4'hA);
      blk.ctrl.thresh.set(8'h3C);
      blk.ctrl.tag.set(16'hBEEF);
      if (!blk.ctrl.needs_update()) begin
        errors++;
        `uvm_error("KVIPS_RAL", "CTRL should need an update after field set()")
      end
      blk.update(st, .parent(this));
      check_status(st, "block update");
      if (blk.ctrl.needs_update()) begin
        errors++;
        `uvm_error("KVIPS_RAL", "CTRL still needs an update after update()")
      end

      blk.ctrl.read(st, rv, .parent(this));
      check_status(st, "read CTRL");
      check_value(rv, 32'hBEEF_3CA_B, "CTRL after update");
      check_value(blk.ctrl.mode.get_mirrored_value(), 3'h5, "CTRL.MODE mirror");
      check_value(blk.ctrl.tag.get_mirrored_value(), 16'hBEEF, "CTRL.TAG mirror");

      // Change one field: set() + update() writes the whole register with
      // the other fields' desired values (fields share a byte lane, so they
      // are not individually accessible on the bus).
      blk.ctrl.prio.set(4'h3);
      blk.ctrl.update(st, .parent(this));
      check_status(st, "update CTRL.PRIO");
      blk.ctrl.read(st, rv, .parent(this));
      check_status(st, "read CTRL after field change");
      check_value(rv, 32'hBEEF_3C3_B, "CTRL after PRIO change");
      check_value(blk.ctrl.thresh.get_mirrored_value(), 8'h3C, "CTRL.THRESH mirror after read");
      check_value(blk.ctrl.prio.get(), 4'h3, "CTRL.PRIO desired");

      // IRQ register: two fields and a reserved field.
      blk.irq_mask.mask.set(8'h81);
      blk.irq_mask.level.set(8'h7E);
      blk.irq_mask.update(st, .parent(this));
      check_status(st, "update IRQ_MASK");
      blk.irq_mask.mirror(st, UVM_CHECK, .parent(this));
      check_status(st, "mirror IRQ_MASK");

      // Reset the model and confirm desired/mirror return to reset values.
      blk.reset();
      check_value(blk.ctrl.get(), 0, "CTRL desired after model reset");
      check_value(blk.ctrl.get_mirrored_value(), 0, "CTRL mirror after model reset");
    endtask
  endclass

  // Memory window: burst-free word writes and reads through uvm_mem.
  class kvips_ral_mem_seq extends kvips_ral_base_seq;
    `uvm_object_utils(kvips_ral_mem_seq)

    function new(string name = "kvips_ral_mem_seq");
      super.new(name);
    endfunction

    virtual task body();
      uvm_status_e   st;
      uvm_reg_data_t exp[16];
      uvm_reg_data_t got;
      foreach (exp[i]) begin
        exp[i] = $urandom();
        blk.mem.write(st, i, exp[i], .parent(this));
        check_status(st, $sformatf("mem write [%0d]", i));
      end
      for (int i = 15; i >= 0; i--) begin
        blk.mem.read(st, i, got, .parent(this));
        check_status(st, $sformatf("mem read [%0d]", i));
        check_value(got, exp[i], $sformatf("mem[%0d]", i));
      end
    endtask
  endclass

endpackage

`endif // KVIPS_RAL_EXAMPLE_PKG_SV
