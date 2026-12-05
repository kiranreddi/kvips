---
layout: docs
title: Getting started
description: Clone the repository, run your first regression, and add a KVIPS agent to your own testbench.
permalink: /docs/getting-started/
---

This guide gets an AXI4 back-to-back example running, then shows the four steps for wiring a VIP into an existing testbench. The APB and AHB VIPs follow the same pattern.

## Prerequisites

You need at least one simulator:

| Simulator | Minimum version | Last run by the maintainer |
|---|---|---|
| Siemens Questa | 2024.1 | 2025.3_2 |
| Synopsys VCS | 2024.12 | 2025.06_1 |
| Cadence Xcelium | 24.09 | 25.03.007 |
| Verilator | 5.0 | Run in CI on every change |

You also need:

- Linux (RHEL or CentOS 7/8, Ubuntu 18.04 or newer), with bash or csh/tcsh
- 8 GB of RAM, 16 GB for large testbenches
- About 1 GB of disk for the repository and simulation output
- Working knowledge of SystemVerilog (IEEE 1800-2017), UVM 1.1d or 1.2, and the protocol you are verifying

## Run your first example

### 1. Clone the repository

```bash
git clone https://github.com/kiranreddi/kvips.git
cd kvips
```

The fastest check is the top-level smoke target, which runs one Verilator test per protocol:

```bash
make test-smoke
```

### 2. Run the AXI4 example on your simulator

Every simulator has a run script in the same directory:

```bash
cd axi4/examples/uvm_back2back/sim
```

Pick the line for your tool. Add `+KVIPS_WAVES` to any of them to dump a VCD.

```bash
./run_questa.sh    +UVM_TESTNAME=axi4_b2b_test
./run_vcs.sh       +UVM_TESTNAME=axi4_b2b_test
./run_xcelium.sh   +UVM_TESTNAME=axi4_b2b_test
./run_verilator.sh +UVM_TESTNAME=axi4_b2b_test
```

For FSDB waves on Questa, use `./run_questa_fsdb.sh +UVM_TESTNAME=axi4_b2b_test`. It needs the Verdi/Novas PLI.

Verilator skips the SVA assertions, so a Verilator pass checks the scoreboard and monitors but not the protocol rules. Run a commercial simulator before trusting assertion coverage.

To run the whole AXI4 suite, go back to the repository root:

```bash
make -C axi4/examples regress-verilator
make -C axi4/examples regress-questa            # add USE_LSF=1 to submit through LSF
```

### 3. Check the result

A passing run ends with no errors or fatals in the UVM report summary, and the scoreboard reports zero mismatches:

```
** Report counts by severity
UVM_INFO    :  250
UVM_WARNING :    0
UVM_ERROR   :    0
UVM_FATAL   :    0
```

Any `UVM_ERROR` fails the test, including scoreboard mismatches and assertion failures.

### Try APB and AHB

The APB VIP covers APB3 and APB4 in one compiled image. `+APB_PROTOCOL` picks the variant at runtime:

```bash
make -C apb/examples list-tests
make -C apb/examples questa    TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'
make -C apb/examples verilator TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB3'
make -C apb/examples regress-verilator
```

AHB uses the same targets: `make -C ahb/examples list-tests`, then `verilator TEST=ahb_smoke_test`.

### DUT integration tests

The DUT examples drive signal-level RTL instead of a second VIP acting as the responder. They are closer to what your own testbench will look like:

```bash
make -C axi4/examples verilator-dut
make -C axi4/examples rtl-questa TEST=axi4_dut_smoke_test
make -C apb/examples  rtl-questa RTL_TEST=apb_dut_smoke_test
make -C axi4/examples regress-rtl-questa USE_LSF=1
```

Each protocol's milestone notes list the full test set and the pass rules: [AXI4](https://github.com/kiranreddi/kvips/blob/main/axi4/docs/dut_verification.md), [APB4](https://github.com/kiranreddi/kvips/blob/main/apb/docs/dut_verification.md) and [AHB](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/dut_verification.md).

## Repository layout

```
kvips/
├── common/
│   ├── sv/                  Shared macros and wave-dump control
│   ├── cocotb/              Python bridge for the cocotb examples
│   └── uvm/                 Patches that let UVM build under Verilator
├── axi4/                    AXI4 Full VIP
│   ├── sv/
│   │   ├── if/              Interface
│   │   ├── pkg/             Type and UVM packages
│   │   ├── uvm/             Agents, drivers, monitor, scoreboard
│   │   └── assertions/      SVA checkers
│   ├── docs/                User guide, integration guide, test plan
│   └── examples/
│       ├── uvm_back2back/   VIP master against VIP slave
│       ├── uvm_dut/         VIP against RTL
│       └── cocotb_dut/      cocotb tests driving the UVM VIP
├── apb/                     APB3/APB4 VIP, same layout
├── ahb/                     AHB-Lite/Full VIP, same layout
├── scripts/                 Lint and Verilator UVM setup
└── Makefile                 test-smoke, test-verilator, lint
```

## Add a VIP to your testbench

The examples below use AXI4 with a 32-bit address, 64-bit data, 4-bit ID and 1-bit user field. Swap in your own widths, and keep them identical everywhere the parameters appear.

### 1. Add it to your compile

Point the include paths at `common/sv` and the VIP's `if` and `uvm` directories, then compile the two packages and the interface. For Questa:

```tcl
# Questa example (compile.do)
# Common utilities
+incdir+${KVIPS_ROOT}/common/sv

# AXI4 VIP
+incdir+${KVIPS_ROOT}/axi4/sv/if
+incdir+${KVIPS_ROOT}/axi4/sv/uvm
vlog -sv ${KVIPS_ROOT}/axi4/sv/pkg/axi4_types_pkg.sv
vlog -sv ${KVIPS_ROOT}/axi4/sv/pkg/axi4_uvm_pkg.sv
vlog -sv ${KVIPS_ROOT}/axi4/sv/if/axi4_if.sv
```

Or as a `.f` file:

```
+incdir+${KVIPS_ROOT}/common/sv
+incdir+${KVIPS_ROOT}/axi4/sv/if
+incdir+${KVIPS_ROOT}/axi4/sv/uvm

${KVIPS_ROOT}/axi4/sv/pkg/axi4_types_pkg.sv
${KVIPS_ROOT}/axi4/sv/pkg/axi4_uvm_pkg.sv
${KVIPS_ROOT}/axi4/sv/if/axi4_if.sv
```

### 2. Instantiate the interface

Create the interface in your top module, connect it to the DUT, and publish it through `uvm_config_db`:

```systemverilog
module tb_top;
  // Clock and reset
  logic clk = 0;
  logic rst_n = 0;
  
  always #5 clk = ~clk; // 100MHz clock
  
  initial begin
    rst_n = 0;
    #100;
    rst_n = 1;
  end
  
  // Instantiate AXI4 interface
  axi4_if #(
    .ADDR_W(32),
    .DATA_W(64),
    .ID_W(4),
    .USER_W(1)
  ) axi_if (
    .aclk(clk),
    .areset_n(rst_n)
  );
  
  // Connect to your DUT
  your_dut dut (
    .axi_awid    (axi_if.awid),
    .axi_awaddr  (axi_if.awaddr),
    .axi_awvalid (axi_if.awvalid),
    .axi_awready (axi_if.awready),
    // ... other AXI signals
  );
  
  // Pass interface to UVM
  initial begin
    uvm_config_db#(virtual axi4_if#(32,64,4,1))::set(
      null, "uvm_test_top.env.axi_agent*", "vif", axi_if
    );
    run_test();
  end
endmodule
```

### 3. Configure the agent

Build an environment config, add one agent config per agent, and hand it to the environment before it is created:

```systemverilog
class my_base_test extends uvm_test;
  `uvm_component_utils(my_base_test)
  
  axi4_env#(32, 64, 4, 1) axi_env;
  axi4_env_cfg#(32, 64, 4, 1) env_cfg;
  
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
  
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    
    // Create environment configuration
    env_cfg = axi4_env_cfg#(32, 64, 4, 1)::type_id::create("env_cfg");
    
    // Configure master agent
    begin
      axi4_agent_cfg#(32, 64, 4, 1) mst_cfg;
      mst_cfg = axi4_agent_cfg#(32, 64, 4, 1)::type_id::create("mst_cfg");
      mst_cfg.is_master = 1;
      mst_cfg.is_active = UVM_ACTIVE;
      mst_cfg.trace_enable = 0;
      env_cfg.agent_cfgs.push_back(mst_cfg);
    end
    
    // Set configuration
    uvm_config_db#(axi4_env_cfg#(32, 64, 4, 1))::set(
      this, "axi_env*", "cfg", env_cfg
    );
    
    // Create environment
    axi_env = axi4_env#(32, 64, 4, 1)::type_id::create("axi_env", this);
  endfunction
  
  task run_phase(uvm_phase phase);
    // Environment is ready - start your sequences!
    phase.raise_objection(this);
    #1000ns;
    phase.drop_objection(this);
  endtask
endclass
```

### 4. Write sequences

Sequences use the standard UVM macros on `axi4_item`:

```systemverilog
class my_test_seq extends uvm_sequence#(axi4_item#(32, 64, 4, 1));
  `uvm_object_utils(my_test_seq)
  
  function new(string name = "my_test_seq");
    super.new(name);
  endfunction
  
  task body();
    axi4_item#(32, 64, 4, 1) item;
    
    // Write transaction
    `uvm_do_with(item, {
      is_write == 1;
      addr == 32'h1000;
      len == 0;  // Single beat
      size == 3; // 8 bytes
      data[0] == 64'hDEAD_BEEF_CAFE_BABE;
    })
    
    // Read transaction
    `uvm_do_with(item, {
      is_write == 0;
      addr == 32'h1000;
      len == 0;
      size == 3;
    })
  endtask
endclass
```

## Runtime options

These plusargs work with the example testbenches. The VIP itself reads the `KVIPS_*` ones; the `VIP_*` switches are read by the example `tb_pkg.sv` and set fields on the agent config, so copy that pattern if you want them in your own bench.

| Plusarg | Effect |
|---|---|
| `+UVM_TESTNAME=<test>` | Test to run |
| `+UVM_VERBOSITY=<level>` | UVM verbosity, for example `UVM_HIGH` |
| `+KVIPS_WAVES` | Dump waveforms |
| `+VIP_TRACE` | Print each transaction (example testbenches) |
| `+KVIPS_AXI4_TRACE` | Print each AXI4 transaction, read by the VIP itself |
| `+KVIPS_AXI4_TR_RECORD` | UVM transaction recording for AXI4, read by the VIP itself |
| `+VIP_STATS` | Collect performance statistics |
| `+VIP_TR` | UVM transaction recording |
| `+VIP_PIPE` | Pipelined master mode (AXI4) |
| `+VIP_MAX_OUTS=<n>` | Maximum outstanding transactions (AXI4) |
| `+KVIPS_AXI4_ASSERT_OFF` | Turn off all AXI4 assertions |
| `+KVIPS_AXI4_ASSERT_KNOWN` | Add X/Z checks on AXI4 signals |
| `+KVIPS_AXI4_SB_OFF` | Turn off the AXI4 scoreboard |

## Troubleshooting

<details markdown="1">
<summary>Compile errors about missing include files</summary>

One of the `+incdir+` paths is missing or points at the wrong place. You need all three:

```bash
+incdir+${KVIPS_ROOT}/common/sv
+incdir+${KVIPS_ROOT}/axi4/sv/if
+incdir+${KVIPS_ROOT}/axi4/sv/uvm
```
</details>

<details markdown="1">
<summary>Virtual interface is null</summary>

The interface was not in `uvm_config_db` when the agent looked for it, or the path does not match the agent's hierarchy. Set it before `run_test()` and check the path string:

```systemverilog
uvm_config_db#(virtual axi4_if#(...))::set(null, "*.axi_agent*", "vif", axi_if);
```
</details>

<details markdown="1">
<summary>Simulation hangs</summary>

Usually a handshake that never completes. Check that every VALID has a READY driver, that reset deasserts, and that the test timeout is long enough for the traffic you generate.
</details>

## Next steps

- The [AXI4 guide]({{ '/vips/axi4/' | relative_url }}) and the [integration guide](https://github.com/kiranreddi/kvips/blob/main/axi4/docs/integration_guide.md) cover the full configuration surface.
- [Best practices]({{ '/docs/best-practices/' | relative_url }}) has the patterns that keep a regression stable.
- The [FAQ]({{ '/docs/faq/' | relative_url }}) answers the common setup questions. Anything else goes to the [issue tracker](https://github.com/kiranreddi/kvips/issues).

KVIPS is released under the [MIT License](https://github.com/kiranreddi/kvips/blob/main/LICENSE).
