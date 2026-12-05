---
layout: docs
title: APB VIP
description: APB3 and APB4 in one compiled image, with wait states, PSLVERR injection, byte strobes and protection checks.
permalink: /docs/apb-vip/
---

## Overview

The APB VIP verifies AMBA APB3 and APB4 interfaces, usually register blocks and slow peripherals. One compiled image handles both protocols; you pick one at runtime, so a regression can cover APB3 and APB4 without a second build.

### Master agent

- Setup/access phase sequencing
- Configurable PSEL drop/continuous modes
- APB3/APB4 protocol compliance
- Configurable address/data widths
- PPROT generation (APB4)
- PSTRB byte-lane control (APB4)

### Slave agent

- Word-addressed memory model
- Configurable wait states (PREADY control)
- Error injection (PSLVERR responses)
- Address range-based error injection
- PSTRB-aware byte-lane writes (APB4)
- Multiple PSEL support

### Protocol checkers

- Setup/access phase timing validation
- Signal stability assertions
- APB3-specific checks
- APB4-specific checks (PPROT, PSTRB)
- Runtime assertion enable/disable switches
- PSEL/PENABLE sequencing checks

### Checking and debug

- Expected memory scoreboard
- Transaction reconstruction on completion
- Functional coverage collection
- Optional transaction recording (UVM TR)
- Configurable trace levels
- Read data integrity checking

## Choosing APB3 or APB4

The interface always carries the APB4 signals (`PPROT`, `PSTRB`). The mode decides what the VIP does with them:

```bash
# APB3 mode - legacy compatibility
+APB_PROTOCOL=APB3
# Master forces PSTRB='1, PPROT=0
# APB4-only assertions are disabled

# APB4 mode (default) - full APB4 features
+APB_PROTOCOL=APB4
# PPROT and PSTRB are actively driven
# All APB4 assertions are enabled
```

In APB3 mode the master drives `PSTRB` to all ones and `PPROT` to zero, and the APB4-only assertions switch off.

## Quick start

### Run the examples

From the repository root:

```bash
cd apb/examples/

# List available tests
make list-tests

# Run smoke test on Questa with APB4
make questa TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'

# Run with APB3 mode
make questa TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB3'

# Run on VCS
make vcs TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'

# Run on Xcelium
make xcelium TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'

# Run on Verilator
make verilator TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'

# Full Verilator regression
make regress-verilator

# Run with LSF (if tools require job scheduler)
# source <path-to-lsf>/conf/profile.lsf
make questa USE_LSF=1 TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'
```

Verilator skips the SVA assertions.

### Back-to-back tests

| Test | What it checks | Protocol |
|-----------|-------------|----------|
| `apb_b2b_smoke_test` | Basic reads and writes | APB3/APB4 |
| `apb_b2b_wait_state_test` | Slave wait states (PREADY low) | APB3/APB4 |
| `apb_b2b_error_injection_test` | PSLVERR responses | APB3/APB4 |
| `apb_b2b_apb4_strobe_mask_test` | Byte-lane writes through PSTRB | APB4 only |
| `apb_b2b_apb4_pprot_variation_test` | PPROT values | APB4 only |
| `apb_b2b_random_stress_test` | Random mixed traffic | APB3/APB4 |
| `apb_b2b_back_to_back_test` | Transfers with no idle cycles between them | APB3/APB4 |
| `apb_b2b_reset_sanity_test` | Bus state through reset | APB3/APB4 |

## APB4 RTL-DUT verification

The [`apb/examples/uvm_dut/`](https://github.com/kiranreddi/kvips/tree/main/apb/examples/uvm_dut/) flow connects the APB4 master to a byte-addressed RAM written in plain RTL, instead of the VIP slave used in the back-to-back bench. Its eight tests cover deterministic readback, continuous transfers, `PSTRB`, `PPROT`, wait states, the edge of the mapped range, `PSLVERR` on unmapped addresses, and random APB4 traffic.

Run the gated regressions from the repository root:

```bash
make -C apb/examples regress-rtl-questa USE_LSF=1
make -C apb/examples regress-rtl-vcs USE_LSF=1
make -C apb/examples regress-rtl-xcelium USE_LSF=1
```

A test passes only if the monitor saw real handshakes, errors appeared exactly where expected, and there are no protocol, UVM or simulator errors and no scoreboard mismatches. GitHub Actions runs the same list on Verilator. The full matrix, and what a single-slave setup cannot cover, are in the [APB4 DUT milestone notes](https://github.com/kiranreddi/kvips/blob/main/apb/docs/dut_verification.md).

## Architecture

### Component hierarchy

```
apb_env
├── apb_agent (master)
│   ├── apb_sequencer
│   ├── apb_master_driver
│   └── apb_monitor
├── apb_agent (slave)
│   ├── apb_sequencer
│   ├── apb_slave_driver
│   └── apb_monitor
├── apb_scoreboard
└── apb_txn_logger (optional)
```

### Directory structure

```
kvips/apb/
├── sv/
│   ├── if/
│   │   └── apb_if.sv              # APB interface + clocking blocks
│   ├── assertions/
│   │   └── apb_if_sva.svh         # Protocol assertions (SVA)
│   ├── pkg/
│   │   ├── apb_types_pkg.sv       # Type definitions, enums
│   │   └── apb_uvm_pkg.sv         # UVM package
│   └── uvm/
│       ├── apb_cfg.sv             # Configuration object
│       ├── apb_txn.sv             # Transaction item
│       ├── apb_sequencer.sv       # Sequencer
│       ├── apb_master_driver.sv   # Master driver
│       ├── apb_slave_driver.sv    # Slave driver/responder
│       ├── apb_monitor.sv         # Passive monitor
│       ├── apb_scoreboard.sv      # Data integrity checker
│       ├── apb_agent.sv           # Agent wrapper
│       ├── apb_env.sv             # Environment
│       └── sequences/
│           ├── apb_base_seq.sv
│           ├── apb_single_seq.sv
│           └── apb_burst_seq.sv
├── docs/
│   ├── user_guide.md              # Detailed usage guide
│   ├── integration_guide.md       # Integration instructions
│   ├── supported_features.md      # Feature list & roadmap
│   ├── assertions.md              # Assertion documentation
│   ├── testplan.md                # Test coverage plan
│   ├── directory_structure.md     # File organization
│   └── dut_verification.md        # APB4 RTL-DUT milestone
├── examples/
│   ├── uvm_back2back/             # Self-contained VIP-to-VIP demo
│   └── uvm_dut/                   # APB4 master to RTL-DUT integration
└── README.md                       # Quick reference
```

## Configuration

### Main configuration fields

```systemverilog
class apb_cfg extends uvm_object;
  
  // Protocol Selection
  apb_protocol_t protocol = APB4;  // APB3 or APB4
  
  // Address/Data Configuration
  int unsigned addr_width = 32;
  int unsigned data_width = 32;
  int unsigned nsel = 1;           // Number of PSEL signals
  
  // Master Configuration
  bit drop_psel_between = 1;       // Drop PSEL between transactions
  int unsigned sel_index = 0;      // Which PSEL to drive (0..nsel-1)
  
  // Slave Configuration - Wait States
  bit        allow_wait_states = 1;
  int unsigned min_wait_cycles = 0;  // Minimum PREADY=0 cycles
  int unsigned max_wait_cycles = 5;  // Maximum PREADY=0 cycles
  
  // Slave Configuration - Error Injection
  bit        err_enable = 0;         // Enable PSLVERR injection
  bit [31:0] err_addr_lo = 0;        // Error range start
  bit [31:0] err_addr_hi = 0;        // Error range end
  int unsigned err_pct = 10;         // Error probability %
  
  // APB4-Specific Configuration
  bit        randomize_pprot = 1;    // Random PPROT generation
  bit        randomize_pstrb = 0;    // Random PSTRB (0=full strobes)
  
  // Debug & Coverage
  bit        trace_enable = 0;       // Transaction tracing
  bit        coverage_enable = 1;    // Coverage sampling
  
  // Assertion Control
  bit        assertions_enable = 1;  // Enable SVA checks
  
  // Memory Configuration
  bit [31:0] mem_base = 32'h0000_0000;
  bit [31:0] mem_size = 32'h0001_0000;
  
endclass
```

### Plusargs

```bash
# Protocol mode selection
+APB_PROTOCOL=APB3       # APB3 mode
+APB_PROTOCOL=APB4       # APB4 mode (default)

# Debug options
+VIP_TRACE               # Enable transaction tracing
+UVM_VERBOSITY=UVM_HIGH  # Verbose UVM messaging

# Scoreboard options
+KVIPS_APB_SB_WARN_UNINIT  # Warn on reads from uninitialized memory
```

## Feature details

### APB3

- Master driver with setup/access phase sequencing
- Optional drop/continuous PSEL style
- Slave responder with word-addressed memory model
- Configurable wait-state insertion (PREADY control)
- Error injection (PSLVERR) by address range
- Monitor with transaction reconstruction
- Scoreboard with expected memory model
- Read data integrity checking

### APB4 additions

- PPROT signal generation and checking
  - Optional randomization
  - Protocol-aware constraints
- PSTRB byte-lane strobing
  - Byte-lane masked writes in memory model
  - Optional randomization or full strobes
- APB4-specific assertions
  - Automatically enabled in APB4 mode
  - Gated off in APB3 mode

### Multiple slaves

- Vector PSEL[NSEL-1:0] interface support
- Configurable NSEL parameter
- Master selects specific sel_index

### Limitations and plans

#### Limitations
- The slave memory model is a plain memory, not a register model.
- There are no deliberate protocol-violation modes yet.
- Constrained-random scenarios are still thin.

#### Planned
- Register abstraction layer (RAL) integration
- Advanced error injection modes
- Protocol violation tests
- Formal verification property exports
- Performance monitoring
- Multi-master arbitration scenarios

## APB3 and APB4 compared

| Feature | APB3 | APB4 |
|---|---|---|
| PSEL/PENABLE | Yes | Yes |
| PADDR/PWDATA/PRDATA | Yes | Yes |
| PWRITE | Yes | Yes |
| PREADY | Yes | Yes |
| PSLVERR | Yes | Yes |
| PPROT[2:0] | No | Yes |
| PSTRB[n-1:0] | No | Yes |
| Write granularity | Full word only | Byte-lane selective |
| Protection types | None | Normal, privileged, secure |

## Bringing up a new design

Run these in order. Each one adds one behaviour, so the first failure points at the feature that broke.

1. Basic APB4 transfers:
   ```bash
   make questa TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'
   ```
   Basic APB4 reads and writes.

2. APB3 mode:
   ```bash
   make questa TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB3'
   ```
   The same traffic in APB3 mode.

3. Wait states:
   ```bash
   make questa TEST=apb_b2b_wait_state_test PLUSARGS='+APB_PROTOCOL=APB4'
   ```
   Slave stalls on PREADY.

4. Byte strobes (APB4 only):
   ```bash
   make questa TEST=apb_b2b_apb4_strobe_mask_test PLUSARGS='+APB_PROTOCOL=APB4'
   ```
   Byte-lane writes.

5. Error responses:
   ```bash
   make questa TEST=apb_b2b_error_injection_test PLUSARGS='+APB_PROTOCOL=APB4'
   ```
   PSLVERR responses.

6. Random stress:
   ```bash
   make questa TEST=apb_b2b_random_stress_test PLUSARGS='+APB_PROTOCOL=APB4'
   ```
   Mixed random traffic.

### Debug switches

```bash
# Verbose UVM messaging
+UVM_VERBOSITY=UVM_HIGH

# Enable transaction tracing
+VIP_TRACE

# Warn on uninitialized memory reads
+KVIPS_APB_SB_WARN_UNINIT

# Waveform dumping
+KVIPS_WAVES

# Protocol mode selection
+APB_PROTOCOL=APB3  # or APB4
```

## Reference documents

These live in [`apb/docs/`](https://github.com/kiranreddi/kvips/tree/main/apb/docs/) in the repository:

- [User guide](https://github.com/kiranreddi/kvips/blob/main/apb/docs/user_guide.md): Detailed configuration and usage
- [Integration guide](https://github.com/kiranreddi/kvips/blob/main/apb/docs/integration_guide.md): Step-by-step integration
- [Supported features](https://github.com/kiranreddi/kvips/blob/main/apb/docs/supported_features.md): Complete feature list
- [Assertions](https://github.com/kiranreddi/kvips/blob/main/apb/docs/assertions.md): SVA checker documentation
- [Testplan](https://github.com/kiranreddi/kvips/blob/main/apb/docs/testplan.md): Test coverage mapping
- [Directory structure](https://github.com/kiranreddi/kvips/blob/main/apb/docs/directory_structure.md): File organization
- [Apb4 dut verification](https://github.com/kiranreddi/kvips/blob/main/apb/docs/dut_verification.md): Executable DUT test matrix and evidence rules

## Integration

### Minimal testbench

```systemverilog
// 1. Instantiate APB interface
apb_if #(
    .ADDR_W(32),
    .DATA_W(32),
    .NSEL(1)
) apb_if_inst (
    .PCLK(clk),
    .PRESETn(rst_n)
);

// 2. In your UVM environment
class my_env extends uvm_env;
    apb_env apb_env_inst;
    
    function void build_phase(uvm_phase phase);
        super.build_phase(phase);
        
        // Create APB configuration
        apb_cfg cfg = apb_cfg::type_id::create("cfg");
        cfg.protocol = APB4;
        cfg.allow_wait_states = 1;
        cfg.max_wait_cycles = 3;
        cfg.trace_enable = 1;
        
        // Set virtual interface
        if (!uvm_config_db#(virtual apb_if)::get(this, "", "vif", cfg.vif))
            `uvm_fatal("ENV", "Failed to get APB interface")
        
        // Create environment
        uvm_config_db#(apb_cfg)::set(this, "apb_env_inst", "cfg", cfg);
        apb_env_inst = apb_env::type_id::create("apb_env_inst", this);
    endfunction
endclass

// 3. Start sequences
class my_test extends uvm_test;
    task run_phase(uvm_phase phase);
        apb_single_seq seq;
        phase.raise_objection(this);
        
        // Write to register
        seq = apb_single_seq::type_id::create("seq");
        seq.addr = 32'h1000;
        seq.data = 32'hCAFEBABE;
        seq.is_write = 1;
        seq.strb = 4'hF;  // All bytes (APB4)
        seq.start(env.apb_env_inst.master_agent.sequencer);
        
        // Read back
        seq = apb_single_seq::type_id::create("seq");
        seq.addr = 32'h1000;
        seq.is_write = 0;
        seq.start(env.apb_env_inst.master_agent.sequencer);
        
        phase.drop_objection(this);
    endtask
endclass
```

## Where the tests live

Back-to-back tests are in `apb/examples/uvm_back2back/`. The APB4 RTL-DUT tests are in `apb/examples/uvm_dut/`:

```
examples/
├── tb/
│   ├── top.sv                  # Top-level testbench
│   └── test_pkg.sv             # Test package
├── tests/
│   ├── apb_base_test.sv
│   ├── apb_b2b_smoke_test.sv
│   ├── apb_b2b_wait_state_test.sv
│   ├── apb_b2b_error_injection_test.sv
│   ├── apb_b2b_apb4_strobe_mask_test.sv      # APB4 only
│   └── apb_b2b_random_stress_test.sv
└── sim/
    ├── Makefile
    ├── run_questa.sh
    ├── run_vcs.sh
    └── run_xcelium.sh

uvm_dut/
├── tb/dut/apb_ram_slave.sv       # Signal-level APB4 RAM DUT
├── tb/tests/                     # Eight DUT-focused UVM tests
└── sim/                          # Commercial and Verilator runners
```

## Simulator versions

The maintainer last ran the APB VIP on Questa 2025.3_2, VCS 2025.06_1 and Xcelium 25.03.007. Verilator runs in CI on every change. See [validation status]({{ '/vips/#validation-status' | relative_url }}) for the other VIPs.
