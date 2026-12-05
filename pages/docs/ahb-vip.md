---
layout: docs
title: AHB VIP
description: AHB-Lite bursts, wait states and error responses, with optional AHB Full signals, in one compiled image.
permalink: /docs/ahb-vip/
---

## Overview

The AHB VIP verifies AMBA AHB-Lite interfaces and covers part of AHB Full. One compiled image handles both; `+AHB_MODE` selects the mode at runtime. It assumes a single master, so multi-master arbitration is out of scope for now.

### Master agent

- Single and burst transfers (INCR4/8/16, WRAP4/8/16)
- Configurable address/control pipelining
- Variable HSIZE (byte/half/word/dword)
- Configurable inter-transaction delays
- Runtime mode switch: AHB-Lite vs AHB Full

### Slave agent

- Byte-addressable memory model
- Configurable wait states (HREADY control)
- Error injection (OKAY/ERROR responses)
- Address range-based error injection
- BUSY insertion between burst beats

### Protocol checkers

- Hold-stability assertions while stalled
- Known/X checks on control signals
- AHB-Lite response legality (no RETRY/SPLIT)
- Burst legality and boundary checks
- Runtime assertion enable/disable switches

### Checking and debug

- Monitor-based expected memory scoreboard
- Transaction reconstruction and logging
- Functional coverage (size, burst, stalls, responses)
- Performance statistics and counters
- End-of-test summary reporting

## Choosing AHB-Lite or AHB Full

Select the mode at runtime:

```bash
# AHB-Lite mode (default) - single master, OKAY/ERROR responses only
+AHB_MODE=AHB_LITE

# AHB Full mode - extended features (arbiter support planned)
+AHB_MODE=AHB_FULL
```

AHB-Lite mode allows only OKAY and ERROR responses. AHB Full mode adds the two-cycle RETRY and SPLIT responses, driven as directed cases. Arbitration between masters and interconnect-level SPLIT routing are not implemented.

## RTL-DUT verification

The `ahb/examples/uvm_dut/` bench drives a synthesizable AHB RAM, initialised at reset, with the VIP master. Six tests cover single transfers, INCR and WRAP bursts, fixed wait states, back-to-back stress and AHB Full mode. A run passes only with real read and write handshakes, no responder errors, no scoreboard mismatches, and, for the wait-state test, proof that wait states actually happened.

```bash
make -C ahb/examples regress-rtl-questa USE_LSF=1
make -C ahb/examples regress-rtl-vcs USE_LSF=1
make -C ahb/examples regress-rtl-xcelium USE_LSF=1
make -C ahb/examples rtl-questa RTL_TEST=ahb_dut_full_mode_test PLUSARGS='+AHB_MODE=AHB_FULL'
```

Verilator runs the same list in CI. Treat the commercial simulator logs as the real sign-off, since Verilator skips the assertions. Details are in the [AHB DUT notes](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/dut_verification.md).

## Quick start

### Run the examples

From the repository root:

```bash
cd ahb/examples/

# List available tests
make list-tests

# Run smoke test on Questa
make questa TEST=ahb_smoke_test

# Run with AHB Full mode
make questa TEST=ahb_smoke_test PLUSARGS='+AHB_MODE=AHB_FULL'

# Run wait state test on VCS
make vcs TEST=ahb_wait_state_test

# Run stress test on Xcelium
make xcelium TEST=ahb_random_stress_test

# Run on Verilator
make verilator TEST=ahb_smoke_test

# Full Verilator regression
make regress-verilator

# RTL-DUT regression (commercial simulator)
make regress-rtl-questa USE_LSF=1

# Run with LSF (if tools require job scheduler)
make questa USE_LSF=1 TEST=ahb_smoke_test
```

Verilator skips the SVA assertions.

### Back-to-back tests

`make -C ahb/examples list-tests` prints the full list. The main ones:

| Test | What it checks |
|---|---|
| `ahb_smoke_test` | SINGLE reads and writes |
| `ahb_single_read_write_test` | Single transfers across sizes |
| `ahb_incr_burst_test` | INCR4/8/16 bursts |
| `ahb_wrap_burst_test` | WRAP4/8/16 bursts and wrap addressing |
| `ahb_wait_state_test` | Slave wait states and hold stability |
| `ahb_back_to_back_test` | Bursts with minimal gaps |
| `ahb_busy_test` | BUSY cycles between burst beats |
| `ahb_boundary_test` | 1KB boundary handling |
| `ahb_error_response_test` | Two-cycle ERROR responses |
| `ahb_legality_test` | Master-side legality guard |
| `ahb_big_endian_test` | Big-endian byte-lane mapping |
| `ahb_security_policy_test` | Security policy callback on HNONSEC/HPROT |
| `ahb_full_retry_test` | Directed RETRY in AHB Full mode |
| `ahb_full_split_test` | Directed SPLIT in AHB Full mode |
| `ahb_reset_recovery_test` | Traffic resumes cleanly after reset |
| `ahb_random_stress_test` | Random bursts, sizes and stalls |

### RTL-DUT tests

| Test | What it checks |
|---|---|
| `ahb_dut_smoke_test` | Single transfers, write then read back |
| `ahb_dut_incr_burst_test` | INCR4/8/16 bursts |
| `ahb_dut_wrap_burst_test` | WRAP4/8/16 bursts |
| `ahb_dut_wait_state_test` | Fixed wait states |
| `ahb_dut_stress_test` | Mixed back-to-back traffic |
| `ahb_dut_full_mode_test` | The same traffic with `+AHB_MODE=AHB_FULL` |

## Architecture

### Component hierarchy

```
ahb_env
├── ahb_agent (master)
│   ├── ahb_sequencer
│   ├── ahb_master_driver
│   └── ahb_monitor
├── ahb_agent (slave)
│   ├── ahb_sequencer
│   ├── ahb_slave_driver
│   └── ahb_monitor
├── ahb_scoreboard
└── ahb_txn_logger (optional)
```

### Directory structure

```
kvips/ahb/
├── sv/
│   ├── if/
│   │   └── ahb_if.sv              # AHB interface + clocking blocks
│   ├── assertions/
│   │   └── ahb_if_sva.svh         # Protocol assertions (SVA)
│   ├── pkg/
│   │   ├── ahb_types_pkg.sv       # Type definitions, enums
│   │   └── ahb_uvm_pkg.sv         # UVM package
│   └── uvm/
│       ├── ahb_cfg.svh             # Configuration object
│       ├── ahb_transaction.svh     # Transaction item
│       ├── ahb_sequencer.svh       # Sequencer
│       ├── ahb_master_driver.svh   # Master driver
│       ├── ahb_slave_driver.svh    # Slave driver
│       ├── ahb_monitor.svh         # Passive monitor
│       ├── ahb_scoreboard.svh      # Data integrity checker
│       ├── ahb_agent.svh           # Agent wrapper
│       ├── ahb_env.svh             # Environment
│       ├── ahb_sequences.svh       # Sequence library
│       └── ahb_txn_logger.svh      # Transaction logger
├── docs/
│   ├── user_guide.md              # Detailed usage guide
│   ├── integration_guide.md       # Integration instructions
│   ├── dut_verification.md        # RTL-DUT topology and evidence gate
│   ├── supported_features.md      # Feature list & roadmap
│   ├── assertions.md              # Assertion documentation
│   ├── testplan.md                # Test coverage plan
│   └── directory_structure.md     # File organization
├── examples/
│   ├── uvm_back2back/             # Self-contained VIP-to-VIP demo
│   └── uvm_dut/                   # KVIPS master to synthesizable RAM DUT
└── README.md                       # Quick reference
```

## Configuration

### Main configuration fields

```systemverilog
class ahb_cfg extends uvm_object;
  
  // Protocol Mode
  ahb_mode_t mode = AHB_MODE_LITE;  // AHB_MODE_LITE or AHB_MODE_FULL
  
  // Slave Configuration - Wait States
  bit        allow_wait_states = 1;
  int unsigned min_wait = 0;        // Minimum wait cycles
  int unsigned max_wait = 5;        // Maximum wait cycles
  
  // Slave Configuration - Error Injection
  bit        err_enable = 0;        // Enable error injection
  bit [31:0] err_addr_lo = 0;       // Error range start
  bit [31:0] err_addr_hi = 0;       // Error range end
  int unsigned err_pct = 10;        // Error probability %
  
  // Master Configuration - Burst Policy
  bit        allow_bursts = 1;      // Enable burst transfers
  bit        allow_wrap = 1;        // Enable WRAP bursts
  int unsigned max_incr_len = 16;   // Max INCR burst length
  
  // Debug & Coverage
  bit        trace_enable = 0;      // Transaction tracing
  bit        coverage_enable = 1;   // Coverage sampling
  
  // Assertion Control
  bit        assertions_enable = 1; // Enable SVA checks
  
  // Address Configuration
  bit [31:0] addr_min = 32'h0000_0000;
  bit [31:0] addr_max = 32'hFFFF_FFFF;
  
endclass
```

### Plusargs

```bash
# Protocol mode selection
+AHB_MODE=AHB_LITE       # Default: AHB-Lite mode
+AHB_MODE=AHB_FULL       # AHB Full mode

# Debug options
+VIP_TRACE               # Enable transaction tracing
+UVM_VERBOSITY=UVM_HIGH  # Verbose UVM messaging

# Scoreboard options
+KVIPS_AHB_SB_WARN_UNINIT  # Warn on reads from uninitialized memory
```

## Feature status

This mirrors [`ahb/docs/supported_features.md`](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/supported_features.md), which is the authoritative list.

### Supported in v0.1

- Single-bus, single-master operation, AHB-Lite style
- `+AHB_MODE=AHB_LITE|AHB_FULL` selects the mode in one build
- OKAY and ERROR responses in Lite mode; directed RETRY and SPLIT in Full mode
- AHB5 `HNONSEC` carried through the interface, driver, monitor and transaction item
- An optional `ahb_security_policy` callback that can reject accesses by address, HNONSEC, HPROT and direction
- SINGLE, INCR4/8/16 and WRAP4/8/16 transfers, HSIZE from byte to double-word
- Slave wait states (configurable min and max) and error injection by address range or probability
- BUSY insertion between burst beats
- Master-side legality checks: alignment, bus width, fixed burst length, wrap alignment, 1KB boundaries
- Little- or big-endian byte-lane mapping in the reference memory and scoreboard
- HMASTER metadata on transactions (scheduling is still single-master)
- SVA for hold stability under stall, X checks on control, Lite response legality, and Full-mode RETRY/SPLIT behaviour
- Monitor coverage for direction, size, burst, stalls and responses, with crosses

### Not implemented yet

- Multi-master arbitration, HMASTER behaviour and scheduling
- Interconnect-level `HSPLITx` routing and SPLIT ownership
- Wrap and burst-length legality assertions beyond the driver-side guard
- Multiple slave regions behind an address decoder
- Negative benches that break protocol rules on purpose to prove the checkers fire
- UVM transaction recording wired through every component (the config hooks exist)

## Bringing up a new design

Run these in order, so the first failure points at the feature that broke.

1. Basic transfers:
   ```bash
   make questa TEST=ahb_smoke_test
   ```
   SINGLE reads and writes.

2. Wait states:
   ```bash
   make questa TEST=ahb_wait_state_test
   ```
   Slave stalls and hold stability.

3. Burst stress:
   ```bash
   make questa TEST=ahb_back_to_back_test
   make questa TEST=ahb_random_stress_test
   ```
   Burst types and random traffic.

4. Error responses:
   ```bash
   make questa TEST=ahb_error_response_test
   ```
   ERROR responses.

### Debug switches

```bash
# Verbose UVM messaging
+UVM_VERBOSITY=UVM_HIGH

# Enable transaction tracing
+VIP_TRACE

# Warn on uninitialized memory reads
+KVIPS_AHB_SB_WARN_UNINIT

# Waveform dumping
+KVIPS_WAVES
```

## Reference documents

These live in [`ahb/docs/`](https://github.com/kiranreddi/kvips/tree/main/ahb/docs/) in the repository:

- [User guide](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/user_guide.md): Detailed configuration and usage
- [Integration guide](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/integration_guide.md): Step-by-step integration
- [Supported features](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/supported_features.md): Complete feature list
- [Assertions](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/assertions.md): SVA checker documentation
- [Testplan](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/testplan.md): Test coverage mapping
- [Directory structure](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/directory_structure.md): File organization

## Integration

### Minimal testbench

```systemverilog
// 1. Instantiate AHB interface
ahb_if ahb_if_inst (
    .HCLK(clk),
    .HRESETn(rst_n)
);

// 2. In your UVM environment
class my_env extends uvm_env;
    ahb_env ahb_env_inst;
    
    function void build_phase(uvm_phase phase);
        super.build_phase(phase);
        
        // Create AHB configuration
        ahb_cfg cfg = ahb_cfg::type_id::create("cfg");
        cfg.mode = AHB_MODE_LITE;
        cfg.allow_wait_states = 1;
        cfg.max_wait = 5;
        cfg.trace_enable = 1;
        
        // Set virtual interface
        if (!uvm_config_db#(virtual ahb_if)::get(this, "", "vif", cfg.vif))
            `uvm_fatal("ENV", "Failed to get AHB interface")
        
        // Create environment
        uvm_config_db#(ahb_cfg)::set(this, "ahb_env_inst", "cfg", cfg);
        ahb_env_inst = ahb_env::type_id::create("ahb_env_inst", this);
    endfunction
endclass

// 3. Start sequences
class my_test extends uvm_test;
    task run_phase(uvm_phase phase);
        ahb_single_seq seq;
        phase.raise_objection(this);
        
        seq = ahb_single_seq::type_id::create("seq");
        seq.addr = 32'h1000;
        seq.data = 32'hDEADBEEF;
        seq.is_write = 1;
        seq.start(env.ahb_env_inst.master_agent.sequencer);
        
        phase.drop_objection(this);
    endtask
endclass
```

## Where the tests live

Back-to-back tests are in `ahb/examples/uvm_back2back/`, DUT tests in `ahb/examples/uvm_dut/`:

```
examples/
├── tb/
│   ├── top.sv                  # Top-level testbench
│   └── test_pkg.sv             # Test package
├── tests/
│   ├── ahb_base_test.sv
│   ├── ahb_smoke_test.sv
│   ├── ahb_wait_state_test.sv
│   ├── ahb_back_to_back_test.sv
│   └── ahb_random_stress_test.sv
└── sim/
    ├── Makefile
    ├── run_questa.sh
    ├── run_vcs.sh
    └── run_xcelium.sh
```

## Simulator versions

The maintainer last ran the AHB VIP on Questa 2025.3_2, VCS 2025.06_1 and Xcelium 25.03.007. Verilator runs in CI on every change. See [validation status]({{ '/vips/#validation-status' | relative_url }}).
