# KVIPS AXI4 VIP (UVM + SVA)

UVM-based AXI4 (full) VIP with:
- **Master** and **Slave** agents (BFMs) + passive **monitor**
- Built-in **memory model** slave for back-to-back demos
- **Scoreboard** (write-derived expected vs observed reads)
- **Assertions (SVA)** with runtime switches
- Optional **transaction recording** (UVM TR) and lightweight **performance stats**

Designed for IEEE 1800 SystemVerilog + Accellera UVM (validated on UVM-1.1d and UVM-1.2).

## Supported simulators (validated versions)
- Siemens Questa: `2025_3_2`
- Synopsys VCS: `2025.06_1`
- Cadence Xcelium: `25.03.007`

## Quick start (back-to-back demo)
See `kvips/axi4/examples/uvm_back2back/README.md`.

Common single-test usage (from repo root):
- Questa: `kvips/axi4/examples/uvm_back2back/sim/run_questa.sh +UVM_TESTNAME=axi4_b2b_test`
- VCS: `kvips/axi4/examples/uvm_back2back/sim/run_vcs.sh +UVM_TESTNAME=axi4_b2b_test`
- Xcelium: `kvips/axi4/examples/uvm_back2back/sim/run_xcelium.sh +UVM_TESTNAME=axi4_b2b_test`

Regression list:
- `kvips/axi4/examples/uvm_back2back/sim/tests_questa.list`
- Requirement coverage and open gaps: `kvips/axi4/docs/axi4_spec_coverage.md`
- Coverage targets and simulator-neutral replay input: `kvips/axi4/docs/coverage_targets.md`

## RTL-DUT validation

`kvips/axi4/examples/uvm_dut/` connects the AXI4 master to a byte-addressed
signal-level RAM DUT. Its 11 tests cover burst shapes, byte lanes, unaligned
accesses, 4KB boundaries, pipelining, DECERR, backpressure, and UVM RAL
access. The commercial regression gate checks real monitor handshakes, zero
protocol/UVM/simulator errors, and zero scoreboard mismatches:

```bash
make -C kvips/axi4/examples regress-rtl-questa USE_LSF=1
make -C kvips/axi4/examples regress-rtl-vcs USE_LSF=1
make -C kvips/axi4/examples regress-rtl-xcelium USE_LSF=1
```

See `kvips/axi4/docs/dut_verification.md` for the exact test matrix and
remaining single-device integration boundaries. Verilator is a CI-only path
for this DUT flow on the development workstation.

AXI4-Lite is kept as a distinct, standalone interface/example under
`kvips/axi4_lite/`; it is not represented by constraining the AXI4 Full agent.

## Repository layout
- `kvips/axi4/sv/if/` : `axi4_if` interface + modports + included SVA
- `kvips/axi4/sv/pkg/` : `axi4_types_pkg`, `axi4_uvm_pkg`
- `kvips/axi4/sv/uvm/` : agent, drivers, monitor, scoreboard, sequences
- `kvips/axi4/sv/assertions/` : `axi4_if_sva.svh` (included in `axi4_if`)
- `kvips/axi4/examples/` : runnable demos (Questa/VCS/Xcelium scripts)
- `kvips/axi4/examples/uvm_dut/` : RTL-DUT integration target and
  commercial-simulator regression scripts
- `kvips/axi4/docs/` : user guide, testplan, assertions, supported features, gap analyses

## Key capabilities
- **Bursts**: INCR/FIXED/WRAP; legality enforced for generated items (INCR up to 256 beats; FIXED/WRAP up to 16; WRAP lengths 2/4/8/16)
- **4KB rule**: generation avoids crossing; SVA checks enforce no 4KB crossing
- **Multiple outstanding**: optional pipelined master with per-direction and combined outstanding limits; optional conservative cross-direction serialization; monitor associates by **BID/RID** (supports slave B/R reordering across IDs and R beat interleaving while preserving same-ID order)
- **Exclusive accesses (AxLOCK)**: reservation tracking + EXOKAY/OKAY behavior (configurable max-bytes)
- **Error injection**: address-range and inclusive region-decode `SLVERR`/`DECERR` injection, plus per-direction error-rate injection
- **Delays/backpressure**: master AW/AR delay, W beat gaps, randomized RREADY/BREADY; independent slave AW/W/AR/B/R timing, random READY, accumulation, and outstanding-limit controls
- **Phase-oriented construction**: public address, data-beat, response, and READY-control helpers adapt to the transaction/configuration API
- **Slave memory**: configurable base/size/wrap, byte backdoor helpers, and selectable unwritten-read behavior (zero/fill/random/X)
- **Stats** (optional): cycle/handshake/stall counters, outstanding max, basic latency min/mean/max
- **Callbacks**: `axi4_master_cb` (`pre_send`, `post_send`, in both the simple and pipelined masters), `axi4_slave_cb` (`pick_resp` per AW/AR), `axi4_monitor_cb` (`observed`); exercised by `axi4_b2b_callback_test` and `axi4_b2b_callback_pipelined_test`

## Debug knobs
Plusargs (demo-friendly):
- `+VIP_TRACE` : verbose driver/monitor prints (UVM_INFO)
- `+VIP_TR` : UVM transaction recording hooks from monitor
- `+VIP_STATS` : enable monitor stats summary
- `+VIP_PIPE` / `+VIP_MAX_OUTS=<n>` : enable pipelined master and set outstanding

Important memory-model note:
- The supplied scoreboard models unwritten bytes as zero. When using `AXI4_UNINIT_FILL`, `AXI4_UNINIT_RANDOM`, or `AXI4_UNINIT_X`, disable the supplied scoreboard for those reads or replace it with an environment-specific checker.

Assertions:
- Disable all: `+KVIPS_AXI4_ASSERT_OFF`
- Enable X/Z checks: `+KVIPS_AXI4_ASSERT_KNOWN`
- Disable burst legality: `+KVIPS_AXI4_ASSERT_BURST_OFF`
- Disable exclusive restrictions: `+KVIPS_AXI4_ASSERT_EXCL_OFF`

Scoreboard:
- Disable: `+KVIPS_AXI4_SB_OFF`
- Warn on reads of unwritten bytes: `+KVIPS_AXI4_SB_WARN_UNINIT`

## Documentation
- `kvips/axi4/docs/user_guide.md`
- `kvips/axi4/docs/integration_guide.md`
- `kvips/axi4/docs/supported_features.md`
- `kvips/axi4/docs/testplan.md`
- `kvips/axi4/docs/dut_verification.md`
- `kvips/axi4/docs/reference_parity_audit.md`
- `kvips/axi4/docs/assertions.md`
- Gap analyses:
  - `kvips/axi4/docs/avery_gap_analysis.md`
  - `kvips/axi4/docs/questa_gap_analysis.md`

### Master-DUT mode (KVIPS slave against an RTL master)

`examples/uvm_master_dut/` turns the roles around: the DUT is an RTL AXI4
manager (`tb/dut/axi4_seq_master.sv`, synthesizable, lint-clean with
`verilator -Wall`) that writes a block of words as INCR bursts and reads them
back with its own checker. It keeps up to four bursts in flight on separate
IDs, routes B and R by ID, splits bursts at 4 KB and can throttle
BREADY/RREADY and gap WVALID. The KVIPS slave agent answers it; the KVIPS
monitor, protocol checker, scoreboard and assertions check the master's side.
Twelve tests cover single-beat and 16-beat bursts, outstanding IDs, B
reordering and R interleaving by the slave, back-pressure, the 4 KB split,
SLVERR/DECERR counting (range, mid-burst, callback-chosen), corrupted reads
caught by the RTL checker, and random runs.

```bash
axi4/examples/uvm_master_dut/sim/regress_verilator.sh
```

