# Changelog

All notable changes to KVIPS. Dates are release dates; the format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- `scripts/kvips_txview.py`: decodes APB, AHB and AXI4 transactions from a VCD
  (text, CSV, JSON or an HTML page with a timeline). Tested on synthetic dumps
  and on real Verilator dumps whose counts match the UVM scoreboard. CI job
  `Transaction Viewer Tests`.
- AXI4 system scoreboard (`axi4_sys_scoreboard`) for an interconnect with N
  managers and M subordinates: checks routing against an address map, payload
  and response integrity, ID extension, lost or invented transactions, and
  exclusive access across managers. Example bench
  `axi4/examples/uvm_interconnect/` with an RTL 2x2 crossbar, four positive
  tests, and seven negative tests (six crossbar faults and one checker-level
  test of the exclusive model). Runs in the AXI4 DUT CI job.

## [0.2.1]

### Changed
- CI now builds Verilator v5.054 (was v5.048); the documented version follows.

### Fixed
- AHB master: the length it re-draws for an undefined-length INCR burst
  (`max_incr_len`) could carry the burst across a 1 KB boundary, which AHB
  forbids and the master's own legality check then reported as a fatal. The
  length is now limited to what is left in the 1 KB block. It showed up when
  a newer Verilator produced a different random sequence; the new
  `ahb_incr_1kb_clamp_test` hits it every time.

## [0.2.0]

### Added
- AXI4-Lite VIP: master and slave agents, SVA rules L1-L12 with negative
  tests, portable coverage, back-to-back and RTL-DUT benches.
- AXI4-Stream VIP: master and slave agents, SVA rules S1-S7 with negative
  tests, portable coverage, back-to-back and RTL-DUT benches.
- RAL adapters and predictors for APB, AHB and AXI4, with register tests.
- Portable functional coverage (`common/sv/cov/kvips_cov_pkg.sv`) that runs
  on every simulator, Verilator included, and checks a goal at end of test.
  Coverage closure tests reach 100% on APB, AHB, AXI4, AXI4-Lite and
  AXI4-Stream.
- APB assertion catalogue P1-P12 and AHB catalogue H1-H14, compiled under
  Verilator, each rule with a fault-injection negative test (`apb_fault_e`,
  `ahb_fault_e`; off by default).
- AXI4 assertion catalogue A1-A22, now compiled under Verilator, with a
  scripted-bus negative test per rule. A22 (VALIDs low in reset) is new.
- Verification plans (`<protocol>/docs/vplan.yaml`) for APB, AHB, AXI4,
  AXI4-Lite and AXI4-Stream, checked by `scripts/check_vplan.py` in CI. The
  checker accepts a list of assertions per rule and `fail:N` for rules
  checked by procedural code through the fail hook.
- `uvm_callback` hooks for APB, AHB and AXI4, following the AXI4-Stream
  pattern. Masters: `pre_send` (may edit the item) and `post_send`. Slaves:
  APB `setup_seen`/`pre_respond` (wait states, PSLVERR, read data), AHB
  `beat_seen` (response and wait states per beat), AXI4 `pick_resp`
  (response per AW/AR). Monitors: `observed`. Callback tests in each
  back-to-back bench check that every hook runs and that what it chose is
  what the monitor saw on the bus.
- APB5 signals, off by default: `PWAKEUP`, `PAUSER`, `PWUSER`, `PRUSER`,
  `PBUSER` (`+APB_PROTOCOL=APB5`). The master leads PSEL with PWAKEUP by
  `wakeup_lead_cycles`; the slave echoes PWUSER as PRUSER. New rules P13
  (PWAKEUP with PSEL, opt-in profile) and P14 (PAUSER/PWUSER stable), each
  with a negative test, and two positive APB5 tests.
- APB master-DUT example (`apb/examples/uvm_master_dut/`): the KVIPS slave
  agent answers a synthesizable RTL APB master, with six tests (wait states,
  PSEL held, PSLVERR counting, corrupted reads caught by the RTL checker,
  random runs). Runs in the APB DUT CI job.
- AHB master-DUT example (`ahb/examples/uvm_master_dut/`): the KVIPS slave
  agent answers a synthesizable, pipelined RTL AHB-Lite master, with eleven
  tests (back-to-back pipelining, INCR4 and mixed bursts, BUSY inside
  bursts, wait states, ERROR counting including mid-burst and
  callback-chosen errors, corrupted reads caught by the RTL checker, random
  runs). Runs in the AHB DUT CI job.
- AXI4 master-DUT example (`axi4/examples/uvm_master_dut/`): the KVIPS slave
  agent answers a synthesizable RTL AXI4 manager with up to four bursts in
  flight on separate IDs, with twelve tests (outstanding IDs, reordered B,
  interleaved R, back-pressure, 4 KB split, error counting, corrupted reads,
  random runs). Runs in the AXI4 DUT CI job.
- Package manifests: a FuseSoC core per VIP (`kvips:vip:<protocol>`, plus
  `kvips:vip:common`) and a root `Bender.yml`. `scripts/check_packages.py`
  and a CI job check that every named file exists and every VIP source is
  packaged, and that FuseSoC lists all six cores.

### Changed
- cocotb flow moved from cocotb 1.9.2 to 2.1.0 (`cocotb_tools.runner`,
  `Timer(..., unit=)`), which also works on Python 3.13 and newer. The run
  scripts upgrade an existing `.venv-cocotb` made with 1.x.

### Fixed
- AHB: the Verilator code paths of the master, slave, monitor and example
  RTL slave placed the data phase one cycle later than the AHB spec. They
  agreed with each other, so the benches passed, but they would not have
  interoperated with a compliant AHB component. All four now follow the
  spec timing; the `KVIPS_AHB_DUT_RAW_TIMING` workaround is gone.
- APB master drove PSTRB during reads (APB4 requires it low).
- APB master in continuous mode (`drop_psel_between = 0`) left a stale SETUP
  cycle on the bus between transfers.
- APB slave inserted one wait state more than `max_wait_cycles` asked for.
- APB example DUT range-checked reads using PSTRB.
- AHB coverage test: its error window was outside the generated address
  range, and `err_pct = 100` made every transfer an error.

- AXI4: A11 demanded alignment of a WRAP start address to the whole wrap
  container; the spec only requires alignment to the transfer size.
- AXI4: the outstanding-limit check (A21) could never fire on Verilator.

### Changed
- APB and AHB example run scripts compile with `--assert`, so the interface
  assertions run in Verilator CI.
