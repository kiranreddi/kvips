# Changelog

All notable changes to KVIPS. Dates are release dates; the format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added
- AXI5 VIP in `axi5/` (AMBA AXI Protocol Specification, Issue L), separate from
  the AXI4 VIP, with its own interface, packages and FuseSoC core
  (`kvips:vip:axi5`). The AXI5 features it supports:
  - Atomic transactions: all four kinds, eight operations, both byte orders
    and every size, carried out by the slave, with a second model in the
    scoreboard.
  - Unique ID indicator, poison, data-check parity (`Odd_Parity_Byte_Data`),
    wake-up, trace and loopback.

  Each feature is a property in the agent config and is off by default. The
  interface assertions add rules A23 to A33, and the UVM checker covers the
  same rules. The back-to-back bench runs 104 tests on Verilator 5.054: the 67
  carried over from AXI4, plus atomic known-answer, random and pipelined tests,
  seven slave fault tests and 20 negative assertion tests. New CI job
  `AXI5 BK2BK CI`.
- AXI5 extensions: RME (`AxNSE`), Memory Encryption Contexts (`AxMECID`),
  Non-secure access IDs, PBHA, subsystem ID, MPAM, untranslated transactions
  v1 to v4 (stream and substream IDs, the four SMMU flows, translated and
  untranslated requests mixed), 3-bit `BRESP`/`RRESP` with TRANSFAULT, the
  Busy indicator, QoS accept, and parity on every signal
  (`Check_Type = Odd_Parity_Byte_All`). Each is a property in the agent config
  and is off by default. `axi5_ext_gen` picks legal attributes for a link.
  Assertions A34 to A52, with the same checks in the UVM checker; each has a
  negative or fault test. The back-to-back regression is now 136 tests.
- AXI5 bench against third-party RTL (`axi5/examples/uvm_pulp_atomics`): the
  KVIPS master drives atomics into pulp-platform's `axi_riscv_atomics` (v0.8.3,
  fetched and pinned by `scripts/fetch-pulp-atomics.sh`), with a KVIPS slave as
  the memory behind it. All 819 atomics the adapter carried out across the four
  tests matched the KVIPS reference model. The KVIPS checks found four places
  where the adapter departs from the spec; the bench README lists them, with the
  workaround each test uses. New CI job `AXI5 third-party RTL CI`.
- AXI5 sequences: `allow_big_endian` and `compare_max_bytes` knobs. AXI5
  master: `atomic_id_both_channels`, for a subordinate that cannot handle an
  AtomicStore sharing its ID with an outstanding read.
- Seeds and run records. Every simulation started through a bench's
  `run_verilator.sh` can be given a seed (`KVIPS_SEED=N` or
  `+verilator+seed+N`, 1 to 2147483647, anything else is rejected) and writes a
  run record (`run.json`, schema `kvips.run/1`: test, seed, result, start and
  finish time, simulator version, git commit) and a log header and footer
  (`Date:`, `Simulation seed:`, `FINAL RESULT:`). cocotb runs take the same seed
  and record the cocotb and Verilator versions. See `docs/regression-manifest.md`.
- `scripts/kvips_regress_bundle.py` runs a bench over tests and seeds and
  collects logs, run records and a `regression.json` summary in one folder.
- Sentinel DV integration: `scripts/kvips_sentinel.py` indexes a regression
  bundle with Sentinel DV, checks the index against the run records, and names
  failing seeds with their evidence. The bundle works with the published
  `sentinel-dv` 2.3.1 unchanged. Run times are only right in builds that read the
  log's `Date:` line; the published 2.3.1 uses the index time and `verify`
  warns about it. A planted-fault option in the interconnect bench
  (`+KVIPS_IC_FAULT_AT_SEED=N`) gives a regression with one known-bad seed. New
  CI jobs `Sentinel DV Triage` and `Script Checks`. See `docs/sentinel-dv.md`.
- `scripts/check_versions.py` fails CI if the Verilator or cocotb version named in
  the devcontainer, pre-commit config, READMEs or run scripts differs from the
  CI pin.
- `scripts/kvips_txview.py`: decodes APB, AHB and AXI4 transactions from a VCD
  (text, CSV, JSON or an HTML page with a timeline). Tested on synthetic dumps
  and on real Verilator dumps whose counts match the UVM scoreboard. Runs in the
  `Script Checks` CI job.
- AXI4 system scoreboard (`axi4_sys_scoreboard`) for an interconnect with N
  managers and M subordinates: checks routing against an address map, payload
  and response integrity, ID extension, lost or invented transactions, and
  exclusive access across managers. Example bench
  `axi4/examples/uvm_interconnect/` with an RTL 2x2 crossbar, four positive
  tests, and eight negative tests (six crossbar faults and two checker-level
  tests: the exclusive model, and burst decoding at the edge of a region). Runs in the AXI4 DUT CI job.

### Changed
- Version references that had fallen behind now say Verilator 5.054, the CI
  pin: devcontainer image, pre-commit hook, README example, AXI4-Lite README,
  getting-started. The cocotb run scripts no longer hard-code
  `/opt/verilator-5.048`; they use `KVIPS_VERILATOR_BIN` or the newest
  `/opt/verilator-*`.
- Known issue fixed by upgrading: with Verilator 5.048 on macOS arm64, some
  AHB negative tests (`ahb_neg_h3_err_first_extend_test`,
  `ahb_neg_h4_err_single_cycle_test`) crash at startup in 20 to 30% of runs, on
  `main` too. Built from source, Verilator 5.054 did not crash in 30 runs of each
  and the AHB and AXI4 back-to-back benches passed in full (41 and 67 tests).
  The CI pin is 5.054; a Mac with an older Homebrew Verilator should upgrade.
- The per-bench `run_verilator.sh` scripts launch the simulator through one
  shared function (`scripts/kvips-run.sh`); the simulator, its arguments and
  its exit status are unchanged. Its stderr is now captured in `run.log` too
  (it used to reach only the terminal), so a crash message or a runtime
  `%Error` is part of the record.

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
