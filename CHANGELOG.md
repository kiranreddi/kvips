# Changelog

All notable changes to KVIPS. Dates are release dates; the format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased] (v0.2.0)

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
