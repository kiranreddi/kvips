## KVIPS APB (APB3/APB4/APB5) VIP

This directory provides an AMBA APB VIP supporting APB3, APB4 and the APB5 wake-up and user signals in a single compiled image, selectable at runtime.

### What’s included
- Master agent (driver + sequencer) and slave agent (responder + memory model)
- Passive monitor with functional coverage and optional transaction recording
- Interface-bound protocol assertions P1-P14 (SVA), run on Verilator too, each with a negative test; see [`docs/assertions.md`](docs/assertions.md) and [`docs/vplan.yaml`](docs/vplan.yaml)
- Portable functional coverage (`kvips_cov_model`), closed at 100% by `apb_b2b_coverage_test`
- Callback hooks: `apb_master_cb` (`pre_send`, `post_send`), `apb_slave_cb` (`setup_seen` to set wait states and PSLVERR, `pre_respond` to change PSLVERR or read data), `apb_monitor_cb` (`observed`); exercised by `apb_b2b_callback_test`
- Example UVM back-to-back testbench and simulator scripts for Questa/VCS/Xcelium

### Protocol mode switch (APB3, APB4, APB5)
The interface always includes the APB4 signals (`PPROT`, `PSTRB`) and the APB5
signals (`PWAKEUP`, `PAUSER`, `PWUSER`, `PRUSER`, `PBUSER`). Mode is selected at runtime:
- `+APB_PROTOCOL=APB3`
- `+APB_PROTOCOL=APB4` (default)
- `+APB_PROTOCOL=APB5` (or `cfg.protocol = APB_PROTOCOL_APB5`)

In APB3 mode, the master forces APB3 semantics (`PSTRB='1`, `PPROT=0`) and APB4-only assertions are disabled.
Outside APB5 mode the VIP holds the APB5 signals low, so existing benches are unchanged.

In APB5 mode:
- the master raises `PWAKEUP` `cfg.wakeup_lead_cycles` (default 1) before `PSEL`, holds it
  through the transfer and drops it when the bus goes idle;
- `PAUSER`/`PWUSER` come from the item's `auser`/`wuser`; `PRUSER`/`PBUSER` are returned
  in `ruser`/`buser`;
- the slave stores `PWUSER` with each word and returns it as `PRUSER` on reads, and drives
  `PBUSER` from `cfg.default_buser` (a `pre_respond` callback can change both);
- the user-signal width is `` `KVIPS_APB_USER_W `` (default 8); define it before compiling
  to change it for the interface and the VIP together.

APB5 is covered by `apb_b2b_apb5_test`, `apb_b2b_apb5_continuous_test` and the
negative tests for P13 and P14. Parity checking and the RME signals of APB5 are
not modelled.

### Directory structure
- `kvips/apb/sv/if/` – `apb_if.sv` (APB3/APB4 interface + clocking + assertions include)
- `kvips/apb/sv/assertions/` – `apb_if_sva.svh` (protocol checks, runtime switches)
- `kvips/apb/sv/pkg/` – `apb_types_pkg.sv`, `apb_uvm_pkg.sv`
- `kvips/apb/sv/uvm/` – UVM cfg/txn/sequencer/driver/monitor/scoreboard/sequences/env
- `kvips/apb/examples/uvm_back2back/` – self-contained demo env + tests
- `kvips/apb/examples/uvm_dut/` – APB4 master driving a signal-level RTL RAM
  DUT with commercial-simulator regression scripts

### Quick start (examples)
From `kvips/apb/examples/`:
- List tests: `make list-tests`
- Run Questa: `make questa TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'`
- Run VCS: `make vcs TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'`
- Run Xcelium: `make xcelium TEST=apb_b2b_smoke_test PLUSARGS='+APB_PROTOCOL=APB4'`

### APB4 RTL-DUT verification

The DUT flow is separate from the back-to-back demo and exercises a real
byte-addressed APB4 RAM responder, including `PSTRB`, `PPROT`, wait states,
boundary behavior, and unmapped `PSLVERR` responses.  The three commercial
regressions are evidence-gated on monitor handshakes, scoreboard mismatches,
and simulator/UVM errors:

```bash
make -C kvips/apb/examples regress-rtl-questa USE_LSF=1
make -C kvips/apb/examples regress-rtl-vcs USE_LSF=1
make -C kvips/apb/examples regress-rtl-xcelium USE_LSF=1
```

Use `RTL_TEST=apb_dut_smoke_test` with `rtl-questa`, `rtl-vcs`, or `rtl-xcelium`
for a single DUT test.  The **APB DUT CI** workflow runs the DUT Verilator
list (separate from **APB BK2BK CI**); Verilator remains CI-only on the
development workstation.

If you need LSF to access tools, use `USE_LSF=1` and set `LSF_BSUB` for your site. On this environment:
- `source /tools/lsf/conf/profile.lsf`
- `make questa USE_LSF=1 ...`

### Master-DUT mode (KVIPS slave against an RTL master)

`examples/uvm_master_dut/` turns the roles around: the DUT is an RTL APB4
requester (`tb/dut/apb_seq_master.sv`, synthesizable, lint-clean with
`verilator -Wall`) that writes a block of words and reads them back with its
own checker. The KVIPS slave agent answers it, and the KVIPS monitor,
scoreboard and assertions P1-P12 check the master's side of the protocol.

| Test | What it shows |
|---|---|
| `apb_mdut_smoke_test` | 16 writes and 16 reads, zero wait states |
| `apb_mdut_wait_state_test` | 0-6 random wait states on every transfer |
| `apb_mdut_back_to_back_test` | PSEL held between transfers, no IDLE cycles |
| `apb_mdut_slverr_test` | KVIPS slave errors 4 words; the master counts exactly 8 PSLVERR |
| `apb_mdut_corrupt_read_test` | a slave callback corrupts 3 reads; the master's checker counts exactly 3 mismatches |
| `apb_mdut_random_test` | 8 runs with random base, length, PSEL mode and wait states |

```bash
apb/examples/uvm_master_dut/sim/regress_verilator.sh
```

### Documentation
See `kvips/apb/docs/` for:
- Integration guide
- Supported features
- Assertions and runtime switches
- Testplan mapping (APB3/APB4)
- APB4 RTL-DUT verification milestone (`docs/dut_verification.md`)
