## KVIPS AXI4-Lite VIP

A UVM VIP for AMBA AXI4-Lite: master agent, slave agent with a memory model,
monitor with coverage, scoreboard, register adapter, and interface assertions
that also run under Verilator.

### What's included

- Master agent. AW/W ordering (simultaneous, AW first, W first, random),
  random VALID delays, random BREADY/RREADY, blocking or pipelined
  (configurable outstanding depth), handshake timeouts, reset abort.
- Slave agent. Memory model, READY and response delays, SLVERR and DECERR
  address windows, random SLVERR rate, backdoor `peek`/`poke`.
- Monitor. Rebuilds transactions from the five channels and collects coverage
  on every simulator (see Coverage below).
- Scoreboard. Byte-accurate memory model, strobe aware; error writes leave
  memory alone.
- `axi4_lite_reg_adapter` and `axi4_lite_reg_predictor` for `uvm_reg`.
- Callback hooks in the master driver, slave driver and monitor
  (`axi4_lite_master_cb`, `axi4_lite_slave_cb`, `axi4_lite_monitor_cb`). They
  do nothing by default.
- Interface SVA (`sv/assertions/axi4_lite_if_sva.svh`), rules L1 to L12.
- Fault injection for negative testing: one deliberate violation per rule.

### Directory structure

- `sv/if/axi4_lite_if.sv`: interface (includes the SVA unless
  `KVIPS_AXI4_LITE_NO_ASSERTIONS` is defined)
- `sv/assertions/axi4_lite_if_sva.svh`: protocol checks
- `sv/pkg/`: `axi4_lite_types_pkg.sv`, `axi4_lite_uvm_pkg.sv`
- `sv/uvm/`: cfg, item, callbacks, drivers, monitor, scoreboard, agent/env,
  sequences, register adapter
- `examples/uvm_tb/`: the UVM tests and two tops
- `examples/uvm_back2back/`: KVIPS master against the KVIPS slave
- `examples/uvm_dut/`: KVIPS master against the `axi4_lite_loopback` RTL
- `examples/loopback/`: the original standalone (non-UVM) loopback test
- `docs/vplan.yaml`: rules, assertions, coverage and tests, checked by
  `scripts/check_vplan.py`

### Running

Verilator (5.048, as in CI):

```bash
axi4_lite/examples/uvm_back2back/sim/regress_verilator.sh
axi4_lite/examples/uvm_dut/sim/regress_verilator.sh
axi4_lite/examples/uvm_back2back/sim/run_verilator.sh +UVM_TESTNAME=axi4l_random_test
```

Questa, VCS and Xcelium scripts sit next to the Verilator ones
(`run_questa.sh`, `run_vcs.sh`, `run_xcelium.sh`). CI does not run them.

### Tests

The back-to-back list has 35 tests and the DUT list has 21. CI runs both.

- Traffic: smoke, write_read, strobe, random, aw_first, w_first,
  order_random, backpressure, pipelined, max_outstanding, slverr, decerr,
  reset (reset in the middle of pipelined traffic), callback.
- Coverage closure: `axi4l_coverage_test` must reach 100% on the
  back-to-back bench (75% on the DUT bench, where the loopback RTL never
  answers SLVERR and accepts one request at a time).
- RAL: hw_reset, bit_bash, mem_walk, mirror, field, auto_predict,
  pipelined, and error_status (back-to-back only).
- Negative: `axi4l_neg_l1_*` to `axi4l_neg_l12_*`. Each injects one fault and
  passes only if its own assertion fires and no other does. L7 and L8 check
  X/Z values, which a 2-state simulator cannot represent, so under
  Verilator those two tests log that they do not apply.

### Configuration (`axi4_lite_cfg`)

| Knob | Default | Meaning |
|------|---------|---------|
| `aw_w_order` | `AXI4L_AW_W_SIMULTANEOUS` | AW/W presentation order |
| `min_valid_delay`, `max_valid_delay` | 0, 0 | idle cycles before each VALID |
| `resp_ready_pct` | 100 | % of cycles BREADY/RREADY are high |
| `pipelined`, `max_outstanding`, `put_responses` | 0, 4, 0 | pipelined master |
| `handshake_timeout` | 10000 | cycles before UVM_ERROR (0 = never) |
| `min_ready_delay`, `max_ready_delay` | 0, 0 | slave READY delay (0 = always ready) |
| `min_resp_delay`, `max_resp_delay` | 0, 0 | slave response delay |
| `slverr_*`, `decerr_*`, `slverr_pct` | off | slave error windows and rate |
| `fault` | `AXI4L_FAULT_NONE` | deliberate violation for negative tests |
| `coverage_enable` | 0 | portable coverage model (`+KVIPS_COV=1`) |

### Assertion switches (plusargs)

- `+KVIPS_AXI4L_ASSERT_OFF`: disable all
- `+KVIPS_AXI4L_ASSERT_KNOWN_OFF`: disable the X/Z checks (L7, L8)
- `+KVIPS_AXI4L_MAX_OUTS=<n>`: arm the outstanding limit (L12)
- `+KVIPS_AXI4L_EXPECT_RULE=<n>`: count rule Ln as expected (negative tests)

### Coverage

The monitor declares its bins in a `kvips_cov_model`
(`common/sv/cov/kvips_cov_pkg.sv`), a plain bin counter that works on every
simulator, including Verilator, which does not collect covergroups. The run
log prints per-coverpoint percentages and the holes. `+KVIPS_COV_GOAL=<pct>`
turns a shortfall into a UVM_ERROR, and `+KVIPS_COV_DIR=<dir>` writes the bin
counts to a file. On commercial simulators the monitor also samples a native
covergroup.
