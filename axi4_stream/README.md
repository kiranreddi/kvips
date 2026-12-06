## KVIPS AXI4-Stream VIP

A UVM VIP for AMBA AXI4-Stream: master (transmitter) agent, slave (receiver)
agent, a monitor that rebuilds packets per stream, a scoreboard, and
interface assertions that also run under Verilator.

### What's included

- Master agent. Packs each packet's bytes into transfers, with optional null
  bytes (TKEEP low) and position bytes (TSTRB low), per-transfer TUSER, idle
  gaps from the cfg and from the item, and up to `interleave_depth` packets
  on different TID/TDEST sharing the wire. Handshake timeout, reset abort.
- Slave agent. TREADY either high on `ready_pct`% of cycles, or raised
  `min_ready_delay` to `max_ready_delay` cycles after TVALID for one
  transfer at a time.
- Monitor. Collects transfers into packets per TID/TDEST, drops null bytes,
  flags position bytes, notes interleaving, stalls and gaps, and collects
  coverage on every simulator.
- Scoreboard. Matches packets in order per stream. With `compare_beats` (on
  by default) it also checks the transfer layout: TKEEP, TSTRB and TUSER per
  transfer, for paths that do not repack.
- Callback hooks: `axi4_stream_master_cb` (`pre_send`, `post_send`),
  `axi4_stream_slave_cb` (`hold_ready`), `axi4_stream_monitor_cb`
  (`observed`). They do nothing by default.
- Interface SVA (`sv/assertions/axi4_stream_if_sva.svh`): protocol rules S1
  to S5, and two optional profiles, S6 (packet length limit) and S7
  (continuous aligned stream), that stay off until armed.
- Fault injection for negative testing: one deliberate violation per rule.

### Directory structure

- `sv/if/axi4_stream_if.sv`: interface (includes the SVA unless
  `KVIPS_AXI4_STREAM_NO_ASSERTIONS` is defined)
- `sv/assertions/axi4_stream_if_sva.svh`: protocol checks
- `sv/pkg/`: `axi4_stream_types_pkg.sv`, `axi4_stream_uvm_pkg.sv`
- `sv/uvm/`: cfg, item and callbacks, drivers, monitor, scoreboard,
  agent/env, sequences
- `examples/rtl/axi4_stream_fifo.sv`: an 8-entry FIFO used as the example DUT
- `examples/uvm_tb/`: the UVM tests and two tops
- `examples/uvm_back2back/`: KVIPS master against the KVIPS slave
- `examples/uvm_dut/`: KVIPS master into the FIFO, KVIPS slave on its output
- `docs/vplan.yaml`: rules, assertions, coverage and tests, checked by
  `scripts/check_vplan.py`

### Running

Verilator (5.048, as in CI):

```bash
axi4_stream/examples/uvm_back2back/sim/regress_verilator.sh
axi4_stream/examples/uvm_dut/sim/regress_verilator.sh
axi4_stream/examples/uvm_back2back/sim/run_verilator.sh +UVM_TESTNAME=axis_interleave_test
```

Questa, VCS and Xcelium scripts sit next to the Verilator ones. CI does not
run them, and they have not been tried on those simulators yet.

### Tests

The back-to-back list has 23 tests and the DUT list has 15. CI runs both.

- Traffic: smoke, random, backpressure, ready_delay, gap, interleave,
  null_bytes, pos_bytes, tuser, long_pkt (65+ transfers), throughput (one
  transfer per cycle), reset (reset in the middle of packets), callback,
  profile_pass (S6 and S7 armed on traffic that meets them).
- Coverage closure: `axis_coverage_test` must reach 100% on the slave-side
  monitor; on the DUT bench the input-side monitor must reach 100% too.
- Negative: `axis_neg_s1_*` to `axis_neg_s7_*` (back-to-back only). Each
  injects one fault, or arms a profile and breaks it, and passes only if its
  own assertion fires and no other does. S3 and S4 check X/Z values, which
  a 2-state simulator cannot represent, so under Verilator those two tests
  log that they do not apply.

### Configuration (`axi4_stream_cfg`)

| Knob | Default | Meaning |
|------|---------|---------|
| `min_gap`, `max_gap` | 0, 0 | idle cycles before each transfer |
| `interleave_depth` | 1 | packets that may share the wire (distinct TID/TDEST) |
| `null_pct` | 0 | % chance a byte lane is left null while packing |
| `handshake_timeout` | 10000 | cycles before UVM_ERROR (0 = never) |
| `ready_pct` | 100 | % of cycles TREADY is high |
| `min_ready_delay`, `max_ready_delay` | 0, 0 | delayed TREADY mode when max > 0 |
| `fault` | `AXIS_FAULT_NONE` | deliberate violation for negative tests |
| `has_tlast` | 1 | without TLAST every transfer is a packet |
| `coverage_enable` | 0 | portable coverage model (`+KVIPS_COV=1`) |

### Assertion switches (plusargs)

- `+KVIPS_AXIS_ASSERT_OFF`: disable all
- `+KVIPS_AXIS_ASSERT_KNOWN_OFF`: disable the X/Z checks (S3, S4)
- `+KVIPS_AXIS_MAX_PKT=<n>`: arm the packet length limit (S6)
- `+KVIPS_AXIS_CONTIG_KEEP`: arm the continuous aligned profile (S7)
- `+KVIPS_AXIS_EXPECT_RULE=<n>`: count rule Sn as expected (negative tests)

The same settings are variables on the interface (`kvips_axis_max_pkt`,
`kvips_axis_contig_keep`, ...), so a test can set them through the virtual
interface in its build phase.

### Coverage

Bins: packet length in transfers, bytes in the last transfer, null bytes,
position bytes, TID, TDEST, TUSER, the longest TREADY stall and TVALID gap
in a packet, back-to-back transfers, and interleaving. They live in a
`kvips_cov_model` (`common/sv/cov/kvips_cov_pkg.sv`), which works on every
simulator, Verilator included. `+KVIPS_COV_GOAL=<pct>` turns a shortfall
into a UVM_ERROR.
