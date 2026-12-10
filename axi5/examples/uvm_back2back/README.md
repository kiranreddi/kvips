# AXI5 back-to-back bench

A KVIPS AXI5 master and a KVIPS AXI5 slave (memory model) on one `axi5_if`,
with the monitor, channel checker, scoreboard and interface assertions.

```bash
sim/run_verilator.sh +UVM_TESTNAME=axi5_all_features_test
sim/regress_verilator.sh                 # every test in sim/tests_questa.list
```

`tb/tb_pkg.sv` holds the tests carried over from the AXI4 bench (all AXI5
properties off) and the assertion tests on a scripted bus.
`tb/axi5_feature_tests.svh` holds the AXI5 tests:

| Test | What it shows |
|---|---|
| `axi5_atomic_sweep_test` | Every atomic kind, operation, byte order and size, then 17 results worked out by hand from A6.4.2 |
| `axi5_atomic_random_test` | 400 random atomics mixed with reads and writes |
| `axi5_atomic_pipelined_test` | Overlapping atomics on four IDs, reordered B, interleaved R; the master keeps the ID rules |
| `axi5_atomic_unsupported_test` | A slave without atomic support answers SLVERR on B and every R beat |
| `axi5_unique_id_test` | AxIDUNQ on half the requests over two IDs, pipelined |
| `axi5_poison_test` | Granule poison: full write sets or clears it, a partial clean write keeps it; then random poison |
| `axi5_datachk_test` | WDATACHK and RDATACHK on every beat |
| `axi5_wakeup_test` | AWAKEUP rises and falls across idle gaps; the slave waits for it |
| `axi5_trace_loop_test` | Trace echo (strict) and loopback with LOOP_W_WIDTH 5, LOOP_R_WIDTH 3 |
| `axi5_all_features_test` | The core AXI5 features at once, pipelined; their coverpoints must close |
| `axi5_ext_attrs_test` | RME with MEC, NSAID, PBHA, SUBSYSID_WIDTH 5 and MPAM_9_1, legal for each address space |
| `axi5_untranslated_v1_test` | Untranslated v1: stream contexts, substream IDs, the ATST signal |
| `axi5_untranslated_v2_test` | v2: all four flows, 3-bit responses, TRANSFAULT on a third of the PRI requests |
| `axi5_untranslated_v4_test` | v4: translated and untranslated requests mixed, kept on separate IDs in flight; with MEC and NSAID |
| `axi5_busy_qos_test` | Busy levels, and a QoS acceptance level that moves every 5 cycles with a master that waits for it |
| `axi5_parity_all_test` | Parity on every signal with every feature on |
| `axi5_all_ext_test` | Every feature and extension at once; every coverpoint must close |
| `axi5_fault_*_test` | The slave or the master breaks one AXI5 rule; the assertion and the checker must both report it |
| `axi5_neg_a19..a46_*_test` | One assertion broken at a time on a scripted bus |

The AXI5 results so far come from Verilator 5.054.
