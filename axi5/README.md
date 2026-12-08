# KVIPS AXI5 VIP (UVM + SVA)

A UVM verification IP for the AXI5 interface class of the AMBA AXI Protocol
Specification, Issue L (ARM IHI 0022). It is a separate VIP from
[`axi4/`](../axi4/README.md), with its own interface (`axi5_if`), packages
(`axi5_types_pkg`, `axi5_uvm_pkg`) and FuseSoC core (`kvips:vip:axi5`). It
started as a copy of the AXI4 VIP, so everything the AXI4 VIP does carries
over: master and slave agents, pipelined master, memory-model slave, monitor,
scoreboard, channel checker, assertions A1 to A22, coverage, register
adapter, and reset and timeout recovery. AXI5 support is added on top.

Section numbers below (A6.4 and so on) refer to Issue L.

## AXI5 features

| Feature (spec property) | Signals | What the VIP does |
|---|---|---|
| Atomic transactions (`Atomic_Transactions`, A6.4) | `AWATOP` | The master issues AtomicStore, AtomicLoad, AtomicSwap and AtomicCompare, with all eight operations, both byte orders and every size, and collects the read data on R under the AWID. The slave carries them out on its memory and returns the original value. The scoreboard checks each one against its own model. |
| Unique ID indicator (`Unique_ID_Support`, A5.2) | `AWIDUNQ` `BIDUNQ` `ARIDUNQ` `RIDUNQ` | The master holds a request back until its ID rules allow it. The slave echoes the flag. |
| Poison (`Poison`, A16.1) | `WPOISON` `RPOISON` | The master drives a poison bit per 64 data bits. The slave stores poison per 64-bit granule and returns it on reads. The scoreboard checks it. |
| Data check (`Check_Type = Odd_Parity_Byte_Data`, A16.2) | `WDATACHK` `RDATACHK` | Odd parity per data byte, driven by both ends and checked on every beat. |
| Wake-up (`Wakeup_Signals`, A14.1) | `AWAKEUP` | The master raises AWAKEUP before its first VALID and drops it when idle. The slave can hold READY low until AWAKEUP is high. |
| Trace (`Trace_Signals`, A12.3) | `AWTRACE` `WTRACE` `BTRACE` `ARTRACE` `RTRACE` | Driven per request and echoed by the slave. |
| Loopback (`Loopback_Signals`, A12.4) | `AWLOOP` `BLOOP` `ARLOOP` `RLOOP` | 8-bit signals. `LOOP_W_WIDTH` and `LOOP_R_WIDTH` (0 to 8) set how many low bits are used. The slave echoes the value. |

Not supported yet: memory tagging (MTE), untranslated transactions, read
data chunking, cache maintenance and stash opcodes (`AxSNOOP`), `AxDOMAIN`,
prefetch, WriteZero, WriteDeferrable, MPAM, MEC, NSAID, PBHA, subsystem ID,
QoS accept signals, the 3-bit `BRESP`/`RRESP` encodings, the busy indicator,
`Check_Type = Odd_Parity_Byte_All` (parity on every signal), and credited
transport. The interface leaves these signals out.

## Configuration

The AXI5 features are properties of the link, so both agents on a link
should agree. Set them on `axi5_agent_cfg`:

```systemverilog
cfg.atomic_transactions = 1;   // or cfg.enable_all_axi5(8) for every feature, 8-bit loopback
cfg.unique_id_support   = 1;
cfg.poison              = 1;
cfg.data_check          = 1;
cfg.wakeup_signals      = 1;
cfg.trace_signals       = 1;
cfg.loop_w_width        = 5;   // 0..8
cfg.loop_r_width        = 3;   // 0..8
```

Every property is off by default, matching the spec defaults. With nothing
turned on, the VIP behaves like the AXI4 VIP and drives the AXI5 signals to
zero.

In its connect phase the agent copies the properties into the interface
(`kvips_axi5_atomic_en`, `kvips_axi5_unq_en`, `kvips_axi5_datachk_en`,
`kvips_axi5_wakeup_en`, `kvips_axi5_loop_w_width`, `kvips_axi5_loop_r_width`)
so the assertions know which rules apply. If several agents with different
views share one interface, set `cfg.push_props_to_vif = 0` on all but one.

Other knobs:

| Knob | Default | Meaning |
|---|---|---|
| `wakeup_lead_cycles` | 1 | Cycles AWAKEUP is raised before the first VALID (A14.1.1 recommends at least one) |
| `wakeup_idle_cycles` | 4 | Idle cycles before the master drops AWAKEUP |
| `slave_wait_wakeup` | 0 | The slave keeps AWREADY, WREADY and ARREADY low until AWAKEUP is high |
| `trace_echo_strict` | 0 | The trace echo is a recommendation (A12.3); the checker warns unless this is set |
| `slave_axi5_fault` | 0 | Negative testing: each bit makes the slave break one AXI5 rule (see `axi5_cfg.svh`) |

A slave whose `atomic_transactions` is 0 answers an atomic with SLVERR on B
and on every R beat. A6.4.8 permits this for a component that does not
support atomics.

## Issuing atomics

```systemverilog
axi5_item#(32, 64, 4, 1) it = new("atomic");
it.id = 2;
it.set_atomic(axi5_atop_load(AXI5_AOP_SMAX, /*big_endian*/ 1), 32'h1000, /*out_bytes*/ 4);
it.set_atomic_operands(32'h8000_0001);          // the operand
// AtomicCompare: set_atomic(AXI5_ATOP_COMPARE, addr, 16); set_atomic_operands(swap, compare);
```

`set_atomic` sets AWSIZE, AWLEN, AWBURST and the strobes from the outbound
size and the address. For AtomicCompare, an address in the upper half of the
container makes the burst WRAP. `set_atomic_operands` places the operand
bytes, honoring AWATOP[3] for the arithmetic operations. After completion,
`atomic_rdata[]`, `atomic_rresp[]` and `atomic_rpoison[]` hold the R beats,
and `atomic_original()` returns the original value in the request's byte
order.

`axi5_atomic_seq` sends one atomic. `axi5_atomic_random_seq` mixes atomics
with plain reads and writes, setting the AXI5 attributes at random.
`axi5_atomic_sweep_seq` walks every kind, operation, byte order and size.
All three work with the pipelined master.

Two layout choices follow Figure A6.2 and A6.4.1:

- Outbound data goes out lowest address first over the out_bytes
  container that holds AWADDR. For an AtomicCompare WRAP, the swap value
  therefore comes first.
- The original value returns on the lanes a read of the inbound size at
  AWADDR would use.

## Checks

The assertions are in `sv/assertions/axi5_if_sva.svh`. A1 to A22 are the
AXI4 rules. AtomicCompare is exempt from A10 and A11, as A6.4.3 allows. The
AXI5 rules:

| Rule | Checks | Spec |
|---|---|---|
| A23 | AWATOP is a defined encoding, and zero without `Atomic_Transactions` | A6.4.6, A6.4.10 |
| A24 | Atomic size, length, burst, alignment, and AWLOCK low | A6.4.3, A6.4.5 |
| A25 | Atomic strobes cover exactly the data window | A6.4.3 |
| A26 | An atomic's ID is unique in flight | A6.4.4 |
| A27 | An atomic's R beat count and RLAST (through A19/A20) | A6.4.7 |
| A28 | AxIDUNQ only with support, and only when the ID is free | A5.2 |
| A29 | BIDUNQ and RIDUNQ echo the request | A5.2 |
| A30 | BLOOP and RLOOP echo the request, in the configured widths | A12.4 |
| A31 | WDATACHK and RDATACHK are odd parity per byte | A16.2.3 |
| A32 | AWAKEUP stays high from a waiting request until its READY | A14.1.1 |
| A33 | BTRACE and RTRACE echo the request (opt-in: a recommendation) | A12.3 |

`docs/vplan.yaml` maps each rule to its assertion, coverage bins, tests and
negative test. `scripts/check_vplan.py` checks that every name in it exists.

The UVM channel checker (`axi5_protocol_checker`) checks the same AXI5 rules
on the UVM side, using separate code. It also pairs each atomic's read data
with its AW. In every fault test, both the assertion and the checker report
the fault.

The scoreboard's atomic model is also written separately from the slave's:
byte-wise arithmetic in one, word arithmetic in the other. A mistake in
either one shows up as a mismatch.

Where the spec leaves memory behavior open (A16.1), the slave and the
scoreboard use the same poison rule:

- A granule a write fully covers takes that write's poison.
- A partly written granule keeps any poison it had.
- An atomic with a poisoned write beat poisons its target.

A transaction counts as outstanding from its address handshake until its
last response. A response in the same cycle as a new request retires first.

## Running

```bash
axi5/examples/uvm_back2back/sim/run_verilator.sh +UVM_TESTNAME=axi5_atomic_sweep_test
axi5/examples/uvm_back2back/sim/regress_verilator.sh      # all 104 tests
```

The regression has the 67 tests carried over from the AXI4 bench and 37 AXI5
tests:

- Atomics: sweep with hand-worked values, random, pipelined with reordering,
  and an unsupporting subordinate.
- Unique ID, poison, data check, wake-up, and trace with loopback.
- An all-features coverage test that closes every AXI5 coverpoint.
- Seven fault tests, where the slave breaks a rule.
- 20 negative assertion tests on a scripted bus.

`examples/uvm_pulp_atomics` runs the VIP against third-party atomics RTL
(pulp-platform `axi_riscv_atomics`), so the VIP's checks are not only tested
against its own slave. See [its README](examples/uvm_pulp_atomics/README.md)
for what it found.

`run_questa.sh`, `run_vcs.sh` and `run_xcelium.sh` were carried over from the
AXI4 bench but have not been run on those simulators for AXI5. The AXI5
results so far come from Verilator 5.054.
