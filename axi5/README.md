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
| Realm Management Extension (`RME_Support`, A4.5.4) | `AxNSE` | With `AxPROT[1]` it selects the Secure, Non-secure, Root or Realm address space. |
| Memory Encryption Contexts (`MEC_Support`, A4.6) | `AxMECID` (16 bits) | Non-zero only for the Realm address space. Needs RME. |
| Non-secure access IDs (`NSAccess_Identifiers`, A10.1) | `AxNSAID` | Non-zero only for the Non-secure address space. |
| Page-based hardware attributes (`PBHA_Support`, A10.2) | `AxPBHA` | Carried as is. |
| Subsystem ID (`SUBSYSID_WIDTH`, A10.3) | `AxSUBSYSID` (up to 8 bits) | Carried as is, inside the width. |
| MPAM (`MPAM_Support`, A12.1) | `AxMPAM` (11, 12, 14 or 15 bits) | `MPAM_9_1` or `MPAM_12_1`; the width follows RME. |
| Untranslated transactions (`Untranslated_Transactions` v1 to v4, A13) | `AxMMUVALID` `AxMMUSECSID` `AxMMUSID` `AxMMUSSIDV` `AxMMUSSID` `AxMMUATST` `AxMMUFLOW` | Stream IDs up to 32 bits, substream IDs up to 20. v1 has the ATST signal; v2 adds the four flows and 3-bit responses; v3 and v4 add `AxMMUVALID`, so translated and untranslated requests mix. The master keeps the two kinds on different IDs while in flight (A13.7). |
| 3-bit responses (`BRESP_WIDTH`, `RRESP_WIDTH`, A3.3) | `BRESP` `RRESP` | 3 bits from untranslated v2. The slave answers a share of PRI-flow requests with TRANSFAULT (on B, or on every R beat); the scoreboard treats it as an error. |
| Busy indicator (`Busy_Support`, A3.3.3) | `BBUSY` `RBUSY` | The slave reports how many responses it has queued, or random levels. |
| QoS accept (`QoS_Accept`, A4.8.2) | `VAWQOSACCEPT` `VARQOSACCEPT` | The slave moves its acceptance level; the master can hold a request below it for a set number of cycles. |
| Parity on every signal (`Check_Type = Odd_Parity_Byte_All`, A16.2) | Every `xxxCHK` signal of Table A16.4 that the link has | Both ends drive every check signal; the assertions and the checker check each one. Includes `WDATACHK` and `RDATACHK`. |

Not supported yet: memory tagging (MTE), read data chunking, cache
maintenance and stash opcodes (`AxSNOOP`), `AxDOMAIN`, prefetch, WriteZero,
WriteDeferrable, Granular Data Isolation (`AxPAS`, and with it `AxMMUPM` and
`AxMMUPASUNKNOWN`), ACT, and credited transport. The interface leaves these
signals out. The response codes only those features use (DEFER, UNSUPPORTED,
PREFETCHED, OKAYDIRTY) are rejected by A43.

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

cfg.enable_all_ext(4);         // or one at a time:
cfg.rme_support         = 1;
cfg.mec_support         = 1;   // needs RME
cfg.nsaid_support       = 1;
cfg.pbha_support        = 1;
cfg.subsysid_width      = 8;   // 0..8
cfg.mpam_support        = 12;  // 0, 9 (MPAM_9_1) or 12 (MPAM_12_1)
cfg.untranslated        = 4;   // 0 or v1..v4
cfg.sid_width           = 32;  // 0..32
cfg.ssid_width          = 20;  // 0..20
cfg.mmuflow_present     = 1;
cfg.busy_support        = 1;
cfg.qos_accept          = 1;
cfg.parity_all          = 1;   // Check_Type = Odd_Parity_Byte_All
```

Requests carry the extension attributes in `item.ext` (an
`axi5_req_ext_t`). `axi5_ext_gen` picks a legal set for the link: the
address space, a stream context that fits it, a flow, IDs inside their widths,
and MECID or NSAID only where the address space allows them.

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
| `master_qos_accept_wait` | 0 | With QoS accept, cycles the master holds a request whose AxQOS is below VAxQOSACCEPT (0: ignore) |
| `slave_qos_accept_period`, `slave_qos_accept_max` | 0, 0 | The slave's acceptance level: held at the maximum, or a new random value every period cycles |
| `slave_busy_random` | 0 | BBUSY/RBUSY random instead of the queue level |
| `slave_transfault_pct` | 0 | Per cent of PRI-flow requests the slave terminates with TRANSFAULT |
| `atomic_id_both_channels` | 0 | Keep every atomic's ID free on both channels (for a subordinate that needs it) |
| `slave_axi5_fault`, `master_parity_fault` | 0 | Negative testing: each bit makes the slave or master break one AXI5 rule (see `axi5_cfg.svh`) |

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
| A34 | AxNSE only with RME | A4.5.4 |
| A35 | AxMECID only with MEC, and only for the Realm address space | A4.6 |
| A36 | AxNSAID only with support, and only for the Non-secure address space | A10.1.1 |
| A37 | AxPBHA only with support; AxSUBSYSID inside its width | A10.2, A10.3 |
| A38 | AxMPAM inside MPAM_WIDTH | A12.1.2 |
| A39 | MMU signals the version leaves out stay at their defaults; SID and SSID inside their widths | A13.3, A13.4 |
| A40 | AxMMUSSID zero while AxMMUSSIDV is low | A13.4.3 |
| A41 | Stream context and address space form a legal pair; ATST constraints | A13.4.1, A13.6.2, Table A13.14 |
| A42 | Translated and untranslated requests on one channel do not share an ID in flight | A13.7 |
| A43 | BRESP/RRESP codes the link can use; TRANSFAULT only for PRI-flow requests | A3.3, A13.6.4 |
| A44 | TRANSFAULT on every R beat or none | A13.6.4 |
| A45 | BBUSY/RBUSY zero without Busy support | A3.3.3 |
| A46 | VAxQOSACCEPT zero without QoS accept | A4.8.2 |
| A47 to A52 | Parity on every signal: control signals, then the AW, W, B, AR and R payloads | A16.2.3, Table A16.4 |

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
axi5/examples/uvm_back2back/sim/regress_verilator.sh      # all 136 tests
```

The regression has the 67 tests carried over from the AXI4 bench and 69 AXI5
tests:

- Atomics: sweep with hand-worked values, random, pipelined with reordering,
  and an unsupporting subordinate.
- Unique ID, poison, data check, wake-up, and trace with loopback.
- The extensions: RME with MEC, NSAID, PBHA, SUBSYSID and MPAM; untranslated
  v1, v2 and v4 with TRANSFAULT; Busy with QoS accept; parity on every
  signal.
- Two coverage tests: every core AXI5 coverpoint, then every feature at once
  with every extension coverpoint.
- 17 fault tests, where the slave or the master breaks a rule and both the
  assertion and the UVM checker must report it.
- 35 negative assertion tests on a scripted bus.

`examples/uvm_pulp_atomics` runs the VIP against third-party atomics RTL
(pulp-platform `axi_riscv_atomics`), so the VIP's checks are not only tested
against its own slave. See [its README](examples/uvm_pulp_atomics/README.md)
for what it found.

`run_questa.sh`, `run_vcs.sh` and `run_xcelium.sh` were carried over from the
AXI4 bench but have not been run on those simulators for AXI5. The AXI5
results so far come from Verilator 5.054.
