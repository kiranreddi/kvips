# AXI5 VIP against third-party RTL: pulp-platform/axi_riscv_atomics

In the back-to-back bench, the KVIPS master and the KVIPS slave both come from
this repository. If the two shared a misreading of the spec, every test would
still pass. This bench checks the VIP against atomics RTL that someone else
wrote: [`axi_riscv_atomics`](https://github.com/pulp-platform/axi_riscv_atomics)
from the PULP platform, which carries out AXI atomics as plain reads and writes.

```
KVIPS master --up--> axi_riscv_atomics --dn--> KVIPS slave (memory, no atomics)
```

- `up`: the KVIPS master issues atomics, reads and writes. Its scoreboard
  computes every atomic result with its own model and compares it with what
  the adapter returned and stored.
- `dn`: the adapter's own reads and writes. A second scoreboard checks them, and
  the slave's `Atomic_Transactions` is 0, so assertion A23 fails if an atomic
  ever leaks through.
- Both links carry the KVIPS AXI5 assertions and the channel checker.
- `pulp_atomic_resp_checker` checks the adapter's answer to every atomic: OKAY
  for what it supports (AtomicSwap, and little-endian AtomicStore and
  AtomicLoad up to 8 bytes), SLVERR on B and on every R beat for the rest.

The RTL is not copied into this repository. `scripts/fetch-pulp-atomics.sh`
clones `axi_riscv_atomics` v0.8.3, `axi` v0.39.9 and `common_cells` v1.39.0 into
`.deps/pulp` and checks each against a fixed commit. They are licensed under
the Solderpad Hardware License 0.51.

```bash
axi5/examples/uvm_pulp_atomics/sim/run_verilator.sh +UVM_TESTNAME=axi5_pulp_atomics_sweep_test
axi5/examples/uvm_pulp_atomics/sim/regress_verilator.sh
```

`+PULP_BUSLOG` prints every handshake on both links.

## Tests

| Test | What it does |
|---|---|
| `axi5_pulp_atomics_sweep_test` | Every atomic kind, operation, byte order and size, each after a known value and followed by a read-back |
| `axi5_pulp_atomics_random_test` | 600 operations: supported atomics mixed with reads and writes on 256 bytes |
| `axi5_pulp_atomics_mixed_test` | The same, with refused atomics mixed in |
| `axi5_pulp_atomics_pipelined_test` | Pipelined master, 8 IDs, a slow downstream memory that reorders and interleaves |

Every result the adapter computed matched the KVIPS model.

## What the VIP found in the adapter

The KVIPS checks found four ways in which `axi_riscv_atomics` v0.8.3 departs
from the AXI specification (Issue L). Each one shows up as a failure the first
time the bench runs without its workaround.

| # | What the adapter does | Rule | KVIPS check that fires | Workaround in this bench |
|---|---|---|---|---|
| 1 | Returns EXOKAY on the R beats of AtomicLoad and AtomicSwap. It carries out an atomic as an exclusive read and an exclusive write, and passes the exclusive read's response on. | Table A3.31: EXOKAY only for an exclusive read | Assertion A18 | A18 is counted, not failed, on `up`; each hit must be one of these beats |
| 2 | When it refuses an atomic, it takes only the first W beat. A refused AtomicCompare of 16 or 32 bytes (2 or 4 beats on this bus) hangs the W channel. | A6.4.8 allows the error, A6.4.9 requires B after the last write beat | Master W handshake timeout | AtomicCompare kept to one beat |
| 3 | Its downstream read for an atomic reuses the atomic's ID. An AtomicStore issued while a read with the same ID is outstanding (allowed by A6.4.4) takes that read's data as its operand and ends the read early. | A6.4.4 | A20, the channel checker and the master all report the early RLAST | Master option `atomic_id_both_channels = 1` |
| 4 | For a refused atomic, sends SLVERR on R in the same cycle as the AW handshake and on B before the write data has arrived | A6.4.9 | A17 and the channel checker | Pipelined test sends only supported atomics |

The pinned version is the latest release. None of these four appeared in the
project's issue tracker when this bench was written.
