# Assertions (AHB VIP)

Assertions are bound into `ahb_if` through
`kvips/ahb/sv/assertions/ahb_if_sva.svh`. They run on every simulator,
Verilator included: the example run scripts compile with `--assert`. Define
`KVIPS_AHB_NO_ASSERTIONS` to leave them out.

Each rule has a number (Hn). [`vplan.yaml`](vplan.yaml) maps every rule to its
assertion, coverage bins, tests and a negative test that injects the fault and
checks that this rule, and no other, fires. `scripts/check_vplan.py` keeps the
plan and the sources in step.

## Rules

| Rule | Assertion | Checks | Default |
|---|---|---|---|
| H1 | `a_addr_hold_in_wait` | address/control held during a wait state (may change in the first error cycle) | on |
| H2 | `a_wdata_hold_in_wait` | `HWDATA` held during a write wait state | on |
| H3 | `a_error_two_cycle_first` | an error response's first cycle (HREADY low) is followed by its second (HREADY high, same HRESP) | on |
| H4 | `a_error_two_cycle_second` | HREADY high with an error only in the second cycle | on |
| H5 | `a_idle_okay_response` | the data phase of IDLE/BUSY gets a zero-wait OKAY | on |
| H6 | `a_seq_continues_burst` | SEQ never follows IDLE | on |
| H7 | `a_seq_ctrl_matches` | SEQ keeps HWRITE/HSIZE/HBURST/HPROT | on |
| H8 | `a_seq_addr_next` | SEQ address is the next increment or wrap address | on |
| H9 | `a_incr_no_1kb_cross` | incrementing bursts do not cross 1KB | on |
| H10 | `a_transfer_alignment_width` | aligned to HSIZE, HSIZE fits the bus | on |
| H11 | `a_lite_hresp_legal` | no RETRY/SPLIT in AHB-Lite mode (2-bit HRESP) | on |
| H12 | `a_known_controls` | no X/Z on address/control during a transfer | on (4-state simulators) |
| H13 | `a_no_busy_by_default` | no BUSY (integration profile, not a spec rule) | off |
| H14 | `a_fixed_burst_length` | fixed-length bursts have exactly their beats unless an error ends them | on |

## Runtime switches

Plusargs, or the matching interface variable set through the virtual
interface in a test's build phase:

- `+KVIPS_AHB_ASSERT_OFF` (`kvips_ahb_assert_en = 0`): disable all
- `+KVIPS_AHB_ASSERT_KNOWN_OFF` (`kvips_ahb_known_en = 0`): disable H12
- `+KVIPS_AHB_ASSERT_STRICT_ON` (`kvips_ahb_strict_en = 1`): enable H13
- `+KVIPS_AHB_BUSY_ON` (`kvips_ahb_busy_en = 1`): BUSY allowed even with H13 on
- `+AHB_MODE=AHB_FULL` (`kvips_ahb_full_en = 1`): RETRY/SPLIT are legal (H11 off)
- `+KVIPS_AHB_EXPECT_RULE=<n>` (`kvips_ahb_expect_rule`): negative tests; rule
  Hn prints `KVIPS_EXPECTED_FAIL` instead of an error. Hits per rule are
  counted in `kvips_ahb_hits[]`.

## Timing reference

The rules sample at the rising edge of HCLK. An address phase is accepted at
an edge with HREADY high; its data phase is the next cycle and completes at the
next edge with HREADY high. Before v0.2.0 the Verilator code paths of the
master, slave, monitor and the example RTL slave put the data phase one cycle
later than this; they agreed with each other, so the benches passed, but they
would not have worked with a compliant AHB component. H2 and H5 caught it.

## Negative tests

`ahb_neg_h*_test` in the back-to-back bench, one per rule. The fault comes
from `ahb_cfg.fault` (`ahb_fault_e`, master or slave) and fires once; H9 and
H10 send an illegal item with the master's legality check off; H13 turns on
the profile and BUSY insertion. H12 needs a 4-state simulator and reports
"not applicable" on Verilator.
