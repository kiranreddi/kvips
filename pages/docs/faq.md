---
layout: docs
title: Frequently asked questions
nav_title: FAQ
description: Short answers about licensing, simulator support, integration, debugging and the AXI4 options people ask about most.
permalink: /docs/faq/
---

## General

<details markdown="1">
<summary>What is KVIPS?</summary>

KVIPS (K's Verification IP Suite) is an open-source library of SystemVerilog UVM verification components for AMBA AXI4, APB and AHB. Each VIP has back-to-back and RTL-DUT example flows that run in CI. It is at v0.1, so read each protocol's known limitations before relying on it in production.
</details>

<details markdown="1">
<summary>Is it free to use, including commercially?</summary>

Yes. KVIPS is under the [MIT License](https://github.com/kiranreddi/kvips/blob/main/LICENSE). You can use it in commercial projects, modify it, and keep or share your changes. The only requirement is to keep the license notice.
</details>

<details markdown="1">
<summary>Which simulators does it support?</summary>

Verilator 5 runs in CI on every change. The maintainer last ran the commercial simulators at these versions:

- Siemens Questa 2025.3_2
- Synopsys VCS 2025.06_1
- Cadence Xcelium 25.03.007

Older versions may work if they handle IEEE 1800-2012 or later, UVM 1.1d or 1.2, parameterized classes and SVA, but nobody has checked them.
</details>

<details markdown="1">
<summary>Can I contribute?</summary>

Yes. Open an [issue](https://github.com/kiranreddi/kvips/issues) for bugs or proposals, and send [pull requests](https://github.com/kiranreddi/kvips/pulls) against `main`. For a new protocol, open an issue first so the agent structure can be agreed before you write code.
</details>

## Using the VIPs

<details markdown="1">
<summary>Do I need to know UVM?</summary>

Yes. KVIPS assumes you can build a UVM environment and write sequences. If UVM is new to you, start with the [Accellera UVM user guide](https://www.accellera.org/downloads/standards/uvm), then come back to the [getting started guide]({{ '/docs/getting-started/' | relative_url }}).
</details>

<details markdown="1">
<summary>How do I add a VIP to an existing testbench?</summary>

Four steps: add the VIP to your compile, instantiate the interface in your top module, configure and create the agents in your environment, and start sequences on the sequencers. The [getting started guide]({{ '/docs/getting-started/' | relative_url }}#add-a-vip-to-your-testbench) has code for each, and the [AXI4 integration guide](https://github.com/kiranreddi/kvips/blob/main/axi4/docs/integration_guide.md) goes deeper.
</details>

<details markdown="1">
<summary>Can I use several VIPs in one environment?</summary>

Yes. You can create several agents of the same protocol, or mix protocols. Each agent needs its own interface instance and config object. The AXI4 guide has a [multiple agents example]({{ '/vips/axi4/' | relative_url }}#multiple-agents).
</details>

<details markdown="1">
<summary>Does it support constrained-random stimulus?</summary>

Yes. Every transaction class carries SystemVerilog constraints. You can add constraints inline with `uvm_do_with`, extend the item class with your own constraints, or write sequences that apply a particular randomization profile.
</details>

<details markdown="1">
<summary>Can I use KVIPS from cocotb?</summary>

Yes, under Verilator. A cocotb bridge lets Python tests drive the existing APB, AXI4 and AHB agents and sequences, with DPI calls for monitor events and command completion. See `common/cocotb/README.md` and the `*/examples/cocotb_dut` directories. The `*-cocotb-verilator.yml` workflows run these suites in CI.
</details>

<details markdown="1">
<summary>Does it support formal verification?</summary>

The SVA checkers can be loaded into a formal tool as properties. There are no formal testbenches yet.
</details>

## AXI4

<details markdown="1">
<summary>Which AXI4 features are covered?</summary>

INCR, FIXED and WRAP bursts (up to 256 beats for INCR, 16 for FIXED and WRAP), exclusive access, multiple outstanding transactions, SLVERR and DECERR responses, SVA protocol checks and a built-in scoreboard. Data width is a parameter; the examples use 64 bits. The [AXI4 guide]({{ '/vips/axi4/' | relative_url }}#known-limitations) lists what is not covered.
</details>

<details markdown="1">
<summary>How do I enable outstanding transactions?</summary>

Set it on the master agent config:

```systemverilog
cfg.master_pipelined = 1;
cfg.max_outstanding_writes = 16;
cfg.max_outstanding_reads = 16;
```

The example testbenches also accept `+VIP_PIPE +VIP_MAX_OUTS=16`.
</details>

<details markdown="1">
<summary>How do I inject error responses?</summary>

Give the slave an error window:

```systemverilog
cfg.slave_err_enable = 1;
cfg.slave_err_start = 32'hF000;
cfg.slave_err_end = 32'hFFFF;
cfg.slave_err_resp = AXI4_RESP_SLVERR;
cfg.slave_err_on_write = 1;
cfg.slave_err_on_read = 1;
```

Accesses that overlap 0xF000 to 0xFFFF now get SLVERR, and writes in that range do not update the memory model.
</details>

<details markdown="1">
<summary>Can I turn assertions off at runtime?</summary>

Yes:

- `+KVIPS_AXI4_ASSERT_OFF` turns off every AXI4 assertion
- `+KVIPS_AXI4_ASSERT_BURST_OFF` turns off burst legality checks
- `+KVIPS_AXI4_ASSERT_EXCL_OFF` turns off exclusive access checks
- `+KVIPS_AXI4_ASSERT_KNOWN` adds X/Z checks, which are off by default
</details>

## Debugging

<details markdown="1">
<summary>How do I see what the VIP is doing?</summary>

Turn on transaction tracing with `+KVIPS_AXI4_TRACE` or `cfg.trace_enable = 1`. The example benches also accept `+VIP_TRACE`. For more UVM detail, use `+UVM_VERBOSITY=UVM_HIGH`, or raise one component only with `+uvm_set_verbosity=*driver*,UVM_DEBUG`.
</details>

<details markdown="1">
<summary>How do I dump waveforms?</summary>

Add `+KVIPS_WAVES`. The example tops write a VCD, for example `kvips_axi4_b2b.vcd`. For FSDB, compile with `FSDB` defined and the Verdi/Novas PLI available; `axi4/examples/uvm_back2back/sim/run_questa_fsdb.sh` shows the setup.
</details>

<details markdown="1">
<summary>My simulation hangs. What should I check?</summary>

In rough order of likelihood:

1. A VALID that never sees READY, because nothing drives READY or it is tied low.
2. A clock that never toggles, or a reset that never deasserts.
3. An agent left passive when you expected it to drive.
4. A sequence waiting on a response that never comes. Turn on tracing to see the last completed transaction.

A test-level timeout turns a hang into a clear failure, so add one.
</details>

<details markdown="1">
<summary>How should I debug a UVM_ERROR?</summary>

Read the message and its source location first; the VIP's messages name the channel and the address. Then turn on tracing and look at the transactions just before the error. If an assertion fired, the protocol rule it names is usually the answer. Open waves only once you know which interface and time to look at.
</details>

## Performance

<details markdown="1">
<summary>How can I make simulations faster?</summary>

- Lower verbosity with `+UVM_VERBOSITY=UVM_LOW`.
- Dump waves only when debugging.
- Use pipelined mode and short inter-transaction gaps for throughput tests.
- Turn off checks you do not need in that run, with `+KVIPS_AXI4_ASSERT_OFF` or `+KVIPS_AXI4_SB_OFF`. Do not do this in sign-off regressions.
</details>

<details markdown="1">
<summary>How much memory does it use?</summary>

That depends on the number of agents, how much of the slave memory model your traffic touches, outstanding transaction limits and scoreboard depth. The memory models are associative arrays, so a large address space only costs memory at the addresses you write.
</details>

## Getting help

<details markdown="1">
<summary>Where do I ask questions or report bugs?</summary>

Use the [issue tracker](https://github.com/kiranreddi/kvips/issues). Include the simulator and version, the test name and seed, and the log lines around the first error. Support is community-based through GitHub.
</details>
