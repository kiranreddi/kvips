---
layout: docs
title: VIP catalog
description: Three AMBA protocol VIPs that share one UVM architecture. Each has back-to-back and RTL-DUT example flows running in Verilator CI.
permalink: /vips/
---

KVIPS has three protocol VIPs at v0.1. They share the same agent, monitor, scoreboard and assertion structure, so moving from one to another means learning the new protocol's knobs while the integration stays the same.

## Available VIPs

### AXI4 Full

Master and slave VIP for AMBA AXI4 (full), with SVA protocol checkers and a built-in scoreboard. [Read the AXI4 guide]({{ '/vips/axi4/' | relative_url }}).

- Master and slave agents, the slave backed by a configurable memory model
- INCR, FIXED and WRAP bursts
- Exclusive access with reservation tracking
- Pipelined outstanding transactions
- SLVERR and DECERR error injection
- Performance statistics
- An executable RTL-DUT integration flow, gated by 11 tests

### APB3 / APB4

Master and slave VIP for AMBA APB3 and APB4, for register and low-bandwidth peripheral interfaces. [Read the APB guide]({{ '/docs/apb-vip/' | relative_url }}).

- One compiled image covers APB3 and APB4, selected at runtime
- Configurable wait states and PSLVERR injection
- Protocol compliance assertions
- Monitor coverage and optional transaction recording
- An executable APB4 RTL-DUT integration flow, gated by 8 tests

### AHB-Lite / AHB Full

Master and slave VIP for AMBA AHB-Lite, with optional AHB Full signals. [Read the AHB guide]({{ '/docs/ahb-vip/' | relative_url }}).

- One compiled image covers AHB-Lite and AHB Full, selected at runtime
- INCR4/8/16 and WRAP4/8/16 bursts
- HSIZE from byte to double-word
- Configurable wait states and stall handling
- OKAY and ERROR response injection
- SVA protocol checks, plus a monitor-based scoreboard with coverage
- An executable AHB RTL-DUT integration flow, gated by 6 tests

AHB Full support is partial. The AHB-Lite subset is the one exercised most in regressions.

## Validation status

Verilator runs in GitHub Actions on every change. The commercial simulator versions below are the ones the maintainer last ran locally with the included scripts. They are not part of CI.

| | AXI4 | APB | AHB |
|---|---|---|---|
| Release | v0.1 | v0.1 | v0.1 |
| Verilator back-to-back (CI) | Yes | Yes | Yes |
| Verilator RTL-DUT (CI) | Yes, 11 tests | Yes, 8 tests | Yes, 6 tests |
| Questa, last local run | 2025.3_2 | 2025.3_2 | 2025.3_2 |
| VCS, last local run | 2025.06_1 | 2025.06_1 | 2025.06_1 |
| Xcelium, last local run | 25.03.007 | 25.03.007 | 25.03.007 |
| UVM version | 1.2 | 1.2 | 1.2 |

The DUT flows are described in each protocol's milestone notes: [AXI4](https://github.com/kiranreddi/kvips/blob/main/axi4/docs/dut_verification.md), [APB4](https://github.com/kiranreddi/kvips/blob/main/apb/docs/dut_verification.md) and [AHB](https://github.com/kiranreddi/kvips/blob/main/ahb/docs/dut_verification.md).

## Feature comparison

| Feature | AXI4 | APB | AHB |
|---|---|---|---|
| Master agent | Yes | Yes | Yes |
| Slave agent | Yes | Yes | Yes |
| Passive monitor | Yes | Yes | Yes |
| Protocol assertions | Yes | Yes | Yes |
| Scoreboard | Yes | Yes | Yes |
| Functional coverage | Yes | Yes | Yes |
| Error injection | Yes | Yes | Yes |
| Performance statistics | Yes | Yes | Yes |

## Which VIP to use

- **Memory-mapped data paths and DMA:** AXI4, with pipelining enabled.
- **Configuration registers and slow control:** APB. AHB also works here if your fabric already uses it.
- **Legacy or microcontroller-class buses:** AHB-Lite.

## Roadmap

These protocols are planned but not started. None has a committed date.

| Protocol | Group |
|---|---|
| AXI4-Lite | Bus |
| AXI4-Stream | Bus |
| PCIe | High-speed |
| USB 2.0 and 3.0 | High-speed |
| Ethernet MAC | High-speed |
| I2C, SPI, UART, GPIO | Peripheral |

If you need one of these, [open an issue](https://github.com/kiranreddi/kvips/issues/new) describing your use case. That is the main input for ordering the list.

## Contributing

Bug reports and pull requests are welcome on [GitHub](https://github.com/kiranreddi/kvips). For a new protocol, open an issue first so the agent structure can be agreed before you write code. Example testbenches live under [`axi4/examples`](https://github.com/kiranreddi/kvips/tree/main/axi4/examples), [`apb/examples`](https://github.com/kiranreddi/kvips/tree/main/apb/examples) and [`ahb/examples`](https://github.com/kiranreddi/kvips/tree/main/ahb/examples).
