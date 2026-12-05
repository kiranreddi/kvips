---
layout: docs
title: Documentation
nav_title: Overview
description: How to install KVIPS, run the examples, and wire an AXI4, APB or AHB agent into your own testbench.
permalink: /docs/
---

If you are new to KVIPS, start with the getting started guide. It runs a back-to-back example on Verilator in a few minutes. Then read the guide for the protocol you need.

<ul class="doc-links">
  <li><a href="{{ '/docs/getting-started/' | relative_url }}"><strong>Getting started</strong><span>Prerequisites, your first regression, and how to add a VIP to your compile.</span></a></li>
  <li><a href="{{ '/vips/' | relative_url }}"><strong>VIP catalog</strong><span>What each VIP supports and how it is validated today.</span></a></li>
  <li><a href="{{ '/vips/axi4/' | relative_url }}"><strong>AXI4 VIP</strong><span>Bursts, outstanding transactions, exclusive access and the AXI4 knobs.</span></a></li>
  <li><a href="{{ '/docs/apb-vip/' | relative_url }}"><strong>APB VIP</strong><span>APB3 and APB4 in one image, wait states and PSLVERR.</span></a></li>
  <li><a href="{{ '/docs/ahb-vip/' | relative_url }}"><strong>AHB VIP</strong><span>AHB-Lite bursts, stalls, error responses and the AHB Full options.</span></a></li>
  <li><a href="{{ '/docs/best-practices/' | relative_url }}"><strong>Best practices</strong><span>Integration patterns, configuration and regression habits that hold up.</span></a></li>
</ul>

## Reference material in the repository

Each protocol directory carries deeper documents that are not mirrored on this site: user guides, assertion lists, test plans and spec coverage tables. Browse them under [`axi4/docs`](https://github.com/kiranreddi/kvips/tree/main/axi4/docs), [`apb/docs`](https://github.com/kiranreddi/kvips/tree/main/apb/docs) and [`ahb/docs`](https://github.com/kiranreddi/kvips/tree/main/ahb/docs).

## Getting help

Search the [FAQ]({{ '/docs/faq/' | relative_url }}) first. If your question is not there, [open an issue](https://github.com/kiranreddi/kvips/issues) with the simulator, version and the log excerpt that shows the problem.
