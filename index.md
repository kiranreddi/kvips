---
layout: site
title: KVIPS — Open SystemVerilog UVM Verification IP
description: Open-source SystemVerilog UVM verification IP for AXI4, APB, and AHB, with Verilator CI regressions and commercial simulator run scripts.
full_width: true
---

<section class="hero">
  <div class="shell hero-grid">
    <div class="hero-copy">
      <p class="eyebrow">SystemVerilog UVM · MIT licensed</p>
      <h1>Verification IP, <span>engineered in the open.</span></h1>
      <p>Reusable AXI4, APB, and AHB components with active and passive agents, protocol assertions, scoreboards, functional coverage, and example regressions.</p>
      <div class="hero-actions">
        <a class="btn btn-primary" href="{{ '/docs/getting-started/' | relative_url }}">Run the quick start</a>
        <a class="btn btn-outline" href="{{ '/vips/' | relative_url }}">Explore the VIPs</a>
      </div>
      <div class="hero-note">Verilator regressions run in GitHub Actions on every change</div>
    </div>

    <div class="signal-panel" aria-label="Protocol activity illustration">
      <div class="signal-toolbar">
        <span>kvips / protocol monitor</span>
        <span class="signal-live">CI active</span>
      </div>
      <div class="signal-body">
        <div class="signal-row">
          <span>AXI4</span>
          <svg class="wave" viewBox="0 0 260 34" preserveAspectRatio="none" aria-hidden="true"><path d="M0 24h28V8h31v16h34V8h26v16h42V8h30v16h34V8h35"/></svg>
          <span class="signal-status">PASS</span>
        </div>
        <div class="signal-row">
          <span>APB4</span>
          <svg class="wave" viewBox="0 0 260 34" preserveAspectRatio="none" aria-hidden="true"><path d="M0 24h42V8h52v16h38V8h58v16h28V8h42"/></svg>
          <span class="signal-status">PASS</span>
        </div>
        <div class="signal-row">
          <span>AHB</span>
          <svg class="wave" viewBox="0 0 260 34" preserveAspectRatio="none" aria-hidden="true"><path d="M0 24h21V8h23v16h51V8h19v16h25V8h61v16h20V8h40"/></svg>
          <span class="signal-status">PASS</span>
        </div>
      </div>
    </div>
  </div>
</section>

<section class="proof-strip" aria-label="Project facts">
  <div class="shell proof-grid">
    <div class="proof-item">
      <span class="proof-kicker">Current maturity</span>
      <strong class="proof-value">Example-tested · v0.1</strong>
    </div>
    <div class="proof-item">
      <span class="proof-kicker">Protocol families</span>
      <strong class="proof-value">3 AMBA VIPs</strong>
    </div>
    <div class="proof-item">
      <span class="proof-kicker">Automated validation</span>
      <strong class="proof-value">Verilator CI</strong>
    </div>
    <div class="proof-item">
      <span class="proof-kicker">License</span>
      <strong class="proof-value">MIT open source</strong>
    </div>
  </div>
</section>

<section class="section section--white">
  <div class="shell">
    <div class="section-heading">
      <p class="eyebrow">Verification building blocks</p>
      <h2>Everything needed to drive, observe, and check the bus.</h2>
      <p>KVIPS packages the recurring verification work around each protocol into configurable UVM components that can be adapted to your environment.</p>
    </div>
    <div class="feature-grid">
      <article class="feature-item">
        <span class="feature-number">01 / STIMULUS</span>
        <h3>Configurable agents</h3>
        <p>Master and slave roles, active or passive operation, constrained-random sequences, timing controls, and protocol-specific knobs.</p>
      </article>
      <article class="feature-item">
        <span class="feature-number">02 / CHECKING</span>
        <h3>Protocol-aware checks</h3>
        <p>Interface-bound SVA checkers plus transaction-level scoreboards for handshake, burst, response, and data-integrity behavior.</p>
      </article>
      <article class="feature-item">
        <span class="feature-number">03 / OBSERVABILITY</span>
        <h3>Debug without guesswork</h3>
        <p>Passive monitors, optional transaction recording, trace controls, coverage models, and lightweight statistics where implemented.</p>
      </article>
      <article class="feature-item">
        <span class="feature-number">04 / PORTABILITY</span>
        <h3>Vendor-neutral flows</h3>
        <p>Open SystemVerilog source, Verilator-tested examples, and run scripts for Questa, VCS, and Xcelium to validate in your own toolchain.</p>
      </article>
    </div>
  </div>
</section>

<section class="section section--muted">
  <div class="shell">
    <div class="section-heading section-heading--row">
      <div>
        <p class="eyebrow">Available VIPs</p>
        <h2>Three protocols. One consistent UVM architecture.</h2>
      </div>
      <a class="text-link" href="{{ '/vips/' | relative_url }}">Compare all features</a>
    </div>

    <div class="product-grid">
      <article class="product-card product-card--axi">
        <div class="product-header"><span class="protocol-mark">AXI</span><span class="status">DUT validated</span></div>
        <h3>AXI4 Full</h3>
        <p class="product-subtitle">High-throughput memory-mapped verification with independent channel behavior.</p>
        <ul class="feature-list">
          <li>INCR, FIXED, and WRAP bursts</li>
          <li>Pipelined outstanding transactions</li>
          <li>Exclusive access reservation model</li>
          <li>Error injection and backpressure</li>
          <li>11-test executable RTL-DUT integration flow</li>
        </ul>
        <div class="product-footer">
          <span class="version">v0.1 · AXI4</span>
          <a class="text-link" href="{{ '/vips/axi4/' | relative_url }}">View AXI4</a>
        </div>
      </article>

      <article class="product-card product-card--apb">
        <div class="product-header"><span class="protocol-mark">APB</span><span class="status">DUT validated</span></div>
        <h3>APB3 / APB4</h3>
        <p class="product-subtitle">Focused peripheral-bus verification for register and low-bandwidth interfaces.</p>
        <ul class="feature-list">
          <li>Runtime APB3 or APB4 selection</li>
          <li>PSTRB and PPROT support</li>
          <li>Wait-state and PSLVERR injection</li>
          <li>PSTRB-aware memory writes</li>
          <li>8-test executable APB4 RTL-DUT integration flow</li>
        </ul>
        <div class="product-footer">
          <span class="version">v0.1 · APB3/4</span>
          <a class="text-link" href="{{ '/docs/apb-vip/' | relative_url }}">View APB</a>
        </div>
      </article>

      <article class="product-card product-card--ahb">
        <div class="product-header"><span class="protocol-mark">AHB</span><span class="status status--partial">AHB Full partial</span></div>
        <h3>AHB-Lite</h3>
        <p class="product-subtitle">Burst-capable AHB verification centered on single-master AHB-Lite operation.</p>
        <ul class="feature-list">
          <li>INCR and WRAP burst families</li>
          <li>Variable transfer sizes</li>
          <li>Configurable stalls and errors</li>
          <li>Optional AHB Full signals</li>
        </ul>
        <div class="product-footer">
          <span class="version">v0.1 · AHB-Lite</span>
          <a class="text-link" href="{{ '/docs/ahb-vip/' | relative_url }}">View AHB</a>
        </div>
      </article>
    </div>
  </div>
</section>

<section class="section section--dark">
  <div class="shell architecture-grid">
    <div class="architecture-copy">
      <p class="eyebrow">Consistent architecture</p>
      <h2>A familiar shape across every VIP.</h2>
      <p>Each environment uses the same core pattern, so teams can move between protocols without relearning the integration model.</p>
      <div class="architecture-points">
        <div class="architecture-point">
          <span>01</span>
          <div><strong>Configure</strong><p>Choose role, activity, timing, checking, and protocol options.</p></div>
        </div>
        <div class="architecture-point">
          <span>02</span>
          <div><strong>Connect</strong><p>Bind the parameterized interface and publish monitor transactions.</p></div>
        </div>
        <div class="architecture-point">
          <span>03</span>
          <div><strong>Verify</strong><p>Run directed or random sequences and inspect assertions and scoreboards.</p></div>
        </div>
      </div>
    </div>
    <div class="architecture-diagram" aria-label="UVM architecture diagram">
      <div class="diagram-label">UVM agent</div>
      <div class="agent-row">
        <div class="agent-node">Sequencer<span>sequence items</span></div>
        <div class="agent-node">Driver<span>signal activity</span></div>
        <div class="agent-node">Monitor<span>transactions</span></div>
      </div>
      <div class="diagram-rail"></div>
      <div class="core-node">Parameterized protocol interface<span>AXI4 · APB · AHB</span></div>
      <div class="diagram-rail"></div>
      <div class="agent-row">
        <div class="agent-node">Assertions<span>protocol rules</span></div>
        <div class="agent-node">Scoreboard<span>data integrity</span></div>
        <div class="agent-node">Coverage<span>feature space</span></div>
      </div>
    </div>
  </div>
</section>

<section class="section section--white">
  <div class="shell validation-grid">
    <div class="validation-card">
      <span class="status">Evidence first</span>
      <h3>Clear validation boundaries</h3>
      <p>KVIPS distinguishes automated CI evidence from simulator scripts supplied for local use. That makes adoption decisions easier and avoids unsupported compatibility claims.</p>
      <a class="text-link" href="{{ '/docs/project-status/' | relative_url }}" style="color: var(--acid);">Read project status</a>
    </div>
    <div class="tool-list" aria-label="Simulator support matrix">
      <div class="tool-row"><strong>Verilator 5.x</strong><span class="tool-state tool-state--ci">CI regressions</span><span>Back-to-back and DUT examples run in GitHub Actions.</span></div>
      <div class="tool-row"><strong>Siemens Questa</strong><span class="tool-state">Run scripts</span><span>Compile, simulation, regression, and optional FSDB flows are included.</span></div>
      <div class="tool-row"><strong>Synopsys VCS</strong><span class="tool-state">Run scripts</span><span>Per-protocol example and regression entry points are included.</span></div>
      <div class="tool-row"><strong>Cadence Xcelium</strong><span class="tool-state">Run scripts</span><span>Per-protocol example and regression entry points are included.</span></div>
    </div>
  </div>
</section>

<section class="section section--muted">
  <div class="shell validation-grid">
    <div class="section-heading">
      <p class="eyebrow">Fast path</p>
      <h2>One command to your first regression.</h2>
      <p>Clone the repository and use the top-level Make targets for a smoke test or the complete Verilator example suites.</p>
    </div>
    <div class="code-window">
      <div class="code-window-header"><span>terminal</span><span>bash</span></div>
      <pre><code>git clone https://github.com/kiranreddi/kvips.git
cd kvips

# One smoke test per protocol
make test-smoke

# Full back-to-back Verilator regressions
make test-verilator</code></pre>
    </div>
  </div>
</section>

<section class="section">
  <div class="shell">
    <div class="cta-panel">
      <div>
        <p class="eyebrow" style="color: #4c6716;">Start verifying</p>
        <h2>Inspect the source. Run the examples. Adapt the VIP.</h2>
        <p>KVIPS is open from the protocol interface through the UVM environment, so every design decision is reviewable.</p>
      </div>
      <a class="btn" href="{{ '/docs/getting-started/' | relative_url }}">Open quick start</a>
    </div>
  </div>
</section>
