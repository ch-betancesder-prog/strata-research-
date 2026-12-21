# Strata Research

## Forecasting with Delayed Evidence

**Research preprint · December 2026 · Strata Research**

A mathematical research note on online probability forecasting with delayed outcomes, squared/Brier loss, expert aggregation, fixed-share learning, threshold coherence, and empirical financial forecasting.

### Overview

The note develops an endpoint characterization for a squared-loss mixability constraint, an accounting method for spending previously accumulated loss surplus, and sequential expert-path comparisons. It also discusses delayed-outcome lanes, related threshold events, Euclidean coherence projection, and a financial forecasting backtest.

### Important mathematical qualification

The shared-pool credit accounting identity **does not by itself establish** a single sequential fixed-share regret guarantee for forecasts issued concurrently before their outcomes are observed. Such a guarantee requires a separate delayed-update proof; independent sequential lanes can instead be analyzed lane by lane.

**Counterexample to an unjustified single-run bound:** Two equally weighted constant experts predict 0 and 1. Issue five forecasts before any outcome is observed, with learning rate 1 and zero initial credit; all five outcomes are 1. The maximal feasible prediction at each issue is about 0.616349. Their combined squared loss is about 0.735942, exceeding the ordinary single-run fixed-expert penalty ln(2) ≈ 0.693147 for the always-1 expert. This does not invalidate the credit invariant or the lane-based bound.

### Empirical limitations

The deterministic results concern aggregation losses relative to specified benchmarks, **not** investment profitability or established predictive skill. The Balanced method was selected after an initial comparison; its reported improvements are exploratory, and the reported bootstrap intervals include zero. The historical code and data have not been independently audited. This work has **not been peer reviewed**.

### Manuscript and reproducibility

The original manuscript and a corrections appendix were prepared as PDFs in the accompanying ChatGPT conversation. **The PDF has not yet been uploaded to this GitHub repository.** This README is a public research landing page, not a substitute for the full manuscript. Source code and data are also not included at this time.

### Citation

Strata Research. (2026). *Forecasting with Delayed Evidence*. Research preprint, version with technical qualifications. No DOI assigned.

### Status

Preprint / work in progress. Feedback and independent verification are welcome.
