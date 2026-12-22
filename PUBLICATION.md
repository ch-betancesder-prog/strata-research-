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

The full manuscript, including the technical correction appendix, is available as a [PDF in this repository](./strata_forecasting_publication.pdf) and as a [published preprint on Zenodo](https://doi.org/10.5281/zenodo.25470263). The original empirical forecasting implementation and its data are not included in this repository at this time. The new Lean verification source and compiler transcript are available below.

### Lean 4 mathematical verification (22 December 2026)

[Zenodo v2 (original paper and Lean supplements)](https://doi.org/10.5281/zenodo.25541249)

- [Verification report (PDF)](./lean-verification/Strata-Lean-Verification.pdf)
- [Lean source and reproduction instructions](./lean-verification/README.md) · [Complete source ZIP](./lean-verification/Strata-Lean-Verification.zip) · [Compiler transcript](./lean-verification/checked.log)

Lean 4.19.0 accepted 37 formal statements, including the full endpoint interval and nonemptiness theorem (Theorem 1), the Brier-loss identities, credit accounting, and the corrected five-forecast inequality. Theorems 2–5 have checked components, but are not fully formalized end to end. This verification is not independent peer review and does not certify the empirical backtests or forecasting implementation.

### Citation

Betances, D. (2026). *Forecasting with Delayed Evidence* (v2). Zenodo. [https://doi.org/10.5281/zenodo.25541249](https://doi.org/10.5281/zenodo.25541249). The [original v1](https://doi.org/10.5281/zenodo.25470263) remains available.

### Status

Preprint / work in progress. Feedback and independent verification are welcome.
