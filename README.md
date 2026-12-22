# Strata Research

## Forecasting with Delayed Evidence

**Mathematical research preprint · December 2026**

[**Read the complete Strata Research paper (PDF)**](./strata_forecasting_publication.pdf)

[Research overview and mathematical qualifications](./PUBLICATION.md)

**Zenodo DOI (v2, with Lean verification):** [10.5281/zenodo.25541249](https://doi.org/10.5281/zenodo.25541249) · [Original v1](https://doi.org/10.5281/zenodo.25470263)

This preprint studies online probability forecasting with delayed outcomes, squared/Brier loss, expert aggregation, threshold constraints, and coherent forecasts. It also reports exploratory financial forecasting experiments.

**Publication status:** Public preprint, not peer reviewed. The original note is accompanied by technical corrections. In particular, the shared-pool accounting invariant does not alone imply an ordinary single-run fixed-expert regret bound for concurrent predictions. The empirical results and source code have not been independently audited.


### Lean 4 mathematical verification (22 December 2026)

[Zenodo v2 (original paper and Lean supplements)](https://doi.org/10.5281/zenodo.25541249)

- [Verification report (PDF)](./lean-verification/Strata-Lean-Verification.pdf)
- [Lean source and reproduction instructions](./lean-verification/README.md) · [Complete source ZIP](./lean-verification/Strata-Lean-Verification.zip) · [Compiler transcript](./lean-verification/checked.log)

Lean 4.19.0 accepted 37 formal statements, including the full endpoint interval and nonemptiness theorem (Theorem 1), the Brier-loss identities, credit accounting, and the corrected five-forecast inequality. Theorems 2–5 have checked components, but are not fully formalized end to end. This verification is not independent peer review and does not certify the empirical backtests or forecasting implementation.

**Suggested citation for v2:** Betances, D. (2026). *Forecasting with Delayed Evidence* (v2). Zenodo. https://doi.org/10.5281/zenodo.25541249. [PDF](./strata_forecasting_publication.pdf).
