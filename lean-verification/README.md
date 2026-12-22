# Strata Research: Lean verification

Source: Derek Betances, *Forecasting with Delayed Evidence* (December 2026), published v1, https://doi.org/10.5281/zenodo.25470263. This audit used the 16-page publication PDF from the public Strata GitHub repository, including the correction appendix.

## Scope of verification

The main result is formalized over real numbers, for an arbitrary finite nonempty expert set, strictly positive normalized weights, expert forecasts in [0,1], learning rate 0 < η ≤ 2, and any nonnegative allowance b.

### Fully checked statements

- **Theorem 1:** The inequality for all bounded outcomes is equivalent to membership in the paper's clipped square-root interval, and the interval is nonempty. In Lean, see `Strata.theorem1`. The endpoint implication uses the convexity of the exponential of the affine loss gap; nonemptiness uses a supporting-line argument for the exponentiated Brier curve (the derivative of a shifted logit is nonnegative). These are alternate proofs of the paper's exact statement, not empirical tests.
- **Propositions 1–3:** The expected binary Brier-loss identity and unique minimizer, the worst-case binary loss lower bound of 1/4, and the weighted squared-loss decomposition. The adversarial-direction and randomized-forecast interpretations are not formalized as separate probabilistic theorems.
- **Credit accounting:** The one-step nonnegative credit bound, telescoping equality, and the shared-pool issuance and settlement identities from Appendix A.
- **Appendix A example:** The proposed p = √m, m = −log((1+exp(−1))/2), is in [0,1] and meets both endpoint loss constraints; Lean proves 5(1−√m)² > log 2 using rational bounds rather than floating-point approximations. The concurrency scenario is interpreted by the paper, not modeled as a state machine here.

### Checked components, not full formalization of the numbered theorem

- **Theorem 2:** Positive-mass path penalty, fixed-share transition row normalization, preservation of total unnormalized mass, factorization induction, and logarithmic identity. Explicit enumeration/induction identifying every path weight with its recursive endpoint mass is not formalized.
- **Theorem 3:** Summing separate lane inequalities. The delayed scheduling algorithm and its lane-count claim are not formalized.
- **Theorem 4:** Exact two-region interval given valid prior maxima A and B. The induction for maintaining those maxima over sorted threshold ties is not formalized.
- **Theorem 5:** Pointwise projection savings given the projection inequality; expected savings identity given a convex-combination witness. Nearest-point existence, uniqueness, the min-max conclusion as one theorem, and PAV algorithm correctness are not formalized.
- **Proposition 4:** Distributional/quantile consistency is not formalized; neither is runtime complexity or the empirical application.

The proofs therefore establish the mathematical claims explicitly checked in Lean; they do **not** certify the complete paper, predictive skill, market data, empirical backtests, source code, or scientific novelty. They are not peer review.

## Reproduce

Prerequisites: Lean 4.19.0 (e.g. through elan), Git and an internet connection to fetch mathlib. Mathlib tag v4.19.0, commit c44e0c8ee63ca166450922a373c7409c5d26b00b.

From this directory:

```sh
lake update
lake exe cache get Mathlib/Analysis/Convex/Deriv.lean Mathlib/Analysis/Convex/Jensen.lean Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean Mathlib/Data/Real/Sqrt.lean Mathlib/Data/Complex/ExponentialBounds.lean Mathlib/Tactic.lean
lake env lean StrataProofs.lean
lake env lean StrataAdditional.lean
```

The Lean sources contain no admitted proof placeholders or custom axioms. The appended `#print axioms` commands report the foundations used by selected theorems. The included `checked.log` records the actual verifier runs.
