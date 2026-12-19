# From the paper to Lean

[Overview](../README.md) · [Paper](../paper/weighted-bernoulli-sums.pdf) · [Audit](../lean/Audit.lean)

To check the mathematical statement first, open [BernoulliProbability.lean](../lean/BernoulliProbability.lean#L168-L202). To follow the induction, start with [`strict_strip`](../lean/WeightedBernoulli.lean#L1584).

## The ten audited statements

The first four declarations use an arbitrary probability space. The coordinates are measurable Boolean functions with common success probability $p$. Mathlib’s `iIndepFun` expresses independence. The formalized threshold is the integral of the weighted sum.

| Theorem 1.1 | Lower bound | Equality criterion |
| --- | --- | --- |
| At least the mean | [`at_mean`](../lean/BernoulliProbability.lean#L169) | [`at_mean_eq_iff`](../lean/BernoulliProbability.lean#L185) |
| Above the mean | [`above_mean`](../lean/BernoulliProbability.lean#L177) | [`above_mean_eq_iff`](../lean/BernoulliProbability.lean#L195) |

The next four declarations work on the finite product space with weights of sum one. The definition [`probAboveMean`](../lean/WeightedBernoulli.lean#L16-L20) counts ties as successes.

| Finite product law | Lower bound | Equality criterion |
| --- | --- | --- |
| At least the mean | [`OMA.solution`](../lean/WeightedBernoulli.lean#L1948) | [`equality_iff`](../lean/Sharpness.lean#L194) |
| Above the mean | [`strictly_above`](../lean/Sharpness.lean#L215) | [`strict_equality_iff`](../lean/StrictEquality.lean#L599) |

The bridge between these formulations has three steps. [`law`](../lean/BernoulliProbability.lean#L64) computes the distribution of the Boolean vector, [`expectation`](../lean/BernoulliProbability.lean#L109) evaluates the integral, and [`normalized`](../lean/BernoulliProbability.lean#L131) rescales each weight by the positive total.

The final two declarations prove Corollary 1.2 for [all finite positive weight vectors of sum one](../lean/Range.lean#L13-L19).

| Declaration | Biases for which the bound holds universally |
| --- | --- |
| [`admissible`](../lean/Range.lean#L57) | $[0,1/3] \cup \{1/2,1\}$ |
| [`admissible_strict`](../lean/Range.lean#L80) | $[0,1/3)$ |

## Following the induction

Removing two coordinates leaves room to add one new coordinate of arbitrary weight while still using fewer terms. Varying that weight lets the induction hypothesis compare an upper tail of the remaining sum with a lower tail at a different distance from the mean.

| Paper | Proof step | Lean entry points |
| --- | --- | --- |
| [Section 2](../paper/main.tex#L174) | Reduce to $1/4 \leq p < 1/3$ and handle reciprocal biases. | [`of_upper_strip`](../lean/WeightedBernoulli.lean#L1771), [`reciprocal`](../lean/WeightedBernoulli.lean#L1741) |
| [Section 3](../paper/main.tex#L228) | Compare a centered sum with its reflection using discrete integration by parts. | [`secant`](../lean/WeightedBernoulli.lean#L111), [`reflect_sq`](../lean/WeightedBernoulli.lean#L191) |
| [Section 4](../paper/main.tex#L294) | Compare tails, then split according to gaps between the largest weights. | [`compare_tail`](../lean/WeightedBernoulli.lean#L1188), [`dominant_ratio`](../lean/WeightedBernoulli.lean#L337), [`separated_pair`](../lean/WeightedBernoulli.lean#L1436) |
| [Section 5](../paper/main.tex#L424) | Condition on the largest three weights when the remaining sum has small variance. | [`low_variance`](../lean/WeightedBernoulli.lean#L1318) |
| [Section 6](../paper/main.tex#L627) | Treat large variance and verify seven quadratic estimates. | [`high_variance`](../lean/WeightedBernoulli.lean#L983), [`numeric_*`](../lean/WeightedBernoulli.lean#L546-L626) |

The order of the last steps differs between the two proofs. The paper derives the strict bound first. Lean first transfers the inclusive bound and obtains the strict bound by a one-sided limit. For equality in the inclusive bound, Lean uses a [derivative estimate for threshold events](../lean/Sharpness.lean#L78).

## Kernel replay

After the [local build and audit](../README.md#verify-locally), stay in `lean/` and run the following loop. Each invocation checks one module against its imports.

```sh
for module in WeightedBernoulli Sharpness StrictEquality BernoulliProbability Range
do
  lake env leanchecker -v "$module" || exit 1
done
```

The [toolchain](../lean/lean-toolchain) and [manifest](../lean/lake-manifest.json) pin Lean and the package revisions. The [original companion notes](../lean/README.txt) provide more detail on the formalization and its provenance.
