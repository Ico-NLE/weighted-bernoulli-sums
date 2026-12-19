A proof of the Milojević–Sudakov conjecture on weighted Bernoulli sums
Denis Rasskazov

Formal verification
-------------------

This directory contains a standalone Lean project, including the finite
probability law used in the original problem. It requires Lean 4.33.1 and
Mathlib v4.33.1, pinned by lean-toolchain and lake-manifest.json. No
Left to Solve checkout, external solver, or numerical data is required.

Use a Lean installation managed by elan. In the directory containing
this file and lakefile.toml, run

    lake exe cache get
    lake build
    lake env lean Audit.lean

The first command downloads the Mathlib cache and is optional if all
dependencies are already built. A fresh setup needs internet access to
obtain the toolchain and dependencies. Keep lake-manifest.json unchanged.

Audit.lean prints ten theorem statements and their axiom dependencies.
The expected axioms are propext, Classical.choice and Quot.sound.
To replay each module's declarations in the Lean kernel against its
imports, run

    lake env leanchecker -v WeightedBernoulli
    lake env leanchecker -v Sharpness
    lake env leanchecker -v StrictEquality
    lake env leanchecker -v BernoulliProbability
    lake env leanchecker -v Range

Statement map
-------------

For the finite product law and weights of sum one, see

    OMA.solution
    WeightedBernoulli.Sharpness.strictly_above
    WeightedBernoulli.Sharpness.equality_iff
    WeightedBernoulli.Sharpness.strict_equality_iff

Theorem 1.1 on any probability space, with any positive total weight,
is stated in BernoulliProbability.lean. The coordinates are Bool-valued
measurable functions satisfying Mathlib's iIndepFun. Success means true.
The threshold is the integral of the weighted sum under the probability
measure. The declarations are

    WeightedBernoulli.Probability.at_mean
    WeightedBernoulli.Probability.at_mean_eq_iff
    WeightedBernoulli.Probability.above_mean
    WeightedBernoulli.Probability.above_mean_eq_iff

Corollary 1.2 for the finite product law is stated in Range.lean:

    WeightedBernoulli.Range.admissible
    WeightedBernoulli.Range.admissible_strict

Correspondence with the argument
--------------------------------

In WeightedBernoulli.lean, the namespace WeightedBernoulli.Centered
contains secant and reflect_sq (Section 3), compare_tail, dominant_ratio
and separated_pair (Section 4), low_variance (Section 5), high_variance
(Section 6) and strict_strip. The seven numeric_* lemmas verify the
quadratic estimates without a polynomial table. StrictEquality.lean
records the strict improvements needed for Proposition 2.1.

The formal proofs take a different route through some implications.
They transfer the non-strict bound first and obtain the strict bound
by a one-sided limit. Sharpness.lean gives an alternative proof of the
non-strict equality characterization via a derivative inequality.
StrictEquality.lean proves strictness when all weights are small using
the same induction estimates and the disjoint sampling argument.

Attribution
-----------

The question is Conjecture 1 in A. Milojević and B. Sudakov,
arXiv:2606.30287. The original Lean statement was contributed to
Left to Solve by tox5tox5. Its finite law and target are incorporated
in WeightedBernoulli.lean. The proof and earlier reduction R2 were
submitted under the account Ico-NLE. OpenAI Codex (GPT-6) helped
develop the proof and wrote the formalization, as disclosed in the paper.

Original statement: https://github.com/lefttosolve2/open-math-agents/pull/24123
Reduction R2:       https://github.com/lefttosolve2/open-math-agents/pull/42953
Original proof:     https://github.com/lefttosolve2/open-math-agents/pull/259808

The standalone version imports Mathlib directly, includes the definition
and target from the problem, and shortens the seven quadratic estimates.
LICENSE and NOTICE reproduce the Left to Solve license and notices for
the material adapted from that repository.
