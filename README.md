# Weighted Bernoulli sums at the mean

**[Read the paper](paper/weighted-bernoulli-sums.pdf)** · [Proof guide](docs/proof-guide.md) · [Lean sources](lean/) · [Verify locally](#verify-locally) · [Cite](paper/README.md#citation)

[![Verify Lean](https://github.com/Ico-NLE/weighted-bernoulli-sums/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Ico-NLE/weighted-bernoulli-sums/actions/workflows/verify.yml)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-334f9d)](lean/lean-toolchain)
[![Mathlib v4.33.1](https://img.shields.io/badge/Mathlib-v4.33.1-086d67)](lean/lake-manifest.json)

Select each item independently with probability $p$. Can the chance of collecting at least the expected weight fall below $p$?

**For $0 \leq p \leq 1/3$, the answer is no**, regardless of the number of items or their positive weights. This repository contains Denis Rasskazov’s proof of Conjecture 1 of Milojević and Sudakov ([arXiv:2606.30287](https://arxiv.org/abs/2606.30287)), the equality cases, and a standalone formalization in Lean 4.

## The result

Let $\xi_1,\ldots,\xi_m$ be independent Bernoulli variables with common bias $p$, where $m\geq 1$. For positive weights $w_i$, write

$$
Z = \sum_{i=1}^{m} w_i \xi_i, \qquad
W = \sum_{i=1}^{m} w_i, \qquad
M = \max_i w_i.
$$

The mean is $pW$. [Theorem 1.1](paper/main.tex#L95-L106) gives the following sharp bounds.

| Event | Bias | Lower bound | Equality holds exactly when |
| --- | --- | --- | --- |
| [At least the mean](lean/BernoulliProbability.lean#L169-L174) | $0 < p \leq 1/3$ | $\Pr(Z \geq pW) \geq p$ | $M > (1-p)W$ |
| [Above the mean](lean/BernoulliProbability.lean#L177-L182) | $0 < p < 1/3$ | $\Pr(Z > pW) \geq p$ | $M \geq (1-p)W$ |

At $p=0$, the probabilities are $1$ and $0$, respectively. The distinction between the two equality cases comes from ties. When $M=(1-p)W$, selecting every item except a largest one gives exactly the mean.

## Which biases work for every choice of weights?

![The non-strict bound holds from zero through one third, and at one half and one. The strict bound holds from zero up to but excluding one third.](docs/bias-ranges.svg)

[Corollary 1.2](lean/Range.lean#L57-L81) classifies all biases in $[0,1]$. Filled points are included. The two isolated cases for the non-strict bound follow from symmetry at $p=1/2$ and certainty at $p=1$.

**Why is the circle open at one third?** Take three equal weights and $p=1/3$. The mean is one item’s weight. Exceeding it requires at least two successes, with probability $7/27 < 1/3$.

## Verify locally

With [elan](https://github.com/leanprover/elan) installed, run the following commands in a terminal.

```sh
git clone https://github.com/Ico-NLE/weighted-bernoulli-sums.git
cd weighted-bernoulli-sums/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](lean/Audit.lean) prints ten theorem statements and their axiom dependencies. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification workflow](.github/workflows/verify.yml) also replays each module in the Lean kernel.

The [proof guide](docs/proof-guide.md) connects the paper to individual declarations and explains how to repeat the kernel checks. The proof uses Mathlib directly and requires no external solver or numerical certificate.

## Citation and credits

Denis Rasskazov, *[A proof of the Milojević–Sudakov conjecture on weighted Bernoulli sums](paper/weighted-bernoulli-sums.pdf)*, December 2026. [BibTeX](paper/README.md#citation) · [LaTeX source](paper/main.tex) · [CITATION.cff](CITATION.cff)

The formalization builds on [the statement by tox5tox5](https://github.com/lefttosolve2/open-math-agents/pull/24123), [reduction R2](https://github.com/lefttosolve2/open-math-agents/pull/42953) and [the original proof submission](https://github.com/lefttosolve2/open-math-agents/pull/259808) at Left to Solve. The [license](lean/LICENSE) and [notices](lean/NOTICE) for the adapted Lean material accompany the sources.

As described in the [paper](paper/main.tex#L840-L855), OpenAI Codex (GPT-6) helped develop the proof, wrote the Lean formalization and drafted the manuscript.
