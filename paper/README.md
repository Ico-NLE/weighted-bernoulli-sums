# A proof of the Milojević–Sudakov conjecture on weighted Bernoulli sums

**Denis Rasskazov** · December 12, 2026 · 11 pages

[Read the PDF](weighted-bernoulli-sums.pdf) · [LaTeX source](main.tex) · [Proof guide](../docs/proof-guide.md) · [Overview](../README.md)

The [original conjecture](https://arxiv.org/abs/2606.30287) is Conjecture 1 in the paper by Milojević and Sudakov. The manuscript here gives the proof, equality conditions and the sharp parameter ranges for both events. Its final page describes the formal verification and the use of AI.

## Build the paper

The figure and bibliography are part of `main.tex`. With a full TeX Live installation, run the following commands from the repository root. Three passes resolve the cross-references.

```sh
cd paper
for pass in 1 2 3
do
  pdflatex -file-line-error -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

The output is `main.pdf`. The distributed PDF has a separate filename so a local build leaves it intact. The ancillary Lean files referenced in the paper are in [`lean/`](../lean/).

## Citation

```bibtex
@unpublished{rasskazov2026weighted,
  author = {Rasskazov, Denis},
  title  = {A proof of the {Milojevi\'c--Sudakov} conjecture on weighted {Bernoulli} sums},
  year   = {2026},
  note   = {Manuscript with a Lean 4 formalization},
  url    = {https://github.com/Ico-NLE/weighted-bernoulli-sums}
}
```
