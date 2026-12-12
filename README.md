# Unbounded shortest cycles in two-variable integer linear-constraint loops

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136508.svg)](https://doi.org/10.5281/zenodo.25136508)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · December 2026 · Research preprint

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/ShortestLoop.lean) · [Reproduction](#reproduction)

## Question and answer

[Mishel Carelli, ICALP 2026, article 175, §3.1, Question 12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.175/LIPIcs.ICALP.2026.175.pdf#page=7) asks whether, for every fixed number of integer state variables, all single-path linear-constraint loops that have a cycle admit one of bounded positive length.

**No.** Fix any positive integer $m$. With state $(x,y)$ and next state $(x',y')$, impose just

$$x'+m y'=x+1.$$

This is a single relation, given by two opposite weak inequalities. On a closed trace of length $k>0$, summing the equations cancels every $x$ term, leaving $k=m\sum_{i=1}^{k} y_i$. Hence $m$ divides $k$. Conversely, take $(0,1)$ followed by $(i,0)$ for $1\le i<m$, then return to $(0,1)$. The return lengths are exactly the positive multiples of $m$.

The proof is about **integer** transitions, not a modulo instruction, a disjunction of updates or an auxiliary quantified variable. It concerns shortest cycles, not general termination or the running time of a cycle-detection algorithm.

## Sharpness and a finite realization

- **Dimension.** Two coordinates suffice; extra coordinates can be ignored. For one variable the bound two is due to [Carelli, Theorem 14](https://doi.org/10.4230/LIPIcs.ICALP.2026.175), and $x+x'=1$ attains it.
- **Rows.** A single inequality without a self-loop forces a strict linear decrease on every step, so two rows are necessary for arbitrary periods.
- **Geometry.** Even requiring a bounded transition polytope and a deterministic integer successor on its live states does not restore a bound. For $m\ge4$ the paper gives a full-dimensional simplex in $\mathbb R^4$ with precisely the $m$ desired integer transitions, all strictly interior. Five inequalities are minimal for a nonempty bounded full-dimensional polytope in this ambient dimension. The paper lists the complete matrices for the two-, eight- and five-row constructions.

## Verification scope

The main formal statement is `ShortestLoop.question12 : ¬ ∀ n : ℕ, BoundedAt n`. The file defines transitions by integer rows and cycles by closed traces of positive length. Lean 4.33.1 with Mathlib verifies the negative answer, exact return lengths, one-row and two-row boundaries, integer transition graphs, strict thickening, coordinate transformations and the four-row ray lemma. All 36 checked declarations use only standard axioms or subsets thereof. Two exact Python suites supplement the proof. The one-variable upper bound is cited; geometric interpretation, encoding size and model comparisons are proved in the paper.

| Check | Scope | Archived output |
|---|---|---|
| [Strict Lean replay](verification/replay.py) | Fresh project compilation, warnings as errors, all 36 axiom reports | [strict.log](verification/strict.log) |
| [Integer matrices](verification/check.py) | 532,004 bounded state pairs at 52 moduli, relational powers, signed boxes, one-row checks | [check.json](verification/check.json) |
| [Five-row simplex](verification/simplex.py) | All 5,145 edges for $4\le m\le101$, plus exact rational vertices and signed matrix tests | [simplex.json](verification/simplex.json) |

The finite checks are regression tests. They do not substitute for the quantified proofs.

## Reproduction

Use Bash, Python 3.10 or later (standard library only), and Lean via elan. The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
for t in check simplex; do
  python3 -B "verification/$t.py" | diff -u "verification/$t.json" -
done
cd lean
lake exe cache get   # fetch dependency objects on first use
lake build ShortestLoop
lake env python3 -B ../verification/replay.py | diff -u ../verification/strict.log -
```

The [ordinary build log](verification/build.log) records a successful Lake build. The strict replay compiles the source directly into a temporary directory and checks every axiom report against the allowed set `propext`, `Classical.choice`, `Quot.sound`. To build the paper with Tectonic, use `(cd paper && tectonic main.tex)` on a working copy. PDF metadata can vary across TeX installations.

## References and disclosure

- M. Carelli, *Loop Termination and Generalized Collatz Sequences*, [ICALP 2026](https://doi.org/10.4230/LIPIcs.ICALP.2026.175), [arXiv:2605.15094](https://arxiv.org/abs/2605.15094).
- M. Carelli and B. Finkbeiner, *Cycle Detection for Affine Integer Linear Loops*, [Kalpa Publications in Computing 23 (2026)](https://doi.org/10.29007/js2s). The bounded integer successor above is not the restriction of one affine update for $m\ge4$.

AI tools assisted mathematical exploration, drafting, implementation and formal verification. This preprint has not been peer reviewed. Released under the [MIT license](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
