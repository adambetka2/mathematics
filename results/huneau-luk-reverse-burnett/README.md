# 44. Reverse Burnett beyond symmetry

Source — [Reverse Burnett beyond symmetry](https://arxiv.org/abs/2506.21779)

## Target from the shortlist

**Research target. Hard.** Extend the continuum-of-directions result beyond U(1) symmetry. Seek bounds uniform in beam count and separation.

## Statement check

[Huneau–Luk, §§4.6–5](https://arxiv.org/pdf/2506.21779#page=17)
prove a vacuum approximation for small localized U(1)-symmetric data.
Their Definitions 4.12–13 require simultaneous separation of spatial and
null interactions. Lemma 4.16 selects frequencies by successive domination
with the recursion (4.27). Searches on the nonsymmetric reverse conjecture
and public Lean files gave no matching complete proof.

We isolate the finite interaction step at fixed covectors, or at finitely
many sample points. Spatial projections and contractions against a fixed
covector are linear in the beam rescalings. Null squares have no diagonal
terms because each individual covector is null. Hence a pair or triple
square has a nonzero constant mixed difference whenever one pair has
nonzero Lorentz product. The statements below require quantitative
lower bounds on these coefficients. They do not assume separated outputs.

## Partial result

[finite_interactions](lean/reverse_burnett/interactions.lean) handles M simultaneous tests
of arbitrary finite-dimensional covectors. For each linear test require
one coefficient of absolute value at least δ. For each quadratic test
require one null coordinate with a mixed coefficient of absolute value
at least δ. If d ≥ 1 and dδ > 4, one can choose all beam weights in
[d, d(2M+1)] with every absolute test value greater than one.

The [counting proof](lean/reverse_burnett/proof.lean) uses a grid with 2M+1 values per
coordinate. Each failed test is covered by at most two sets, each
meeting every line in one chosen coordinate direction at most once.
For a quadratic test the second set accounts for a small first slope.
Inject each such set times the coordinate grid into the full grid by
replacing the chosen coordinate. Counting leaves a good assignment.

For fixed covectors, spatial components and contractions with a fixed
covector are linear. A contraction with a rescaled individual beam
acquires a further factor ≥ 1. Null squares are quadratic. The bound
depends on M and δ. There is no uniform passage to a continuum of
spacetime points or directions here and no vacuum evolution theorem.
