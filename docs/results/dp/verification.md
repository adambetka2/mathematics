# Verification scope

The [repository formalization](../../../results/kaul-mudrock-dp-coloring/README.md) now verifies the full expanded cube count, the uniform minimization argument, the finite low-rank identity (`DP.Cube.lowTable`), and the unconditional disproof over both full and arbitrary partial DP-covers (`DP.Cube.raw_not_eventually_polynomial_unconditional`, `DP.Cube.raw_partial_not_eventually_polynomial_unconditional`) directly inside the Lean 4 kernel using only standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`). The Python scripts and original `comparison.lean` below remain only as historical/independent cross-checks.

## Explicit sufficient threshold for the cube

The twenty-vertex proof works, for example, for all integer q ≥ 2^72. This is intentionally crude.

Any null simple cycle of length at most four lifts closed in the coned-face cube. Start at a corner. Replace each passage through a center by at most two cube edges, using at most two triangles per passage and four triangles in total. The resulting word has length at most four and each bit occurs evenly. Sort it by at most six adjacent swaps, each using four triangles in a square. Cancel equal adjacent flips. Thus every such loop moves at most 28D colors by subadditivity, also after changing basepoint.

A rank-three subset without an essential square has at most three fundamental cycles, since among simple graphs of rank three the largest edge count is six. Its loss from the canonical equality count is at most 84D q^16. Put M=2^64. For a nonflat cover minus the proposed flat competitor the lower bound is

$$q^{16}(Dq-84-84MD-2M).$$

Here 84 allows all essential squares to have one fewer fixed color than the odd competitor, and the two tails use M terms each. This is positive for D≥2 and q≥256M. In the flat family the total derivative error is at most 20M q^15, smaller than 84 q^16 in that same range.

## Reproduction

Run from the root of the repository.

```sh
uv run python -B docs/results/dp/check.py
lake env lean docs/results/dp/comparison.lean
```

The Python scripts use only the standard library. The checker regenerates [cube.json](cube.json). The graph uses vertex IDs 0–7 for the corner pairs and 8–19 for the center pairs. A triple (i,j,t) gives an undirected edge with transport the t-th power of the chosen involution. Coefficients in the JSON file start at the constant term.

* [cube.py](cube.py) counts 48 triangles with no twist, 108 untwisted squares and 84 twisted squares. For residual fixed count f=0 or 1 enumerate assignments to eight corners up to permuting and flipping the color pairs. Give the first appearance of each new pair its next index and canonical orientation. After k pairs have been used, there are q−f−2k choices for a fresh oriented member. For each completed corner pattern multiply the fresh-choice factors by one factor q−d for each center, where d counts distinct colors excluded by its four incident transports. Centers are independent. This yields the two exact polynomials with integer coefficients, with no interpolation or sampling.
* [check.py](check.py) also enumerates actual labeled corner assignments for q=1,…,6 with the reversal involution. It checks the resulting counts 0, 0, 0, 0, 12606800, 5265844224. These are counts of the specified covers. No claim is made that they are optimal for small q.
* [quaternion.py](quaternion.py) builds the graph and an explicit Q₈ connection. It checks the multiplication law and enumerates all simple cycles of lengths 3–5. It finds 532 trivial triangles, 884 trivial squares, one square with product −1, 2016 trivial pentagons and 62 pentagons with product −1. This verifies the short loops in the example, not the general presentation argument.
* [Comparison.lean](comparison.lean) checks common fixed-color transport using the repository's gauge covariance theorem, three uniform comparisons **given** the derived estimates, and the polynomial obstruction **given** the coefficient gap. All five axiom reports returned only propext, Classical.choice and Quot.sound. The Lean file does not formalize the graph topology, inclusion–exclusion expansion, error estimates, polynomial computation or undecidability reduction. Those remain written proofs.

## Prior-work search on 20 December 2026

The original [Kaul–Mudrock paper, Question 7](https://arxiv.org/abs/1904.07697) and [the 2026 bipartite case, Question 2](https://arxiv.org/abs/2608.02335) were checked directly. The examples have triangles and lie outside the latter result. [Dong and Yang](https://arxiv.org/abs/2105.11081) ask separate questions about comparison with the chromatic polynomial. The [dual DP function](https://arxiv.org/abs/2407.04807) maximizes over full covers and is a different invariant.

Searches covered the paper numbers and combinations of DP color function, polynomiality, eventual polynomial, quasipolynomial, Kaul, Mudrock, counterexample, projective plane, holonomy and undecidability. GitHub repository, issue and code searches included “DP color function”, “Kaul” with “Mudrock”, and “2608.02335”. The [clique-gluing counterexample](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/kaul-2112.05316-ques3) concerns different questions. The [enumerative chromatic choosability survey](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/survey.md) concerns related list coloring work. I located no prior resolution of Question 7 in the sources searched. Search coverage is incomplete and does not establish priority.
