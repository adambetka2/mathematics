# Dong–Yang Problem 2 Undecidability Reduction and the 248-Vertex `Q₈` Counterexample

## Problem Statement

1. **Dong–Yang Problem 2 (`docs/results/dp/decision.md`):**
   Determine the classes of finite connected simple graphs whose DP color function `dpMin G q` eventually equals the chromatic polynomial `chromCount G q`, is eventually strictly smaller than `chromCount G q`, or is eventually a polynomial.
2. **Kaul–Mudrock Question 7 — Noncommuting Quasiperiod-8 Counterexample (`docs/results/dp/README.md` §3):**
   Construct an explicit simple connected graph (`248` vertices, `778` edges) whose DP color function is eventually quasipolynomial with exact least quasiperiod `8`, and in which every minimizing full cover for sufficiently large `q` has noncommuting based loop permutations.

## Formalized Results (Lean 4, Zero `sorry`, Standard Axioms Only)

All theorems live under `results/dong-yang-dp-undecidability/lean/dp_undecidability/`:

- [basic.lean](lean/dp_undecidability/basic.lean):
  Finite simple graphs `FinGraph`, full & partial DP-covers (`dpMinPartial_eq_dpMin`), gauge invariance, inclusion–exclusion `dpCount_eq_sum_powerset`, moved-count subadditivity, Inequality (1) `prod_pow_sub_prod_le`, connected-component factorization `N_eq_prod_compN`, spanning-tree potentials, forest & unicyclic exact counts, `not_poly_of_two_asymptotics`, and `eventually_min_poly_list`.
- [estimates.lean](lean/dp_undecidability/estimates.lean):
  General uniform nonflat exclusion `uniform_nonflat_exclusion` (Inequality (2) for any `K₄`-free graph with `≤ 1` chordless 4-cycle), general flat rank-≤4 asymptotic `flat_rank4_estimate` (Equation (3)), and general Branch-2 strict lower bound `flat_branch2_exclusion`.
- [presentation_graph.lean](lean/dp_undecidability/presentation_graph.lean):
  The general 3-ring triangulated bouquet presentation graph `presGraph P` for any `P : MarkedPres`, with exact vertex/edge counts (`card_presV`, `card_edges_presGraph`), connectivity (`presGraph_connected`), `K₄`-freeness (`presGraph_isK4Free`), and unique chordless 4-cycle (`presGraph_chordlessSquares_subset`).
- [flat_covers.lean](lean/dp_undecidability/flat_covers.lean):
  Exact gauge equivalence between flat covers of `presGraph P` and permutation actions of `P` (`coverOfAction_isFlat`, `gauge_eq_coverOfAction`), Branch-1 rank-≤4 estimate (`flat_rank4_of_involution`), and Branch-2 strict exclusion (`branch2_of_rho_z_one`).
- [undecidability.lean](lean/dp_undecidability/undecidability.lean):
  Computable extension `extendPres R g` (adjoining `h, z` with `z = [g, h]`, `z² = 1` and cyclically reducing relators), 2-copy transposition equivalence `exists_action_seeing_z_iff`, Cayley finite-group equivalence `hasFinActionSeeingGen_iff_finGroup`, and the master dichotomy `dong_yang_problem2_reduction` simultaneously reducing `HasFinActionSeeingGen R g` to:
  - `¬ EventuallyPolynomial (dpMin G)` (and `¬ EventuallyPolynomial (dpMinPartial G)`),
  - `EventuallyLtChrom G`, and
  - `¬ EventuallyEqChrom G`.
- [q8_counterexample.lean](lean/dp_undecidability/q8_counterexample.lean):
  Explicit `q8Pres` and `q8Graph` (`card_q8Graph_vertices : 248`, `card_q8Graph_edges : 778`, `q8Graph_connected`, `q8Graph_isK4Free`), exact orbit divisibility `q8_eight_dvd_moved_z` (`8 ∣ moved (ρ none)`), eventual period-8 quasipolynomiality `q8_eventually_quasipolynomial_8`, exact least quasiperiod 8 (`q8_least_quasiperiod_8`), and forced noncommutation of loop permutations in every eventual minimizer (`q8_eventual_minimizer_noncommuting`).
- [audit.lean](lean/dp_undecidability/audit.lean):
  `#print axioms` audit for all 20 root theorems.
