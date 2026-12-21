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

We isolate the finite interaction step at fixed covectors, upgrade it to
arbitrary compact spacetime domains (continuum of points) via both finite
`ε`-net discretization and uniform-in-beam-count lacunary selection, and
establish the non-U(1)-symmetric Lorentzian null geometry and 3+1D
transverse-traceless (TT) Burnett stress-energy weak-limit realization.

## Verified results

### 1. Grid-counting interaction selection (`statement.lean`, `proof.lean`, `interactions.lean`)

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

### 2. Continuum-of-points stability & uniform lacunary separation (`continuum.lean`)

[continuum.lean](lean/reverse_burnett/continuum.lean) upgrades fixed-point selection to arbitrary
compact spacetime domains `S`:

- `selection_margin` and `finite_interactions_margin` extend grid selection to any prescribed
  quantitative margin `μ > 0` whenever `4 μ < d δ`.
- `exists_eps_net` and `compact_net_selection` discretize any compact pseudometric set `S` by a
  finite `ε`-net `P ⊆ S` and transfer explicit oscillation/Lipschitz bounds on the weight box to
  simultaneous separation `γ < |F j x w|` at every `x ∈ S`.
- `local_ball_continuum_selection` gives continuum-of-points separation on a metric ball
  `Metric.closedBall x₀ r` with weights in `[d, d(2|J|+1)]` (linear in test count `|J|`).
- `lacunary_linear_lower` and `lacunary_null_quadratic_lower` formalize Huneau–Luk successive
  domination `R * w(k) ≤ w(k+1)` (`IsLacunary R w`): the required ratio
  `R ≥ max 2 (1 + 8 C² M / δ)` is **completely independent of the beam count `N`**.
- `compact_continuum_lacunary_selection` extracts uniform `δ > 0` and `M ≥ 0` over any compact
  topological space `S` and continuous nondegenerate linear/null-bilinear families, producing a
  single geometric weight vector `w_a = w₀ R^a` that simultaneously separates every bounded
  linear and multi-beam null-quadratic combination at every point `x ∈ S`.

### 3. Arbitrary-dimension Lorentzian null geometry & 3+1D non-U(1) TT polarization algebra (`lorentz_tt.lean`)

[lorentz_tt.lean](lean/reverse_burnett/lorentz_tt.lean) removes U(1) symmetry in arbitrary
`(1 + n)`-dimensional Minkowski space and establishes the full 3+1D Burnett stress-energy
realization:

- `minkInner_futureNull_eq_chordal`, `minkInner_futureNull_neg_of_ne_dir`, and
  `minkInner_futureNull_sep_bound` prove that for any future-directed null covectors
  `ξ, ζ ∈ ℝ^{1+n}`, `η(ξ, ζ) = -(1/2) |ξ⃗| |ζ⃗| ‖ξ̂ - ζ̂‖₂² < 0` whenever `ξ̂ ≠ ζ̂`, with explicit
  angular/chordal lower bounds.
- `non_u1_null_beam_separation` and `non_u1_interaction_square` connect arbitrary `(1 + n)`-D
  pairwise non-collinear future-directed null covector fields directly to both
  `compact_continuum_lacunary_selection` (over arbitrary compact domains `S`) and
  `finite_interactions`.
- `polPlus_isTT`, `polCross_isTT`, `polBasis_orthonormal`, `polAngle_isTT_and_unit`, and
  `polBasis_linearIndependent` explicitly construct a 2-dimensional orthonormal
  transverse-traceless (TT) polarization basis `(E_+(ξ), E_×(ξ))` for every future-directed
  null covector `ξ ∈ ℝ^{1+3}` without any U(1) symmetry.
- `pd4_gwAnsatz`, `burnett_stress_energy_decomp`, `oscillatory_integral_bound`, and
  `burnett_weak_limit` prove that for any finite non-U(1)-symmetric family of pairwise distinct
  future-directed null covectors `ξ_a ∈ ℝ^{1+3}`, densities `f_a ≥ 0`, and polarization angles
  `φ_a`, the high-frequency TT gravitational wave
  `h_λ(x) = λ ∑_a √(8 f_a) e(ξ_a, φ_a) cos(ξ_a · x / λ)` has exact quadratic Burnett stress-energy
  equal to `∑_a f_a (ξ_a ⊗ ξ_a)` plus zero-mean double-frequency and sum/difference pair cosines,
  which converge weakly in `D'(ℝ⁴)` to `∑_a f_a (ξ_a ⊗ ξ_a)` at explicit quantitative rate `O(λ)`
  as `λ → 0⁺`.

## Remaining scope

Nonlinear curved-spacetime vacuum Einstein evolution beyond U(1) symmetry and passage to an
uncountable continuum of null directions remain open.
