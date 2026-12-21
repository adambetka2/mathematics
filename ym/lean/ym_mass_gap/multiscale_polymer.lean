module

public import ym_mass_gap.multiscale_polymer.kotecky_preiss
public import ym_mass_gap.multiscale_polymer.exact_blocking
public import ym_mass_gap.multiscale_polymer.scale_step
public import ym_mass_gap.multiscale_polymer.clay_blocking_bridge
public import ym_mass_gap.multiscale_polymer.closed_surface_bridge
public import ym_mass_gap.multiscale_polymer.middle_window_multiplaquette

/-!
# Multiscale Blocked Polymer RG & Exact Balaban Coarse-Graining (`ym_mass_gap.multiscale_polymer`)

Builds directly on `ym_mass_gap.clay_track` to implement the multiscale blocked-action Kotecký–Preiss
program across **every compact simple gauge group `g : ContinuumTarget.Gauge`** (`SU(N), SO(N),
Sp(N), G₂, F₄, E₆, E₇, E₈`, including centerless groups):

- **`multiscale_polymer/kotecky_preiss.lean`**:
  Site-pinning decomposition (`polymerZ_site_pin`), zero-degree-bound complex Kotecký–Preiss ratio
  theorem (`kp_ratio_bound`, `kp_avoid_ratio_le`), canonical holomorphic `kpLog` with sharp
  volume-linear norm bound, disjoint additivity, real-valuedness, wrapping-polymer perturbation
  bound, Möbius cluster locality (`kpCluster`), punctured-annulus Schwarz lemma
  (`schwarz_annulus_bound`), and exponential finite-size defect & Cauchy derivative bounds
  (`kp_defect_exp_decay`, `kp_defect_cauchy_deriv`).
- **`multiscale_polymer/exact_blocking.lean`**:
  Product Haar factorization (`integral_links_prod`), normalized gauge-covariant Balaban averaging
  kernel (`blockKernel_integral_eq_one`), exact complex block-spin partition-function identity
  (`complex_block_spin_identity`), entireness (`fluctWeight_entire`), exact coarse gauge invariance
  (`fluctWeight_gauge_invariant`), and concrete 4D torus `m`-step and `2^k`-step parallel transport
  blocking (`torus_exact_blocking`, `torus_multiscale_blocking`).
- **`multiscale_polymer/scale_step.lean`**:
  Exact intra-block / inter-block polymer factorization (`polymerZ_intra_inter_exact`), intra-block
  dressing bound (`renormActivity_norm_le`), one-scale `L ↦ 2L` Kotecký–Preiss contraction &
  4D self-reproducing fixed-point threshold `c + log 16 ≤ μ` (`one_scale_kp_contraction`,
  `one_scale_4d_self_reproducing`), and universal Ricci-curvature-driven entry into the strong-coupling
  rigidity basin with exact exponential asymptotic scaling `2^K ≤ 2 exp((4 log 2 / (η g.ca)) β₀)`
  versus flat abelian `U(1)` (`curvature_asymptotic_scaling_length`, `abelian_never_enters_basin`).
- **`multiscale_polymer/clay_blocking_bridge.lean`**:
  Canonical adjoint Balaban kernel & exact multiscale blocking for every `g : Gauge`
  (`clay_adjoint_multiscale_blocking`), constructors into `Torus.Path` (`path_of_kp_polymer`),
  direct `RigidityStep.Test` (`test_of_kp_mass_margin`), `Torus.Refinement`
  (`refinement_of_multiscale_kp`), Cauchy ladder response bound (`response_bound_of_kp_cauchy`),
  and the 4-channel Clay Millennium assembly `clay_problem_of_multiscale_polymer : Final.Problem tables`.
- **`multiscale_polymer/closed_surface_bridge.lean`**:
  Gauge-invariant closed-2-surface (`s_min = 6`) 3×–4.5× sharper 4D KP thresholds
  (`one_scale_4d_closed_surface_kp`, `one_scale_4d_area_scaling_surface_kp`,
  `closed_surface_threshold_strictly_sharper`), exact center-vortex twist ratio preservation
  under normalized Balaban blocking (`exact_blocking_preserves_twist_ratio`,
  `center_invariant_kernel_twist_commutes`), and the single-scale KP anchor into the
  post-crossover weak-coupling shield (`weak_coupling_passes_of_single_scale_kp_anchor`).
- **`multiscale_polymer/middle_window_multiplaquette.lean`**:
  Multi-plaquette non-local stability & middle-window closed-surface KP budgets
  (`kpMargin_of_nonlocal_perturbation`, `one_scale_4d_multiplaquette_middle_window_kp`,
  `one_scale_4d_area_multiplaquette_kp`, `additive_multiplaquette_kp_stability`,
  `multiplaquette_budget_numerical_slack`).
-/
