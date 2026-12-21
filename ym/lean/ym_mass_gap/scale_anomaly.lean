module

public import ym_mass_gap.scale_anomaly.landau_shield
public import ym_mass_gap.scale_anomaly.haar_zero_defect
public import ym_mass_gap.scale_anomaly.corridor_endpoints
public import ym_mass_gap.scale_anomaly.strain_compensation
public import ym_mass_gap.scale_anomaly.dynamical_verdict
public import ym_mass_gap.scale_anomaly.gromov_strain_audit
public import ym_mass_gap.scale_anomaly.nonlocal_strain_revisit
public import ym_mass_gap.scale_anomaly.iwf_obstructions_and_duality

/-!
# Scale-Anomaly Heat-Capacity Shield, Bulk-Variance Cancellation, and Intensive Strain Compensation

Root entry point for `ym_mass_gap.scale_anomaly`:

* `landau_shield.lean`: Universal all-real-coupling reflection nonnegativity (`reading_nonneg_all`),
  sharp one-sided Landau–Kolmogorov second-derivative interpolation (`landau_kolmogorov_one_sided`,
  `landau_kolmogorov_sharp_witness`, `landau_kolmogorov_optimal`), and the real-axis bulk-cancelled
  Scale-Anomaly Heat-Capacity Defect (`scaleHeatDefect A ν k b = 81 * Var_L(E) - Var_{3L}(E)`),
  which eliminates the `O(L⁴) = O(81ᵏ)` extensive specific heat that caused `VarianceShield`'s
  complex-disc slope bound to blow up as `O(L²) = O(9ᵏ)`.
* `haar_zero_defect.lean`: Exact 4D infinite-temperature volume laws (`energyMean_at_zero_exact_volume_law`,
  `energyVar_at_zero_exact_volume_law`) and unconditional proof that `scaleHeatDefect A ν k 0 = 0`
  identically across every triadic scale `k : ℕ`, every compact gauge group `G`, every probability
  measure `ν`, and every `Torus.Action G`.
* `corridor_endpoints.lean`: Formalizes `ScaleAnomalyShield` and `UniformScaleAnomalyShield`,
  proves all-coupling finite-box rigidity (`passes_of_log_sq_scaleHeatDefect`), the contrapositive
  soft-coupling falsification theorem (`soft_coupling_forces_scaleHeatDefect_blowup`), diverging
  calibrated couplings (`reached_of_log_sq_scaleHeatDefect`, `clay_adjoint_reached_of_scale_anomaly`,
  `su2Fund_reached_of_scale_anomaly`), the full all-group Clay endpoint (`clay_problem_of_scale_anomaly_shield`),
  and the triadic sub-scale physical Wilson seam bridge (`shift_pass_of_subscale_pressure`,
  `shift_pass_of_rg_scale_anomaly`) removing exact grid-divisibility between `3^(m+1)` and `L * D N`.
* `strain_compensation.lean`: Formalizes §§3, 8, and 9 of `ym/notes/compensation.md` in Lean:
  all-volume variational give-back & susceptibility bounds (`variational_giveback_upper`,
  `variational_slope_sqrt_susceptibility`, `surviving_fraction_of_susceptibility`), the exact
  Hilbert-space Dirichlet covariant strain cancellation (`strain_hessian_cancellation`,
  `strain_div_free_zero`, `intensive_strain_gap_survival`) bypassing extensive `χ_max ∝ L³`, and
  the Bochner heat-smoothing / connected Hessian–gradient balance split (`heat_gap_rate_identity`,
  `connected_vacuum_strain_negative`).
* `dynamical_verdict.lean`: Formalizes the proof-and-disproof verdict on `ScaleAnomalyShield` and
  `StrainFlow` for bare 4D compact simple Wilson gauge theories as `b → ∞`:
  (1) unconditional positive-coupling `ScaleAnomalyShield` on `[0, strongShieldRadius M]` (`> 0`)
      across all compact gauge groups (`scaleAnomalyShield_strong_coupling`,
      `su2Fund_scaleAnomalyShield_strong_coupling`);
  (2) post-crossover `WeakCouplingScaleAnomalyShield` anchored at any passing box `(k₀, β₀)`,
      bypassing intermediate bulk phase transitions (`passes_of_weak_coupling_scale_anomaly`,
      `length_bound_of_weak_coupling_corridor_shield`);
  (3) disproof of `[0, ∞)` `ScaleAnomalyShield` / `UniformScaleAnomalyShield` under Borgs–Kotecký
      first-order bulk phase coexistence with explicit `Θ(6561^(k+1))` corridor blowup
      (`bulk_coexistence_disproves_scaleAnomalyShield`,
      `two_phase_corridor_scaleHeatDefect_exponential_blowup`), disproof of local single-link
      intensive `StrainFlow` vs. global nonlocal trace permission on 4D `SU(N)`
      (`local_strainFlow_impossible_for_suN`, `global_trace_floor_permits_nonlocal_flow`), and
      the four-method no-go theorem (`existing_methods_four_obstructions`);
  (4) exact equivalence (`↔`) on `[0, B]` (`scaleAnomalyShield_iff_passes_interval`) and the
      5-way equivalence across all couplings `b ≥ 0` (`clay_sized_scaleAnomalyShield_five_way_iff`,
      `su2Fund_scaleAnomalyShield_five_way_iff`).
* `gromov_strain_audit.lean`: Audits proved and open Gromov conjectures for building a mode-averaged
  `StrainFlow` on 4D `SU(N)` Wilson gauge theory:
  (1) divergence-free Gromov eigenmode invariance & one-sided horizontal reduction
      (`gromov_div_free_eigenmode_invariance_and_reduction`), all-mode collapse
      (`gromov_all_mode_bound_iff_range_bound`), Pythagorean `L²` cost increase
      (`div_free_increases_l2_flow_cost`), and exact equivalence between approximate `L²`
      continuity repairs and the Poincaré spectral gap (`gromov_continuity_repair_iff_poincare_gap`);
  (2) explicit two-stage `Gromov.Physics` + Lüscher Casimir–Wilson strain split & Schwinger–Dyson
      identity (`two_stage_casimir_wilson_strain_split`);
  (3) intrinsic Cartan-rigidity dimension deficit `D < D(D+1)/2` (`intrinsic_strain_cartan_rigid_deficit`)
      and constant-mode formal-adjoint obstruction (`constant_kernel_blocks_local_right_inverse`);
  (4) gauge-equivariant horizontal trace concentration (`equivariant_horizontal_trace_floor`,
      `suN_horizontal_trace_enhancement`) and the `< 0.94%` 4D `SU(2)` razor margin
      `8 / 3 < suNAsympRate 2 < 8 / 3 + 3 / 100` (`su2_horizontal_floor_razor_margin`).
* `nonlocal_strain_revisit.lean`: Exact analytic revisit of nonlocal/mode-averaged coupling-flow
  strain (`compensation.md` §6, `scale-anomaly-shield.md` §2.6):
  (1) exact `SU(2)` quaternion Stage-2 Casimir & GTG commutator identities
      (`su2_im_sq_casimir_split`, `su2_im_dot_casimir_split`, `su2_commutator_eq_two_cross_sq`);
  (2) exact multi-eigenfunction Stage-2 Casimir–Wilson Lüscher inversion
      (`stage2_casimir_luscher_inversion`);
  (3) exact non-perturbative Integrated Wilson-Flow continuity, all-`T` Schwinger–Dyson identity,
      and Gaussian zero-residual theorem (`integrated_wilson_flow_continuity_and_sd`);
  (4) dynamic-exponent `z = 2` Langevin square-root transfer-gap recovery
      (`langevin_sqrt_mass_recovery`) and corrected `> 50%` 4D `SU(2)` horizontal trace-floor
      headroom (`su2_langevin_horizontal_headroom`).
* `iwf_obstructions_and_duality.lean`: Sharp classification of deterministic IWF, Damped IWF,
  Iterated IWF, and general coupling flows alongside the Stochastic Langevin-Semigroup bridge:
  (1) exact Liouville–Wilson-Flow Jacobian (`wilson_flow_liouville_jacobian_exact`) and
      unconditional Jarzynski / KL / all-`T` Schwinger–Dyson sandwich
      (`wilson_flow_jarzynski_kl_and_sd_bounds`);
  (2) generalized time-dependent, damped, and `M`-stage iterated IWF continuity with exact
      uniqueness of the stochastic Langevin-semigroup pullback canceling `Δ u_T`
      (`langevin_pullback_cancels_laplacian_iff`);
  (3) exact closed-form `S¹`/`SU(2)` IWF, unconditional `L²`-Laplacian exponential saddle-blowup
      obstruction even on `SU(2)` (`iwf_saddle_l2_laplacian_blowup_even_on_su2`: `e^{3T}` on `S¹`,
      `e^{T}` on `S³`), damped-IWF convergence threshold (`α > 2 λ₁`), and exact `SU(N)` vs. `U(1)`
      Morse-index elevation (`suN_vs_u1_morse_index_elevation`);
  (4) universal minimax stress-tensor duality for all flows (`stress_tensor_duality_all_flows`),
      bimodal coexistence exponential flow-norm explosion
      (`sublevel_set_coarea_flux_and_coexistence_explosion`), Schwinger–Dyson–Poincaré variance
      bound (`langevin_poincare_bounds_plaquette_variance`), and unified Clay `Final.Problem` &
      `Shift.Pass` endpoints (`langevin_semigroup_clay_and_shift_endpoints`).
-/
