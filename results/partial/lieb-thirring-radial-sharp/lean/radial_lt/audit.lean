import radial_lt.main

open RadialLiebThirring MeasureTheory Set

-- 1. Unconditional Choquet bound for ALL d ≥ 6:
example {d : ℕ} (hd : 6 ≤ d) (N : ℕ) {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    (hcont : ContinuousOn g (Ici 0)) (hgR : ∀ c, R ≤ c → g c = 0) :
    ∑ ℓ ∈ Finset.range N, harmonicDim d ℓ * g (centrifugal d ℓ) ≤
      (1 / (Nat.factorial (d - 2) : ℝ)) * ∫ c in (0 : ℝ)..R, c ^ (((d : ℝ) - 3) / 2) * g c :=
  harmonic_choquet_bound_d_ge_6 hd N hR hconv hanti hcont hgR

-- 2. Unconditional 3D non-s-wave Choquet bound:
example (N : ℕ) {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ (Ici 0) g) (hanti : AntitoneOn g (Ici 0))
    (hcont : ContinuousOn g (Ici 0)) (hgR : ∀ c, R ≤ c → g c = 0) :
    ∑ ℓ ∈ Finset.Icc 1 N, (2 * (ℓ : ℝ) + 1) * g ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≤
      ∫ c in (0 : ℝ)..R, g c :=
  harmonic_choquet_bound_3d_non_swave N hR hconv hanti hcont hgR

-- 3. Unconditional C^1 Liouville positivity shield:
example {s A B lam : ℝ} (hAB : A ≤ B) {U v v' ξ : ℝ → ℝ}
    (hξ : ∀ t ∈ Icc A B, HasDerivAt ξ (Real.sqrt (liouvilleWeight s t)) t)
    (hv : ∀ t ∈ Icc A B, HasDerivAt v (v' (ξ t)) (ξ t))
    (hv' : ContinuousOn v' (ξ '' Icc A B)) (hU : ContinuousOn U (Icc A B))
    (hvA : v (ξ A) = 0) (hvB : v (ξ B) = 0) :
    ∫ t in A..B,
      ((deriv (fun x => liouvilleAmp s x * v (ξ x)) t) ^ 2 +
        (1 / 4 : ℝ) * (liouvilleAmp s t * v (ξ t)) ^ 2 +
        lam * liouvilleWeight s t * (liouvilleAmp s t * v (ξ t)) ^ 2 -
        U t * (liouvilleAmp s t * v (ξ t)) ^ 2) ≥
      (∫ z in (ξ A)..(ξ B), (v' z) ^ 2) +
        ∫ t in A..B, (lam - U t / liouvilleWeight s t) *
          Real.sqrt (liouvilleWeight s t) * (v (ξ t)) ^ 2 :=
  liouville_quadratic_form_lower_bound hAB hξ hv hv' hU hvA hvB

-- 4. Exact L_{1, 3}^{cl} = 1 / (15 π²):
example : L_cl 1 3 = 1 / (15 * Real.pi ^ 2) := L_cl_one_three

#print axioms RadialLiebThirring.harmonic_choquet_bound_d_ge_6
#print axioms RadialLiebThirring.harmonic_choquet_bound_3d_non_swave
#print axioms RadialLiebThirring.liouville_quadratic_form_lower_bound
#print axioms RadialLiebThirring.hyperbolic_beta_integral
#print axioms RadialLiebThirring.semiclassical_constant_identity
#print axioms RadialLiebThirring.continuous_angular_momentum_lt_sharp
#print axioms RadialLiebThirring.radial_lieb_thirring_sharp_d_ge_6
#print axioms RadialLiebThirring.radial_lieb_thirring_3d_non_swave_sharp
#print axioms RadialLiebThirring.radial_lieb_thirring_3d_non_swave_gamma_one
#print axioms RadialLiebThirring.block_radial_so_d1_lifting_sharp
#print axioms RadialLiebThirring.anisotropy_3d_cubic_identity
#print axioms RadialLiebThirring.anisotropy_3d_beats_read_schulz
#print axioms RadialLiebThirring.anisotropy_kinetic_rigidity_d
#print axioms RadialLiebThirring.anisotropy_3d_exact_semiclassical
#print axioms RadialLiebThirring.anisotropy_3d_explicit_thresholds
#print axioms RadialLiebThirring.anisotropy_2d_exact_semiclassical
#print axioms RadialLiebThirring.transport_exact_cross_cancellation
#print axioms RadialLiebThirring.transport_quadratic_collapse_d
#print axioms RadialLiebThirring.transport_amgm_determinant_lower_bound
#print axioms RadialLiebThirring.transport_sl_degeneration_obstruction
#print axioms RadialLiebThirring.radial_3d_surplus_linear_lower_bound
#print axioms RadialLiebThirring.radial_3d_langer_midpoint_obstruction
#print axioms RadialLiebThirring.liouville_schwarzian_criticality_and_floor
#print axioms RadialLiebThirring.witten_3d_hypercube_alternating_identity
#print axioms RadialLiebThirring.inv_L_cl_one_three
