import polya_eigenvalues

/-!
# Audit: Pólya's Conjecture for Dirichlet Eigenvalues Formal Package

Asserts the clean public types of the main theorems and prints the foundational dependencies of
every exported theorem across `statement`, `box_polya`, `tiling_polya`, and `berezin_li_yau`.
Every exported theorem depends strictly on Lean 4's standard logical foundations
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PolyaEigenvaluesAudit

open PolyaEigenvalues MeasureTheory Filter Topology Real

-- Clean type assertions for the main exported theorems

-- 1. Unit ball volume formula
example (d : ℕ) :
    omega_d d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
  omega_d_eq_gamma d

-- 2. Pólya's Conjecture for all d-dimensional rectangular boxes (counting & eigenvalue forms)
example {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (boxCount L Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∏ i : Fin d, L i) * Λ ^ ((d : ℝ) / 2) :=
  polya_box_counting hd hL hΛ

example {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (k : ℕ) :
    (2 * Real.pi) ^ 2 * ((k + 1 : ℝ) / (omega_d d * ∏ i : Fin d, L i)) ^ ((2 : ℝ) / d) ≤
      boxEigvalOrdered L k :=
  polya_box_eigenvalue hd hL k

-- 3. Exact Weyl asymptotics and sharpness of (2π)^2
example {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    Tendsto (fun Λ : ℝ => (boxCount L Λ : ℝ) / weylCount d (∏ i : Fin d, L i) Λ)
      atTop (𝓝 1) :=
  polya_box_sharp_weyl_asymptotic hd hL

example {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : (2 * Real.pi) ^ 2 < C) :
    ∃ k : ℕ, boxEigvalOrdered (fun _ : Fin d => (1 : ℝ)) k <
      C * ((k + 1 : ℝ) / (omega_d d * ∏ _i : Fin d, (1 : ℝ))) ^ ((2 : ℝ) / d) :=
  polya_constant_is_sharp hd hC

-- 4. Pólya's 1961 Tiling Domain Theorem & Lattice/Parallelepiped Tilings
example {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TilesEuclideanSpace Ω)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count Ω Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) :=
  polya_tiling_counting hd S hΩ hΛ

example {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TilesEuclideanSpace Ω)
    (spec : DirichletSpectrum d S Ω) (k : ℕ) :
    (2 * Real.pi) ^ 2 * ((k + 1 : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      spec.eigval k :=
  polya_tiling_eigenvalue hd S hΩ spec k

example {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count (openParallelepiped A) Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * |LinearMap.det A.toLinearMap| *
        Λ ^ ((d : ℝ) / 2) :=
  polya_parallelepiped hd S A hΛ

-- 5. Universal Berezin–Li–Yau Theorem (for arbitrary bounded measurable / open domains)
example {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖ξ‖ ^ 2 =
      ((d : ℝ) / (d + 2)) * omega_d d * R ^ (d + 2) :=
  integral_norm_sq_ball hd hR

example {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} {M K : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K)
    (hf_int : Integrable f)
    (hf_sq_int : Integrable (fun ξ => ‖ξ‖ ^ 2 * f ξ))
    (hf_nonneg : ∀ᵐ ξ, 0 ≤ f ξ)
    (hf_le : ∀ᵐ ξ, f ξ ≤ M)
    (hf_mass : ∫ ξ, f ξ = K) :
    ((d : ℝ) / (d + 2)) * K * (K / (M * omega_d d)) ^ ((2 : ℝ) / d) ≤
      ∫ ξ, ‖ξ‖ ^ 2 * f ξ :=
  bathtub_radial_sq_lower hd hM hK hf_int hf_sq_int hf_nonneg hf_le hf_mass

example {d k : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < (volume Ω).toReal) (hΩ_fin : volume Ω ≠ ⊤)
    (E : DirichletEigenfamily d k Ω) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 * (k : ℝ) *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      ∑ j : Fin k, E.lam j :=
  berezin_li_yau_sum_lower hd hΩ_meas hΩ_pos hΩ_fin E

example {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < (volume Ω).toReal) (hΩ_fin : volume Ω ≠ ⊤)
    (E : DirichletEigenfamily d k Ω) (hmono : Monotone E.lam) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      E.lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
  berezin_li_yau_kth_lower hd hk hΩ_meas hΩ_pos hΩ_fin E hmono

example {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (lam : Fin k → ℝ)
    (hsupp : ∀ j x, x ∉ Ω → φ j x = 0)
    (hmemLp : ∀ j, MemLp (φ j) 2 volume)
    (horth : ∀ i j : Fin k,
      ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0)
    (henergy : ∀ j : Fin k,
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2 = lam j)
    (hint_energy : ∀ j : Fin k,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2))
    (hmono : Monotone lam) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 * (k : ℝ) *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      ∑ j : Fin k, lam j ∧
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
  berezin_li_yau_of_orthonormal hd hk hopen hne hbdd φ lam hsupp hmemLp horth henergy
    hint_energy hmono

end PolyaEigenvaluesAudit

-- 1. Statement & Core Infrastructure (`statement.lean`)
#print axioms PolyaEigenvalues.omega_d_zero
#print axioms PolyaEigenvalues.omega_d_eq_gamma
#print axioms PolyaEigenvalues.omega_d_pos
#print axioms PolyaEigenvalues.omega_d_one
#print axioms PolyaEigenvalues.omega_d_two
#print axioms PolyaEigenvalues.omega_d_three
#print axioms PolyaEigenvalues.volume_ball_eq_omega_d
#print axioms PolyaEigenvalues.volume_ball_toReal_eq
#print axioms PolyaEigenvalues.polya_eigenvalue_of_counting
#print axioms PolyaEigenvalues.polya_counting_of_eigenvalue
#print axioms PolyaEigenvalues.volume_openBox
#print axioms PolyaEigenvalues.boxModesBelow_finite
#print axioms PolyaEigenvalues.boxEigvalOrdered_spec
#print axioms PolyaEigenvalues.boxEigvalOrdered_mono

-- 2. Rectangular Boxes & Weyl Asymptotics (`box_polya.lean`)
#print axioms PolyaEigenvalues.two_pow_mul_volume_ball_inter_posOrthant
#print axioms PolyaEigenvalues.volume_ball_inter_posOrthant_toReal
#print axioms PolyaEigenvalues.polya_box_counting
#print axioms PolyaEigenvalues.polya_box_eigenvalue
#print axioms PolyaEigenvalues.boxCount_lower_bound
#print axioms PolyaEigenvalues.polya_box_sharp_weyl_asymptotic
#print axioms PolyaEigenvalues.polya_constant_is_sharp

-- 3. Pólya's 1961 Tiling Domain Theorem & Lattice Tilings (`tiling_polya.lean`)
#print axioms PolyaEigenvalues.DirichletCountingSystem.count_empty
#print axioms PolyaEigenvalues.DirichletCountingSystem.count_biUnion_finset
#print axioms PolyaEigenvalues.DirichletCountingSystem.sum_count_le_of_pairwiseDisjoint
#print axioms PolyaEigenvalues.isometryEquiv_measurePreserving
#print axioms PolyaEigenvalues.polya_tiling_counting
#print axioms PolyaEigenvalues.polya_tiling_eigenvalue
#print axioms PolyaEigenvalues.exactTiling_tilesEuclideanSpace
#print axioms PolyaEigenvalues.polya_exact_tiling
#print axioms PolyaEigenvalues.lattice_fundamental_domain_tiles
#print axioms PolyaEigenvalues.polya_lattice_tiling
#print axioms PolyaEigenvalues.openParallelepiped_tilesEuclideanSpace
#print axioms PolyaEigenvalues.polya_parallelepiped
#print axioms PolyaEigenvalues.openBox_tilesEuclideanSpace
#print axioms PolyaEigenvalues.polya_disjoint_union
#print axioms PolyaEigenvalues.polya_finite_congruent_union

-- 4. Universal Berezin–Li–Yau Theorem & Plancherel Derivation (`berezin_li_yau.lean`)
#print axioms PolyaEigenvalues.integral_norm_sq_ball
#print axioms PolyaEigenvalues.bathtub_radial_sq_lower
#print axioms PolyaEigenvalues.sum_fourier_sq_le_vol
#print axioms PolyaEigenvalues.berezin_li_yau_sum_lower
#print axioms PolyaEigenvalues.berezin_li_yau_average_lower
#print axioms PolyaEigenvalues.berezin_li_yau_kth_lower
#print axioms PolyaEigenvalues.berezin_li_yau_bounded_open
#print axioms PolyaEigenvalues.lpFourier_ae_eq_fourier
#print axioms PolyaEigenvalues.plancherel_fourierNorm
#print axioms PolyaEigenvalues.berezin_li_yau_of_orthonormal
