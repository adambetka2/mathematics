module

public import MassGap.ScaleAnomaly.DiffusiveCurvatureScreening

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section CartanSchoutenVsLeviCivita

theorem cartan_schouten_zero_vs_levi_civita_sphere_index {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    (∀ s : ℝ, ((-Real.sin s) ^ 2 + (Real.cos s) ^ 2) - ((Real.cos s) ^ 2 + (Real.sin s) ^ 2) = 0) ∧
    (let c := Real.cos (r / 2)
     let J : ℝ → ℝ := fun s => Real.cos (s - r / 2) / c
     let J' : ℝ → ℝ := fun s => -Real.sin (s - r / 2) / c
     J 0 = 1 ∧ J r = 1 ∧
     J r * J' r - J 0 * J' 0 = -(2 * Real.tan (r / 2)) ∧
     J r * J' r - J 0 * J' 0 ≤ -r) := by
  have hc_pos : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc_ne : Real.cos (r / 2) ≠ 0 := hc_pos.ne'
  refine ⟨fun s => by ring, ?_⟩
  dsimp only
  have hJ0 : Real.cos (0 - r / 2) / Real.cos (r / 2) = 1 := by
    rw [zero_sub, Real.cos_neg, div_self hc_ne]
  have hJr : Real.cos (r - r / 2) / Real.cos (r / 2) = 1 := by
    have hsub : r - r / 2 = r / 2 := by ring
    rw [hsub, div_self hc_ne]
  have hI :
      Real.cos (r - r / 2) / Real.cos (r / 2) * (-Real.sin (r - r / 2) / Real.cos (r / 2)) -
      Real.cos (0 - r / 2) / Real.cos (r / 2) * (-Real.sin (0 - r / 2) / Real.cos (r / 2)) =
      -(2 * Real.tan (r / 2)) := by
    rw [hJr, hJ0, one_mul, one_mul]
    have hsub : r - r / 2 = r / 2 := by ring
    rw [hsub, zero_sub, Real.sin_neg, Real.tan_eq_sin_div_cos]
    ring
  have hkc := (kendall_cranston_sphere_curvature_drift 2 (by norm_num) hr0 hrpi).1
  refine ⟨hJ0, hJr, hI, ?_⟩
  rw [hI]
  norm_num at hkc
  linarith

end CartanSchoutenVsLeviCivita

section ZeroTrigLeviCivitaIsometry

def zeroTrigLC (a ux uy uz wx wy wz : ℝ) : ℝ × ℝ × ℝ :=
  let im2 := ux ^ 2 + uy ^ 2 + uz ^ 2
  let fac := (1 - a) * (ux * wx + uy * wy + uz * wz) / im2
  ( a * wx - (uy * wz - uz * wy) + fac * ux,
    a * wy - (uz * wx - ux * wz) + fac * uy,
    a * wz - (ux * wy - uy * wx) + fac * uz )

theorem zero_trig_levi_civita_pt_isometry {a ux uy uz wx wy wz : ℝ}
    (hunit : a ^ 2 + ux ^ 2 + uy ^ 2 + uz ^ 2 = 1)
    (him : ux ^ 2 + uy ^ 2 + uz ^ 2 ≠ 0) :
    zeroTrigLC a ux uy uz ux uy uz = (ux, uy, uz) ∧
    (let res := zeroTrigLC a ux uy uz wx wy wz
     res.1 ^ 2 + res.2.1 ^ 2 + res.2.2 ^ 2 = wx ^ 2 + wy ^ 2 + wz ^ 2) := by
  have him_eq : ux * ux + uy * uy + uz * uz = ux ^ 2 + uy ^ 2 + uz ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · unfold zeroTrigLC
    dsimp only
    rw [him_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · field_simp [him]; ring
    · field_simp [him]; ring
    · field_simp [him]; ring
  · unfold zeroTrigLC
    dsimp only
    field_simp [him]
    linear_combination
      ((ux ^ 2 + uy ^ 2 + uz ^ 2) ^ 2 * (wx ^ 2 + wy ^ 2 + wz ^ 2) -
        (ux ^ 2 + uy ^ 2 + uz ^ 2) * (ux * wx + uy * wy + uz * wz) ^ 2) * hunit

end ZeroTrigLeviCivitaIsometry

section ONeillVarianceTheorem

theorem oneill_4d_transverse_variance_theorem
    (q ε : Fin 4 → ℝ) (hq_nn : ∀ μ, 0 ≤ q μ) (hq_sum : ∑ μ : Fin 4, q μ = 1) :
    let μ_q : ℝ := ∑ ν : Fin 4, q ν * ε ν
    (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = ∑ μ : Fin 4, q μ * (ε μ - μ_q) ^ 2) ∧
    (0 ≤ ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2) ∧
    ((∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = 0) ↔ (∀ μ : Fin 4, 0 < q μ → ε μ = μ_q)) ∧
    ((ε 0 = 1 ∧ ε 1 = 0 ∧ ε 2 = 0 ∧ ε 3 = 0 ∧ 0 < q 0 ∧ q 0 < 1) →
      6 * (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2) = 6 * q 0 * (1 - q 0) ∧
      0 < 6 * (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2)) := by
  dsimp only
  set μ_q : ℝ := ∑ ν : Fin 4, q ν * ε ν
  have hvar : ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = ∑ μ : Fin 4, q μ * (ε μ - μ_q) ^ 2 := by
    have hexp : ∀ μ : Fin 4,
        q μ * (ε μ - μ_q) ^ 2 = q μ * (ε μ) ^ 2 - 2 * μ_q * (q μ * ε μ) + μ_q ^ 2 * q μ := by
      intro μ; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
    change ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 =
      ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - 2 * μ_q * μ_q + μ_q ^ 2 * 1
    ring
  have hnn : 0 ≤ ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 := by
    rw [hvar]
    exact Finset.sum_nonneg fun μ _ => mul_nonneg (hq_nn μ) (sq_nonneg _)
  have hzero : (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = 0) ↔
      (∀ μ : Fin 4, 0 < q μ → ε μ = μ_q) := by
    rw [hvar, Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => mul_nonneg (hq_nn μ) (sq_nonneg _))]
    constructor
    · intro h μ hqpos
      have hm := h μ (Finset.mem_univ μ)
      rcases mul_eq_zero.mp hm with hq0 | hsq0
      · linarith
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro h μ _
      by_cases hq0 : q μ = 0
      · simp [hq0]
      · have hqpos : 0 < q μ := lt_of_le_of_ne (hq_nn μ) (Ne.symm hq0)
        rw [h μ hqpos]; ring
  refine ⟨hvar, hnn, hzero, fun ⟨h0, h1, h2, h3, hq0, hq1⟩ => ?_⟩
  have hs1 : ∑ μ : Fin 4, q μ * (ε μ) ^ 2 = q 0 := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  have hs2 : μ_q = q 0 := by
    change ∑ ν : Fin 4, q ν * ε ν = q 0
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  rw [hs1, hs2]
  have heq : 6 * (q 0 - (q 0) ^ 2) = 6 * q 0 * (1 - q 0) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1m : 0 < 1 - q 0 := by linarith
  positivity

end ONeillVarianceTheorem

section BlockingJacobianDirichlet

theorem straight_two_link_blocking_dirichlet_exact {ι : Type*} [Fintype ι]
    (gradCoarseNormSq gradAdNormSq : ι → ℝ)
    (hAd_iso : ∀ c : ι, gradAdNormSq c = gradCoarseNormSq c) :
    (∑ c : ι, (gradAdNormSq c + gradCoarseNormSq c)) = 2 * (∑ c : ι, gradCoarseNormSq c) ∧
    (∑ c : ι, gradCoarseNormSq c) = (1 / 2 : ℝ) * (∑ c : ι, (gradAdNormSq c + gradCoarseNormSq c)) := by
  have h1 : (∑ c : ι, (gradAdNormSq c + gradCoarseNormSq c)) =
      2 * (∑ c : ι, gradCoarseNormSq c) := by
    calc ∑ c : ι, (gradAdNormSq c + gradCoarseNormSq c)
        = ∑ c : ι, (2 * gradCoarseNormSq c) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hAd_iso c]; ring
      _ = 2 * ∑ c : ι, gradCoarseNormSq c := (Finset.mul_sum _ _ _).symm
  exact ⟨h1, by linarith⟩

theorem general_blocking_jacobian_dirichlet_bound
    {E_coarse E_fine lam_min θ_max : ℝ}
    (hlam : 0 < lam_min) (hEf : 0 ≤ E_fine)
    (hgram : lam_min * E_coarse ≤ E_fine)
    (hθ : 1 / lam_min ≤ θ_max) :
    E_coarse ≤ (1 / lam_min) * E_fine ∧ E_coarse ≤ θ_max * E_fine := by
  have h1 : E_coarse ≤ (1 / lam_min) * E_fine := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlam]
    linarith
  have h2 : E_coarse ≤ θ_max * E_fine :=
    h1.trans (mul_le_mul_of_nonneg_right hθ hEf)
  exact ⟨h1, h2⟩

end BlockingJacobianDirichlet

section SoftBlockSpinAndHybridBridge

theorem soft_block_spin_two_scale_poincare_step
    {varTot varFluct varCoarse E_fine E_coarse γ_fluct γ_coarse θ_soft : ℝ}
    (hγc : 0 < γ_coarse)
    (hvar : varTot = varFluct + varCoarse)
    (hfluct : varFluct ≤ (1 / γ_fluct) * E_fine)
    (hcoarse : varCoarse ≤ (1 / γ_coarse) * E_coarse)
    (hproj : E_coarse ≤ θ_soft * E_fine) :
    varTot ≤ (1 / γ_fluct + θ_soft / γ_coarse) * E_fine :=
  two_scale_conditional_poincare_step hγc hvar hfluct hcoarse hproj

theorem deturck_basin_multiscale_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_basin γ_min γ_basin a₀ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ_min) (hγb : 0 < γ_basin) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β_basin ≤ β k)
    (K : ℕ → ℕ) (C γ_fluct : ℕ → ℕ → ℝ)
    (hK_le : ∀ k, (K k : ℝ) ≤ (β k - β_basin) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k, C k j ≤ 1 / γ_fluct k j + 4 * C k (j + 1))
    (hfloor : ∀ k, ∀ j < K k, γ_min ≤ γ_fluct k j)
    (hbasin : ∀ k, C k (K k) ≤ 1 / γ_basin)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β k - β_basin) / (2 * κ * afBetaSlope g))))
    (hMass : ∀ k, Real.sqrt (1 / C k 0) ≤ m k) :
    let c₀ : ℝ := 1 / (4 * (1 / γ_basin + 1 / (3 * γ_min)))
    0 < Real.sqrt c₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt c₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  multiscale_langevin_to_continuum_gap g hScale hTransfer hκ hγ (one_div_pos.mpr hγb) ha₀
    hβ_ge K C γ_fluct hK_le hstep hfloor hbasin hC0_pos hTune hMass

theorem deturck_basin_shrinks_middle_window (g : Gauge)
    {κ β β_KP β_basin : ℝ}
    (hκ : 0 < κ) (hlift : β_KP < β_basin) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    0 < Δβ ∧
    (β - β_basin) / Δβ + (β_basin - β_KP) / Δβ = (β - β_KP) / Δβ ∧
    (β - β_basin) / Δβ < (β - β_KP) / Δβ := by
  dsimp only
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope
    have hca : (0 : ℝ) < g.ca := g.positive
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  have hΔ : 0 < Δβ := by positivity
  have hsave : 0 < (β_basin - β_KP) / Δβ := div_pos (by linarith) hΔ
  have hadd : (β - β_basin) / Δβ + (β_basin - β_KP) / Δβ = (β - β_KP) / Δβ := by
    rw [← add_div]; congr 1; ring
  exact ⟨hΔ, hadd, by linarith⟩

end SoftBlockSpinAndHybridBridge

end YMMassGap.ScaleAnomaly
