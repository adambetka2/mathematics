module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set

namespace PluralityStablest

theorem bellman_simplex_nogo {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Φ J S_simp : S → ℝ} {m₀ : S} {E : Set S}
    (hS_int : Integrable S_simp ν)
    (hJ_int : Integrable J ν)
    (hΦ_int : Integrable Φ ν)
    (hS_mart : ∫ x, S_simp x ∂ν = S_simp m₀)
    (hΦ_super : ∫ x, Φ x ∂ν ≤ Φ m₀)
    (hJ_le_Φ : ∀ᵐ x ∂ν, J x ≤ Φ x)
    (hS_le_J : ∀ᵐ x ∂ν, S_simp x ≤ J x)
    (hE_pos : 0 < ν E)
    (hE_strict : ∀ x ∈ E, S_simp x < J x) :
    S_simp m₀ < Φ m₀ := by
  have h1 : ∫ x, J x ∂ν ≤ ∫ x, Φ x ∂ν := integral_mono_ae hJ_int hΦ_int hJ_le_Φ

  have hdiff_nn : ∀ᵐ x ∂ν, 0 ≤ J x - S_simp x :=
    hS_le_J.mono fun x hx => sub_nonneg.mpr hx
  have hdiff_int : Integrable (fun x => J x - S_simp x) ν := hJ_int.sub hS_int
  have hdiff_pos : 0 < ∫ x, (J x - S_simp x) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    have hsub : E ⊆ Function.support (fun x => J x - S_simp x) := fun x hx =>
      ne_of_gt (sub_pos.mpr (hE_strict x hx))
    exact lt_of_lt_of_le hE_pos (measure_mono hsub)
  rw [integral_sub hJ_int hS_int] at hdiff_pos
  linarith

theorem no_sharp_bellman_supermartingale {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Φ J S_simp : S → ℝ} {m₀ : S} {E : Set S}
    (hS_int : Integrable S_simp ν)
    (hJ_int : Integrable J ν)
    (hΦ_int : Integrable Φ ν)
    (hS_mart : ∫ x, S_simp x ∂ν = S_simp m₀)
    (hΦ_super : ∫ x, Φ x ∂ν ≤ Φ m₀)
    (hJ_le_Φ : ∀ᵐ x ∂ν, J x ≤ Φ x)
    (hS_le_J : ∀ᵐ x ∂ν, S_simp x ≤ J x)
    (hE_pos : 0 < ν E)
    (hE_strict : ∀ x ∈ E, S_simp x < J x) :
    Φ m₀ ≠ S_simp m₀ :=
  ne_of_gt (bellman_simplex_nogo hS_int hJ_int hΦ_int hS_mart hΦ_super hJ_le_Φ hS_le_J hE_pos hE_strict)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem doob_ground_state_dirichlet_eq
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ)
      = -(1 / 2) * ∫ p : X × X,
          W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2 ∂(μ.prod μ) := by
  have hint_Wfh2 : Integrable (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) := by
    have heq : (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
        = (fun p : X × X => W p.2 p.1 * (h p.1 / h p.2) * f p.2 ^ 2) := by
      funext p; rw [hW_sym p.1 p.2]
    rw [heq]; exact hint_Wfh.swap

  have hpt : ∀ p : X × X,
      W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2
      = (W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
        + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
        - 2 * (W p.1 p.2 * (f p.1 * f p.2)) := by
    intro p
    have hx : h p.1 ≠ 0 := ne_of_gt (hh_pos p.1)
    have hy : h p.2 ≠ 0 := ne_of_gt (hh_pos p.2)
    field_simp [hx, hy]; ring
  simp_rw [hpt]
  have hint_add : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
      + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) := hint_Wfh.add hint_Wfh2
  rw [integral_sub hint_add (hint_Wff.const_mul 2),
      integral_add hint_Wfh hint_Wfh2, integral_const_mul]
  have hI1 : ∫ p : X × X, W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2 ∂(μ.prod μ)
      = ∫ x, κ x * f x ^ 2 ∂μ := by
    rw [integral_prod _ hint_Wfh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : h x ≠ 0 := ne_of_gt (hh_pos x)
    have hfact : (fun y => W x y * (h y / h x) * f x ^ 2)
        = (fun y => (W x y * h y) * (f x ^ 2 / h x)) := by funext y; field_simp [hx]
    rw [hfact, integral_mul_const, ← hκ_def x]
    field_simp [hx]
  have hI2 : ∫ p : X × X, W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2 ∂(μ.prod μ)
      = ∫ x, κ x * f x ^ 2 ∂μ := by
    rw [integral_prod_symm _ hint_Wfh2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hy : h y ≠ 0 := ne_of_gt (hh_pos y)
    have hfact : (fun x => W x y * (h x / h y) * f y ^ 2)
        = (fun x => (W y x * h x) * (f y ^ 2 / h y)) := by
      funext x; rw [hW_sym x y]; field_simp [hy]
    rw [hfact, integral_mul_const, ← hκ_def y]
    field_simp [hy]
  have hI3 : ∫ p : X × X, W p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ := by
    rw [integral_prod _ hint_Wff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hI1, hI2, hI3]
  ring

theorem doob_ground_state_dirichlet_nonpos
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ) ≤ 0 := by
  rw [doob_ground_state_dirichlet_eq hW_sym hh_pos hκ_def hint_Wff hint_Wfh]
  have hnn : 0 ≤ ∫ p : X × X,
      W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2 ∂(μ.prod μ) := by
    apply integral_nonneg
    intro p
    have h1 := hW_nn p.1 p.2
    have h2 := le_of_lt (hh_pos p.1)
    have h3 := le_of_lt (hh_pos p.2)
    have h4 := sq_nonneg (f p.1 / h p.1 - f p.2 / h p.2)
    positivity
  linarith

theorem jacobi_orthogonal_mode_nonpos
    {W_std : X → X → ℝ} {κ_ρ f : X → ℝ} {ρ : ℝ} {m : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hm : 1 ≤ m)
    (hW_sym : ∀ x y, W_std x y = W_std y x)
    (hW_nn : ∀ x y, 0 ≤ W_std x y)
    (hκ_trans : ∀ x, κ_ρ x = ρ * ∫ y, W_std x y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W_std p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wf2 : Integrable (fun p : X × X => W_std p.1 p.2 * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, (ρ ^ m * W_std x y) * f x * f y ∂μ) ∂μ) - (∫ x, κ_ρ x * f x ^ 2 ∂μ) ≤ 0 := by
  have hbase := doob_ground_state_dirichlet_nonpos (μ := μ) (W := fun x y => ρ ^ m * W_std x y)
    (h := fun _ => 1) (κ := fun x => ρ ^ m * ∫ y, W_std x y ∂μ) (f := f)
    (fun x y => by rw [hW_sym x y])
    (fun x y => mul_nonneg (pow_nonneg hρ0 m) (hW_nn x y))
    (fun _ => zero_lt_one)
    (fun x => by rw [mul_one]; simp only [mul_one, integral_const_mul])
    (by
      have heq : (fun p : X × X => (ρ ^ m * W_std p.1 p.2) * (f p.1 * f p.2))
          = (fun p : X × X => ρ ^ m * (W_std p.1 p.2 * (f p.1 * f p.2))) := by funext p; ring
      rw [heq]; exact hint_Wff.const_mul (ρ ^ m))
    (by
      have heq : (fun p : X × X => (ρ ^ m * W_std p.1 p.2) * (1 / 1) * f p.1 ^ 2)
          = (fun p : X × X => ρ ^ m * (W_std p.1 p.2 * f p.1 ^ 2)) := by funext p; ring
      rw [heq]; exact hint_Wf2.const_mul (ρ ^ m))
  have hpow : ρ ^ m ≤ ρ := by
    have h1 : ρ ^ m ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1 hm
    simpa only [pow_one] using h1
  have hκ_le : ∫ x, (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2 ∂μ ≤ ∫ x, κ_ρ x * f x ^ 2 ∂μ := by
    have hint1 : Integrable (fun x => (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2) μ := by
      have := (hint_Wf2.const_mul (ρ ^ m)).integral_prod_left
      have heq : (fun x => ∫ y, ρ ^ m * (W_std x y * f x ^ 2) ∂μ)
          = (fun x => (ρ ^ m * ∫ y, W_std x y ∂μ) * f x ^ 2) := by
        funext x; rw [integral_const_mul, integral_mul_const]; ring
      rwa [heq] at this
    have hint2 : Integrable (fun x => κ_ρ x * f x ^ 2) μ := by
      have := (hint_Wf2.const_mul ρ).integral_prod_left
      have heq : (fun x => ∫ y, ρ * (W_std x y * f x ^ 2) ∂μ)
          = (fun x => κ_ρ x * f x ^ 2) := by
        funext x; rw [integral_const_mul, integral_mul_const, hκ_trans x]; ring
      rwa [heq] at this
    refine integral_mono hint1 hint2 fun x => ?_
    rw [hκ_trans x]
    have hWint_nn : 0 ≤ ∫ y, W_std x y ∂μ := integral_nonneg fun y => hW_nn x y
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hWint_nn) (sq_nonneg _)
  linarith

theorem jacobi_q3_rotational_nonpos
    {W_rot : { r : ℝ // 0 < r } → { r : ℝ // 0 < r } → ℝ}
    {μ_rad : Measure { r : ℝ // 0 < r }} [SFinite μ_rad]
    {κ_ρ f : { r : ℝ // 0 < r } → ℝ}
    (hW_sym : ∀ r s, W_rot r s = W_rot s r)
    (hW_nn : ∀ r s, 0 ≤ W_rot r s)
    (hrot_mode : ∀ r, κ_ρ r * r.val = ∫ s, W_rot r s * s.val ∂μ_rad)
    (hint_Wff : Integrable (fun p : { r : ℝ // 0 < r } × { r : ℝ // 0 < r } =>
      W_rot p.1 p.2 * (f p.1 * f p.2)) (μ_rad.prod μ_rad))
    (hint_Wfr : Integrable (fun p : { r : ℝ // 0 < r } × { r : ℝ // 0 < r } =>
      W_rot p.1 p.2 * (p.2.val / p.1.val) * f p.1 ^ 2) (μ_rad.prod μ_rad)) :
    (∫ r, (∫ s, W_rot r s * f r * f s ∂μ_rad) ∂μ_rad) - (∫ r, κ_ρ r * f r ^ 2 ∂μ_rad) ≤ 0 :=
  doob_ground_state_dirichlet_nonpos hW_sym hW_nn (fun r => r.property) hrot_mode hint_Wff hint_Wfr

def rieszExcessIntegrand (u : ℝ) : ℝ :=
  (Real.sqrt (1 + (Real.pi / (3 * u)) ^ 2) - 1)
    + 2 * (Real.sqrt (1 + (Real.pi / (6 * u)) ^ 2) - 1)

private lemma sqrt_one_add_sub_one_le {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (1 + y) - 1 ≤ y / 2 := by
  have h1 : Real.sqrt (1 + y) ≤ 1 + y / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

lemma rieszExcessIntegrand_le {u : ℝ} (hu : 0 < u) :
    rieszExcessIntegrand u ≤ (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ) := by
  unfold rieszExcessIntegrand
  have h1 := sqrt_one_add_sub_one_le (sq_nonneg (Real.pi / (3 * u)))
  have h2 := sqrt_one_add_sub_one_le (sq_nonneg (Real.pi / (6 * u)))
  have hpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hu),
        Real.rpow_natCast, one_div]
  rw [hpow]
  have hid : (Real.pi / (3 * u)) ^ 2 / 2 + 2 * ((Real.pi / (6 * u)) ^ 2 / 2)
      = (Real.pi ^ 2 / 12) * (1 / u ^ 2) := by
    field_simp [ne_of_gt hu]; ring
  linarith

lemma rieszExcessIntegrand_nonneg (u : ℝ) : 0 ≤ rieszExcessIntegrand u := by
  unfold rieszExcessIntegrand
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Real.pi / (3 * u)) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.pi / (3 * u))])
  have h2 : (1 : ℝ) ≤ Real.sqrt (1 + (Real.pi / (6 * u)) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.pi / (6 * u))])
  linarith

theorem riesz_relaxation_nogo_perimeter :
    (∫ u in Set.Ioi (1 : ℝ), rieszExcessIntegrand u) ≤ Real.pi ^ 2 / 12 ∧
    Real.pi ^ 2 / 12 < 1 ∧
    (1 : ℝ) < Real.pi ^ 2 / 9 := by
  have hint_dom : IntegrableOn (fun u : ℝ => (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ)) (Set.Ioi 1) := by
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hmeas : AEStronglyMeasurable rieszExcessIntegrand (volume.restrict (Set.Ioi (1 : ℝ))) := by
    unfold rieszExcessIntegrand
    fun_prop
  have hint_f : IntegrableOn rieszExcessIntegrand (Set.Ioi 1) := by
    refine Integrable.mono' hint_dom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (rieszExcessIntegrand_nonneg u)]
    exact rieszExcessIntegrand_le (lt_trans zero_lt_one hu)
  have hle : (∫ u in Set.Ioi (1 : ℝ), rieszExcessIntegrand u)
      ≤ ∫ u in Set.Ioi (1 : ℝ), (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun u hu => ?_
    exact rieszExcessIntegrand_le (lt_trans zero_lt_one hu)
  have hval : (∫ u in Set.Ioi (1 : ℝ), (Real.pi ^ 2 / 12) * u ^ (-2 : ℝ)) = Real.pi ^ 2 / 12 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

end PluralityStablest
