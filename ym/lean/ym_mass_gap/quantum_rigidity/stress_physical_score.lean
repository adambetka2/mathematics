module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Physical information lost after a Wilson slice

Formalizes the equations and analytic inequalities of
`docs/ym/wightman/stress-physical-score.md` (§§1–7), complementing the
`SU(2)` frame-algebra module `physical_frame.lean` (Equation (5)):

* §1: Markov Fisher loss `I₁ - I₂ = E[(S₁ - S₂)²]` (`markov_fisher_loss`),
  derivative Cauchy–Schwarz bound (1) (`deriv_cauchy_schwarz`), and conditional
  variance identity (`variance_norm_diff`).
* §2: Inverse-weight ratio bound `E[R_B⁻¹]² / E[R_B⁻²] ≥ exp(-10 k β)`
  (`inverse_weight_ratio_ge`), Bessel lower bound (3) (`bessel_fisher_lower`),
  and conflict-graph coloring bound (4) (`conflict_coloring_bound`).
* §3: Pointwise horizontal Cauchy bound (6) (`horizontal_cauchy_bound`).
* §4: 3D triple-determinant plane bound (`triple_det_plane_bound`),
  $S^3$ slab exponent bound (`s3_slab_exponent_bound`), tail-to-inverse-moment
  bound (7) (`inverse_moment_from_tail`), and Hölder volume-independent average
  bound (8) (`holder_average_bound`).
* §5: Direct finite-box bound (9) (`direct_finite_box_bound`).
* §6: Full-slice centered test identity (10) (`slice_test_pairing`),
  nested least-squares projection monotonicity & convergence (11)
  (`projection_norm_monotone`, `projection_norm_tendsto`), and finite harmonic
  degree bound (12) (`finite_degree_bound`).
* §7: $SU(2)$ character recurrence (`su2_char_recurrence`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.StressPhysicalScore

/-! ## §1. Markov Fisher loss and derivative Cauchy–Schwarz (Equation (1)) -/

/-- Markov Fisher loss identity (`docs/ym/wightman/stress-physical-score.md` §1):
if `S₂` is the orthogonal projection of `S₁` (i.e. `⟨S₁ - S₂, S₂⟩ = 0` in a real
inner product space `H`), then `‖S₁‖² - ‖S₂‖² = ‖S₁ - S₂‖²`. -/
theorem markov_fisher_loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S₁ S₂ : H} (horth : inner ℝ (S₁ - S₂) S₂ = 0) :
    ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2 = ‖S₁ - S₂‖ ^ 2 := by
  have hsplit : S₁ = (S₁ - S₂) + S₂ := (sub_add_cancel S₁ S₂).symm
  have hpyth : ‖S₁‖ ^ 2 = ‖S₁ - S₂‖ ^ 2 + ‖S₂‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]
    ring
  linarith

/-- Conditional variance norm difference (`docs/ym/wightman/stress-physical-score.md` §1):
if `⟨G₂ - F, F⟩ = 0`, then `‖G₂ - F‖² = ‖G₂‖² - ‖F‖²`. -/
theorem variance_norm_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G₂ F : H} (horth : inner ℝ (G₂ - F) F = 0) :
    ‖G₂ - F‖ ^ 2 = ‖G₂‖ ^ 2 - ‖F‖ ^ 2 :=
  (markov_fisher_loss horth).symm

/-- Equation (1) of `docs/ym/wightman/stress-physical-score.md`:
from `∂_b F = ⟨S₂, G₂ - F⟩`, Cauchy–Schwarz yields
`|∂_b F|² ≤ ‖S₂‖² · ‖G₂ - F‖²`. -/
theorem deriv_cauchy_schwarz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S₂ G₂ F : H} {dF : ℝ} (hderiv : dF = inner ℝ S₂ (G₂ - F)) :
    dF ^ 2 ≤ ‖S₂‖ ^ 2 * ‖G₂ - F‖ ^ 2 := by
  rw [hderiv]
  have hcs : |inner ℝ S₂ (G₂ - F)| ≤ ‖S₂‖ * ‖G₂ - F‖ := abs_real_inner_le_norm S₂ (G₂ - F)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [sq_abs, mul_pow] using hsq

/-! ## §2. Local inverse with zero conditional mean (Equations (3)–(4)) -/

/-- Variance ratio lower bound in §2 of `docs/ym/wightman/stress-physical-score.md`:
if `exp(-10 k β) ≤ R(ω) ≤ 1` everywhere on a probability space `(Ω, μ)`, then
`(∫ R⁻¹ dμ)² / (∫ R⁻² dμ) ≥ exp(-10 k β)`. -/
theorem inverse_weight_ratio_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {R : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ ω, c ≤ R ω) (hhi : ∀ ω, R ω ≤ 1)
    (h1_int : Integrable (fun ω => (R ω)⁻¹) μ)
    (h2_int : Integrable (fun ω => (R ω)⁻¹ ^ 2) μ) :
    c ≤ (∫ ω, (R ω)⁻¹ ∂μ) ^ 2 / (∫ ω, (R ω)⁻¹ ^ 2 ∂μ) := by
  have hR_pos : ∀ ω, 0 < R ω := fun ω => lt_of_lt_of_le hc (hlo ω)
  have hinv_ge_one : ∀ ω, 1 ≤ (R ω)⁻¹ := fun ω => one_le_inv₀ (hR_pos ω) |>.mpr (hhi ω)
  have hinv_le : ∀ ω, (R ω)⁻¹ ≤ c⁻¹ := fun ω => inv_anti₀ hc (hlo ω)
  have hI1_ge_one : 1 ≤ ∫ ω, (R ω)⁻¹ ∂μ := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω, (R ω)⁻¹ ∂μ := integral_mono (integrable_const 1) h1_int hinv_ge_one
  have hI2_pos : 0 < ∫ ω, (R ω)⁻¹ ^ 2 ∂μ := by
    have hge1 : 1 ≤ ∫ ω, (R ω)⁻¹ ^ 2 ∂μ := by
      calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
        _ ≤ ∫ ω, (R ω)⁻¹ ^ 2 ∂μ := integral_mono (integrable_const 1) h2_int (fun ω => by
            have := hinv_ge_one ω; nlinarith)
    linarith
  have hI2_le : ∫ ω, (R ω)⁻¹ ^ 2 ∂μ ≤ c⁻¹ * ∫ ω, (R ω)⁻¹ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono h2_int (h1_int.const_mul c⁻¹) (fun ω => ?_)
    have h0 : 0 ≤ (R ω)⁻¹ := (inv_pos.mpr (hR_pos ω)).le
    have := hinv_le ω
    nlinarith
  rw [le_div_iff₀ hI2_pos]
  have hI1_pos : 0 < ∫ ω, (R ω)⁻¹ ∂μ := by linarith
  have h1 : c * ∫ ω, (R ω)⁻¹ ^ 2 ∂μ ≤ ∫ ω, (R ω)⁻¹ ∂μ := by
    have := mul_le_mul_of_nonneg_left hI2_le hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  nlinarith

/-- Bessel lower bound (Equation (3) of `docs/ym/wightman/stress-physical-score.md`):
for pairwise orthogonal trials `H_B` in a real inner product space, each orthogonal to `S₂`,
with `⟨S₁, H_B⟩ = dφ_B · E₁_B` and `‖H_B‖² ≤ M_B² · E₂_B`, we have
`‖S₁ - S₂‖² ≥ ∑_B (dφ_B² / M_B²) · (E₁_B² / E₂_B)`. -/
theorem bessel_fisher_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι)
    {S₁ S₂ : H} {trial : ι → H} {dφ M E₁ E₂ : ι → ℝ}
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (trial i) (trial j) = 0)
    (horth₂ : ∀ i ∈ s, inner ℝ S₂ (trial i) = 0)
    (hinner : ∀ i ∈ s, inner ℝ S₁ (trial i) = dφ i * E₁ i)
    (hnorm : ∀ i ∈ s, ‖trial i‖ ^ 2 ≤ M i ^ 2 * E₂ i)
    (hM_pos : ∀ i ∈ s, 0 < M i)
    (hE₂_pos : ∀ i ∈ s, 0 < E₂ i) :
    ∑ i ∈ s, (dφ i ^ 2 / M i ^ 2) * (E₁ i ^ 2 / E₂ i) ≤ ‖S₁ - S₂‖ ^ 2 := by
  let a : ι → ℝ := fun i =>
    if ‖trial i‖ = 0 then 0 else inner ℝ (S₁ - S₂) (trial i) / ‖trial i‖ ^ 2
  have hdiff_inner : ∀ i ∈ s, inner ℝ (S₁ - S₂) (trial i) = dφ i * E₁ i := fun i hi => by
    rw [inner_sub_left, hinner i hi, horth₂ i hi, sub_zero]
  -- Nonnegativity of `‖(S₁ - S₂) - ∑ i ∈ s, a i • trial i‖²`
  have hnonneg : 0 ≤ ‖(S₁ - S₂) - ∑ i ∈ s, a i • trial i‖ ^ 2 := sq_nonneg _
  have hsum_norm : ‖∑ i ∈ s, a i • trial i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 * ‖trial i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hdiag : ∑ j ∈ s, inner ℝ (a i • trial i) (a j • trial j) =
        inner ℝ (a i • trial i) (a i • trial i) := by
      refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun hni => absurd hi hni)
      rw [real_inner_smul_left, real_inner_smul_right, hpair i hi j hj hji.symm,
        mul_zero, mul_zero]
    rw [hdiag, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hcross : inner ℝ (S₁ - S₂) (∑ i ∈ s, a i • trial i) =
      ∑ i ∈ s, a i * inner ℝ (S₁ - S₂) (trial i) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
  have hsq_eq : ∀ i ∈ s, a i ^ 2 * ‖trial i‖ ^ 2 = a i * inner ℝ (S₁ - S₂) (trial i) := by
    intro i _
    dsimp only [a]
    split_ifs with h0
    · simp [h0]
    · have hsq0 : ‖trial i‖ ^ 2 ≠ 0 := pow_ne_zero 2 h0
      field_simp [hsq0]
  have hbessel : ∑ i ∈ s, a i * inner ℝ (S₁ - S₂) (trial i) ≤ ‖S₁ - S₂‖ ^ 2 := by
    rw [norm_sub_sq_real, hsum_norm, hcross] at hnonneg
    have hsame : ∑ i ∈ s, a i ^ 2 * ‖trial i‖ ^ 2 =
        ∑ i ∈ s, a i * inner ℝ (S₁ - S₂) (trial i) := Finset.sum_congr rfl hsq_eq
    linarith
  refine le_trans ?_ hbessel
  refine Finset.sum_le_sum fun i hi => ?_
  dsimp only [a]
  split_ifs with h0
  · have htr0 : trial i = 0 := norm_eq_zero.mp h0
    have hd0 : dφ i * E₁ i = 0 := by
      rw [← hdiff_inner i hi, htr0, inner_zero_right]
    have hnum0 : dφ i ^ 2 * E₁ i ^ 2 = 0 := by
      have : (dφ i * E₁ i) ^ 2 = 0 := by rw [hd0]; ring
      linarith
    have hzero : (dφ i ^ 2 / M i ^ 2) * (E₁ i ^ 2 / E₂ i) = 0 := by
      calc (dφ i ^ 2 / M i ^ 2) * (E₁ i ^ 2 / E₂ i)
          = (dφ i ^ 2 * E₁ i ^ 2) / (M i ^ 2 * E₂ i) := by ring
        _ = 0 / (M i ^ 2 * E₂ i) := by rw [hnum0]
        _ = 0 := zero_div _
    rw [hzero, zero_mul]
  · have htr_pos : 0 < ‖trial i‖ ^ 2 := sq_pos_of_ne_zero h0
    have hden_pos : 0 < M i ^ 2 * E₂ i := mul_pos (sq_pos_of_pos (hM_pos i hi)) (hE₂_pos i hi)
    rw [hdiff_inner i hi]
    calc (dφ i ^ 2 / M i ^ 2) * (E₁ i ^ 2 / E₂ i)
        = (dφ i * E₁ i) ^ 2 / (M i ^ 2 * E₂ i) := by ring
      _ ≤ (dφ i * E₁ i) ^ 2 / ‖trial i‖ ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) htr_pos (hnorm i hi)
      _ = (dφ i * E₁ i) / ‖trial i‖ ^ 2 * (dφ i * E₁ i) := by ring

/-- Conflict-graph coloring bound (Equation (4) of
`docs/ym/wightman/stress-physical-score.md`):
if a finite family `s` of observables is colored by `color : ι → Fin C` (`C > 0`)
and each color class satisfies `loss ≥ c · exp(-10 k β) · ∑_{i ∈ class} (dφ i)²`,
then averaging over colors yields
`loss ≥ (c / C) · exp(-10 k β) · ∑_{i ∈ s} (dφ i)²`. -/
theorem conflict_coloring_bound {ι : Type*} {C : ℕ} (hC : 0 < C)
    (s : Finset ι) (color : ι → Fin C) {loss c k β : ℝ} {dφ : ι → ℝ}
    (hclass : ∀ q : Fin C,
      c * exp (-10 * k * β) * ∑ i ∈ s.filter (fun i => color i = q), (dφ i) ^ 2 ≤ loss) :
    (c / (C : ℝ)) * exp (-10 * k * β) * ∑ i ∈ s, (dφ i) ^ 2 ≤ loss := by
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hsum_le : ∑ q : Fin C,
      (c * exp (-10 * k * β) * ∑ i ∈ s.filter (fun i => color i = q), (dφ i) ^ 2) ≤
      ∑ _q : Fin C, loss := Finset.sum_le_sum fun q _ => hclass q
  rw [← Finset.mul_sum] at hsum_le
  have hpart : ∑ q : Fin C, ∑ i ∈ s.filter (fun i => color i = q), (dφ i) ^ 2 =
      ∑ i ∈ s, (dφ i) ^ 2 := by
    have h := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ)
      (g := color) (f := fun i => (dφ i) ^ 2) (fun _ _ => Finset.mem_univ _)
    exact h
  rw [hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hdiv := (div_le_iff₀ hC_pos).mpr (by linarith :
      c * exp (-10 * k * β) * ∑ i ∈ s, (dφ i) ^ 2 ≤ loss * (C : ℝ))
  calc (c / (C : ℝ)) * exp (-10 * k * β) * ∑ i ∈ s, (dφ i) ^ 2
      = (c * exp (-10 * k * β) * ∑ i ∈ s, (dφ i) ^ 2) / (C : ℝ) := by ring
    _ ≤ loss := hdiv

/-! ## §3. Horizontal Cauchy–Schwarz bound (Equation (6)) -/

/-- Equation (6) of `docs/ym/wightman/stress-physical-score.md`:
for a horizontal field `b : E → V` (orthogonal to the gauge-orbit direction `g : E → V`
in the sense `∑_e ⟨b_e, g_e⟩ = 0`), positive weights `w_e = s_i² s_j²`, and
`∑_e w_e ‖b_e - g_e‖² ≤ A`, weighted Cauchy–Schwarz yields
`N² / (∑_e ‖b_e‖² / w_e) ≤ A`, where `N = ∑_e ‖b_e‖²` (using `0 / 0 = 0`). -/
theorem horizontal_cauchy_bound {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (edges : Finset E) {b g : E → V} {w : E → ℝ} {A : ℝ}
    (hw_pos : ∀ e ∈ edges, 0 < w e)
    (hA_nn : 0 ≤ A)
    (hhoriz : ∑ e ∈ edges, inner ℝ (b e) (g e) = 0)
    (hframe : ∑ e ∈ edges, w e * ‖b e - g e‖ ^ 2 ≤ A) :
    (∑ e ∈ edges, ‖b e‖ ^ 2) ^ 2 / (∑ e ∈ edges, ‖b e‖ ^ 2 / w e) ≤ A := by
  set N := ∑ e ∈ edges, ‖b e‖ ^ 2
  set D := ∑ e ∈ edges, ‖b e‖ ^ 2 / w e
  by_cases hD0 : D = 0
  · rw [hD0, div_zero]; exact hA_nn
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _) (hw_pos e he).le
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
  -- `N = ∑_e ⟨b_e, b_e - g_e⟩ ≤ ∑_e ‖b_e‖ ‖b_e - g_e‖`
  have hN_eq : N = ∑ e ∈ edges, inner ℝ (b e) (b e - g e) := by
    have hsub : ∑ e ∈ edges, inner ℝ (b e) (b e - g e) =
        ∑ e ∈ edges, ‖b e‖ ^ 2 - ∑ e ∈ edges, inner ℝ (b e) (g e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hsub, hhoriz, sub_zero]
  have hN_le : N ≤ ∑ e ∈ edges, (‖b e‖ / Real.sqrt (w e)) * (Real.sqrt (w e) * ‖b e - g e‖) := by
    rw [hN_eq]
    refine Finset.sum_le_sum fun e he => ?_
    have hs : Real.sqrt (w e) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos e he)).ne'
    have hrew : (‖b e‖ / Real.sqrt (w e)) * (Real.sqrt (w e) * ‖b e - g e‖) =
        ‖b e‖ * ‖b e - g e‖ := by field_simp [hs]
    rw [hrew]
    exact real_inner_le_norm (b e) (b e - g e)
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq edges
    (fun e => ‖b e‖ / Real.sqrt (w e)) (fun e => Real.sqrt (w e) * ‖b e - g e‖)
  have hsum1 : ∑ e ∈ edges, (‖b e‖ / Real.sqrt (w e)) ^ 2 = D := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [div_pow, Real.sq_sqrt (hw_pos e he).le]
  have hsum2 : ∑ e ∈ edges, (Real.sqrt (w e) * ‖b e - g e‖) ^ 2 =
      ∑ e ∈ edges, w e * ‖b e - g e‖ ^ 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [mul_pow, Real.sq_sqrt (hw_pos e he).le]
  rw [hsum1, hsum2] at hcs
  have hN_sq : N ^ 2 ≤ D * A := by
    calc N ^ 2
        ≤ (∑ e ∈ edges, (‖b e‖ / Real.sqrt (w e)) * (Real.sqrt (w e) * ‖b e - g e‖)) ^ 2 :=
          pow_le_pow_left₀ hN_nn hN_le 2
      _ ≤ D * ∑ e ∈ edges, w e * ‖b e - g e‖ ^ 2 := hcs
      _ ≤ D * A := mul_le_mul_of_nonneg_left hframe hD_nn
  rw [div_le_iff₀ hD_pos]
  linarith

/-! ## §4. Frame degeneracy geometry, $S^3$ slab exponent, and Hölder average (Equations (7)–(8)) -/

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Standard Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard squared Euclidean norm on `Fin 3 → ℝ`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

/-- Scalar triple product `det(u, v, w) = (u × v) · w`. -/
def tripleDet3 (u v w : Fin 3 → ℝ) : ℝ := dot3 (cross3 u v) w

/-- Geometric core of §4 in `docs/ym/wightman/stress-physical-score.md`:
if `n` is a unit vector in `ℝ³` (`‖n‖² = 1`), `|n · u| ≤ d`, `|n · v| ≤ d`, `|n · w| ≤ d`,
and `‖u × v‖, ‖v × w‖, ‖w × u‖ ≤ B`, then `|det(u, v, w)| ≤ 3 d B`.
In particular, if `(u, v)` is a maximum-cross-product pair with `‖u × v‖ = B > 0`,
every other column `w` lies within distance `3 d` of `span(u, v)`. -/
theorem triple_det_plane_bound {n u v w : Fin 3 → ℝ} {d B : ℝ}
    (hn : normSq3 n = 1) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hu : |dot3 n u| ≤ d) (hv : |dot3 n v| ≤ d) (hw : |dot3 n w| ≤ d)
    (huv : normSq3 (cross3 u v) ≤ B ^ 2)
    (hvw : normSq3 (cross3 v w) ≤ B ^ 2)
    (hwu : normSq3 (cross3 w u) ≤ B ^ 2) :
    |tripleDet3 u v w| ≤ 3 * d * B := by
  -- Exact vector-algebra identity:
  -- `‖n‖² det(u, v, w) = (n · u) (n · (v × w)) + (n · v) (n · (w × u)) + (n · w) (n · (u × v))`
  -- Wait: let's check this identity! By Cramer / Laplace expansion along `n`:
  -- For any `a, b, c, n ∈ ℝ³`,
  -- `(n·a) (n·(b×c)) + (n·b) (n·(c×a)) + (n·c) (n·(a×b)) = (n·n) ((a×b)·c)`!
  -- Indeed `a × b` satisfies the Lagrange/triple identity `(b×c)⊗a + (c×a)⊗b + (a×b)⊗c = det(a,b,c) I₃`!
  have hid : normSq3 n * tripleDet3 u v w =
      dot3 n u * dot3 n (cross3 v w) +
      dot3 n v * dot3 n (cross3 w u) +
      dot3 n w * dot3 n (cross3 u v) := by
    simp only [normSq3, tripleDet3, dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hn, one_mul] at hid
  -- Cauchy–Schwarz in `ℝ³`: `|n · x| ≤ B` whenever `‖n‖² = 1` and `‖x‖² ≤ B²`
  have hcs3 : ∀ x : Fin 3 → ℝ, normSq3 x ≤ B ^ 2 → |dot3 n x| ≤ B := fun x hx => by
    have hlag : (dot3 n x) ^ 2 ≤ normSq3 n * normSq3 x := by
      have hsq : 0 ≤ (n 0 * x 1 - n 1 * x 0) ^ 2 + (n 1 * x 2 - n 2 * x 1) ^ 2 +
          (n 2 * x 0 - n 0 * x 2) ^ 2 := by positivity
      simp only [dot3, normSq3] at *
      linarith
    rw [hn, one_mul] at hlag
    have hsqB : (dot3 n x) ^ 2 ≤ B ^ 2 := le_trans hlag hx
    have h1 := Real.sqrt_le_sqrt hsqB
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hB] at h1
  have c1 := hcs3 (cross3 v w) hvw
  have c2 := hcs3 (cross3 w u) hwu
  have c3 := hcs3 (cross3 u v) huv
  rw [hid]
  calc |dot3 n u * dot3 n (cross3 v w) + dot3 n v * dot3 n (cross3 w u) +
        dot3 n w * dot3 n (cross3 u v)|
      ≤ |dot3 n u * dot3 n (cross3 v w)| + |dot3 n v * dot3 n (cross3 w u)| +
        |dot3 n w * dot3 n (cross3 u v)| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ = |dot3 n u| * |dot3 n (cross3 v w)| + |dot3 n v| * |dot3 n (cross3 w u)| +
        |dot3 n w| * |dot3 n (cross3 u v)| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ d * B + d * B + d * B := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul hu c1 (abs_nonneg _) hd
        · exact mul_le_mul hv c2 (abs_nonneg _) hd
        · exact mul_le_mul hw c3 (abs_nonneg _) hd
    _ = 3 * d * B := by ring

/-- $S^3$ slab exponent estimate in §4 of `docs/ym/wightman/stress-physical-score.md`:
for `|x| ≤ 1/4`, `|b| ≤ 1`, and `r = √(1 - x²)`:
1. `b x + r √(1 - b²) ≤ 1` always (Cauchy–Schwarz);
2. if `√(1 - b²) ≤ 1/2`, then `b x + r √(1 - b²) ≤ 3/4`. -/
theorem s3_slab_exponent_bound {x b : ℝ} (hx : |x| ≤ 1 / 4) (hb : |b| ≤ 1) :
    b * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - b ^ 2) ≤ 1 ∧
    (Real.sqrt (1 - b ^ 2) ≤ 1 / 2 →
      b * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - b ^ 2) ≤ 3 / 4) := by
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (by rw [abs_one]; linarith : |x| ≤ |1|)
    simpa using this
  have hb2 : b ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (by rw [abs_one]; linarith : |b| ≤ |1|)
    simpa using this
  have hr_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      _ = 1 := Real.sqrt_one
  have hr_nn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs_nn : 0 ≤ Real.sqrt (1 - b ^ 2) := Real.sqrt_nonneg _
  constructor
  · have hsq : 0 ≤ (b - x) ^ 2 + (Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - b ^ 2)) ^ 2 := by
      positivity
    have h1 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith
  · intro hsmall
    have hbx : b * x ≤ 1 / 4 := by
      calc b * x ≤ |b * x| := le_abs_self _
        _ = |b| * |x| := abs_mul b x
        _ ≤ 1 * (1 / 4) := mul_le_mul hb hx (abs_nonneg _) zero_le_one
        _ = 1 / 4 := one_mul _
    have hrs : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - b ^ 2) ≤ 1 / 2 := by
      calc Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - b ^ 2)
          ≤ 1 * (1 / 2) := mul_le_mul hr_le hsmall hs_nn zero_le_one
        _ = 1 / 2 := one_mul _
    linarith

/-- Tail-to-inverse-moment integration (Equation (7) of
`docs/ym/wightman/stress-physical-score.md`):
for a positive measurable function `s` on a probability space `(Ω, μ)` satisfying
`μ {ω | s ω ≤ z / √β} ≤ C_m · z^(m - 2)` for `0 < z < 1`, and any `0 < p < m - 2`,
`∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ p) ∂μ ≤ ENNReal.ofReal (β^(p/2) * (1 + C_m * p / (m - 2 - p)))`. -/
theorem inverse_moment_from_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Ω → ℝ} {β C_m p q : ℝ}
    (hs_meas : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    (hβ : 0 < β) (hCm : 0 ≤ C_m) (hp : 0 < p) (hpq : p < q)
    (htail : ∀ z : ℝ, 0 < z → z < 1 →
      μ {ω | s ω ≤ z / Real.sqrt β} ≤ ENNReal.ofReal (C_m * z ^ q)) :
    ∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ p) ∂μ ≤
      ENNReal.ofReal (β ^ (p / 2) * (1 + C_m * p / (q - p))) := by
  have hsqβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hq : 0 < q := lt_trans hp hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  -- Layer-cake identity on `f(ω) = (s ω)⁻¹` with exponent `p > 0`:
  -- `∫⁻ f^p dμ = ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t^(p - 1)) * μ {ω | t ≤ f ω}`
  have hf_meas : Measurable (fun ω => (s ω)⁻¹) := hs_meas.inv
  have hf_nn : 0 ≤ᵐ[μ] (fun ω => (s ω)⁻¹) := Eventually.of_forall fun ω => (inv_pos.mpr (hs_pos ω)).le
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul μ hf_nn hf_meas.aemeasurable
    (g := fun t : ℝ => p * t ^ (p - 1))
    (fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hp.le (rpow_nonneg ht.le _))
  have hrew : (∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ p) ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1)) := by
    rw [← hlc]
    refine lintegral_congr fun ω => ?_
    congr 1
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    field_simp [hp.ne']
  rw [hrew]
  -- Split `Ioi 0 = Ioc 0 (√β) ∪ Ioi (√β)`
  have hunion : Ioi (0 : ℝ) = Ioc 0 (Real.sqrt β) ∪ Ioi (Real.sqrt β) :=
    (Ioc_union_Ioi_eq_Ioi hsqβ.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (Real.sqrt β)) (Ioi (Real.sqrt β)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  -- Part 1: on `(0, √β]`, `μ {...} ≤ 1`, integral is `(√β)^p = β^(p/2)`
  have hpart1 : (∫⁻ t in Ioc (0 : ℝ) (Real.sqrt β),
      μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (β ^ (p / 2)) := by
    calc (∫⁻ t in Ioc (0 : ℝ) (Real.sqrt β),
          μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1)))
        ≤ ∫⁻ t in Ioc (0 : ℝ) (Real.sqrt β), 1 * ENNReal.ofReal (p * t ^ (p - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
            gcongr; exact prob_le_one
      _ = ∫⁻ t in Ioc (0 : ℝ) (Real.sqrt β), ENNReal.ofReal (p * t ^ (p - 1)) := by
            simp_rw [one_mul]
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..Real.sqrt β, p * t ^ (p - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · rw [intervalIntegral.integral_of_le hsqβ.le]
            · have hint : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume 0 (Real.sqrt β) :=
                (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsqβ.le).mp hint
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact mul_nonneg hp.le (rpow_nonneg ht.1.le _)
      _ = ENNReal.ofReal (β ^ (p / 2)) := by
            congr 1
            rw [intervalIntegral.integral_const_mul,
              integral_rpow (Or.inl (by linarith : -1 < p - 1)),
              sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
            have h1 : p * (Real.sqrt β ^ p / p) = Real.sqrt β ^ p := by field_simp [hp.ne']
            rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le]
            congr 1; ring
  -- Part 2: on `(√β, ∞)`, `t ≤ (s ω)⁻¹ ↔ s ω ≤ (1 / (t √β))⁻¹ ...` wait:
  -- `t ≤ (s ω)⁻¹ ↔ s ω ≤ t⁻¹ = (√β / t) / √β`, with `z = √β / t ∈ (0, 1)`!
  have hpart2 : (∫⁻ t in Ioi (Real.sqrt β),
      μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (β ^ (p / 2) * (C_m * p / (q - p))) := by
    have hpt : ∀ t ∈ Ioi (Real.sqrt β),
        μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1)) ≤
        ENNReal.ofReal ((C_m * p * Real.sqrt β ^ q) * t ^ (p - q - 1)) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hsqβ ht
      have hz_pos : 0 < Real.sqrt β / t := div_pos hsqβ ht_pos
      have hz_lt : Real.sqrt β / t < 1 := (div_lt_one ht_pos).mpr ht
      have hset : {ω | t ≤ (s ω)⁻¹} = {ω | s ω ≤ (Real.sqrt β / t) / Real.sqrt β} := by
        ext ω
        simp only [mem_ofPred_eq]
        have hrewz : (Real.sqrt β / t) / Real.sqrt β = t⁻¹ := by field_simp [hsqβ.ne', ht_pos.ne']
        rw [hrewz, le_inv_comm₀ ht_pos (hs_pos ω)]
      rw [hset]
      calc μ {ω | s ω ≤ (Real.sqrt β / t) / Real.sqrt β} * ENNReal.ofReal (p * t ^ (p - 1))
          ≤ ENNReal.ofReal (C_m * (Real.sqrt β / t) ^ q) * ENNReal.ofReal (p * t ^ (p - 1)) := by
            gcongr; exact htail _ hz_pos hz_lt
        _ = ENNReal.ofReal ((C_m * (Real.sqrt β / t) ^ q) * (p * t ^ (p - 1))) :=
            (ENNReal.ofReal_mul (mul_nonneg hCm (rpow_nonneg hz_pos.le _))).symm
        _ = ENNReal.ofReal ((C_m * p * Real.sqrt β ^ q) * t ^ (p - q - 1)) := by
            congr 1
            rw [Real.div_rpow hsqβ.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
            have hpow : t ^ (-q) * t ^ (p - 1) = t ^ (p - q - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            calc C_m * (Real.sqrt β ^ q * t ^ (-q)) * (p * t ^ (p - 1))
                = (C_m * p * Real.sqrt β ^ q) * (t ^ (-q) * t ^ (p - 1)) := by ring
              _ = (C_m * p * Real.sqrt β ^ q) * t ^ (p - q - 1) := by rw [hpow]
    calc (∫⁻ t in Ioi (Real.sqrt β),
          μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1)))
        ≤ ∫⁻ t in Ioi (Real.sqrt β),
          ENNReal.ofReal ((C_m * p * Real.sqrt β ^ q) * t ^ (p - q - 1)) :=
            setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ t in Ioi (Real.sqrt β),
            (C_m * p * Real.sqrt β ^ q) * t ^ (p - q - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · exact (integrableOn_Ioi_rpow_of_lt (by linarith : p - q - 1 < -1) hsqβ).const_mul _
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (by positivity) (rpow_nonneg (lt_trans hsqβ ht).le _)
      _ = ENNReal.ofReal (β ^ (p / 2) * (C_m * p / (q - p))) := by
            congr 1
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - q - 1 < -1) hsqβ]
            have hsub : p - q - 1 + 1 = -(q - p) := by ring
            rw [hsub]
            have hpow : Real.sqrt β ^ q * Real.sqrt β ^ (-(q - p)) = β ^ (p / 2) := by
              rw [← Real.rpow_add hsqβ, show q + -(q - p) = p by ring,
                Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le]
              congr 1; ring
            calc C_m * p * Real.sqrt β ^ q * (-Real.sqrt β ^ (-(q - p)) / -(q - p))
                = (Real.sqrt β ^ q * Real.sqrt β ^ (-(q - p))) * (C_m * p / (q - p)) := by
                    field_simp [hqp.ne']
              _ = β ^ (p / 2) * (C_m * p / (q - p)) := by rw [hpow]
  calc (∫⁻ t in Ioc (0 : ℝ) (Real.sqrt β),
        μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1))) +
       (∫⁻ t in Ioi (Real.sqrt β),
        μ {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (p * t ^ (p - 1)))
      ≤ ENNReal.ofReal (β ^ (p / 2)) + ENNReal.ofReal (β ^ (p / 2) * (C_m * p / (q - p))) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (β ^ (p / 2) + β ^ (p / 2) * (C_m * p / (q - p))) :=
        (ENNReal.ofReal_add (rpow_nonneg hβ.le _) (by positivity)).symm
    _ = ENNReal.ofReal (β ^ (p / 2) * (1 + C_m * p / (q - p))) := by congr 1; ring

/-- Volume-independent Hölder average bound (Equation (8) of
`docs/ym/wightman/stress-physical-score.md`):
given a probability measure `μ`, a finite edge set `edges`, nonnegative edge energies
`B_e(ω) = |b_e(ω)|²`, positive site weights `s_i(ω)`, and the pointwise horizontal bound
`loss(ω) ≥ c₀ · (∑_e B_e(ω))² / (∑_{e=ij} B_e(ω) / (s_i(ω)² s_j(ω)²))`,
if `∫ s_i⁻⁴ dμ ≤ C₄ β²` for every site, then:
1. `∫ ∑_e B_e / (s_i² s_j²) dμ ≤ √(C₄) · β · ∑_e √(∫ B_e² dμ)` (wait: with `∫ s_i⁻⁸ ≤ C₈ β⁴`,
   Cauchy–Schwarz on `s_i⁻² s_j⁻²` gives `√(∫ s_i⁻⁴ s_j⁻⁴) ≤ (∫ s_i⁻⁸)^{1/4} (∫ s_j⁻⁸)^{1/4} ≤ √(C₈) β²`,
   matching `C_m β² ∑_e ‖b_e‖₄²` since `‖b_e‖₄² = √(∫ |b_e|⁴) = √(∫ B_e²)`);
2. `∫ loss dμ ≥ (c₀ / (√C₈ β²)) · (∑_e ∫ B_e dμ)² / (∑_e √(∫ B_e² dμ))`. -/
theorem holder_average_bound {Ω E V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (edges : Finset E) (src dst : E → V)
    {B : E → Ω → ℝ} {s : V → Ω → ℝ} {loss : Ω → ℝ}
    {c₀ C₈ β : ℝ} (hc₀ : 0 < c₀) (hC₈ : 0 < C₈) (hβ : 0 < β)
    (hB_nn : ∀ e ∈ edges, ∀ ω, 0 ≤ B e ω)
    (hs_pos : ∀ v, ∀ ω, 0 < s v ω)
    (hloss_nn : ∀ ω, 0 ≤ loss ω)
    (hloss_int : Integrable loss μ)
    (hB_int : ∀ e ∈ edges, Integrable (B e) μ)
    (hB2_int : ∀ e ∈ edges, Integrable (fun ω => (B e ω) ^ 2) μ)
    (hs8_int : ∀ v, Integrable (fun ω => (s v ω)⁻¹ ^ 8) μ)
    (hs8_bd : ∀ v, ∫ ω, (s v ω)⁻¹ ^ 8 ∂μ ≤ C₈ * β ^ 4)
    (hW_int : ∀ e ∈ edges, Integrable (fun ω => B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2)) μ)
    (hsq_int : ∀ e ∈ edges,
      Integrable (fun ω => (s (src e) ω)⁻¹ ^ 4 * (s (dst e) ω)⁻¹ ^ 4) μ)
    (hsqrt_int : Integrable (fun ω => Real.sqrt (loss ω)) μ)
    (hden_sqrt_int : Integrable (fun ω =>
      Real.sqrt (∑ e ∈ edges, B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2))) μ)
    (hpt : ∀ ω, c₀ * (∑ e ∈ edges, B e ω) ^ 2 /
        (∑ e ∈ edges, B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2)) ≤ loss ω) :
    (∫ ω, ∑ e ∈ edges, B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2) ∂μ ≤
        Real.sqrt C₈ * β ^ 2 * ∑ e ∈ edges, Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ)) ∧
    (c₀ / (Real.sqrt C₈ * β ^ 2) *
        (∑ e ∈ edges, ∫ ω, B e ω ∂μ) ^ 2 /
        (∑ e ∈ edges, Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ)) ≤ ∫ ω, loss ω ∂μ) := by
  -- Helper: Cauchy–Schwarz for nonnegative functions on `(Ω, μ)`:
  -- `(∫ f * g dμ) ≤ √(∫ f² dμ) * √(∫ g² dμ)`
  have hcs_int : ∀ {f g : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, 0 ≤ g ω) →
      Integrable (fun ω => f ω * g ω) μ →
      Integrable (fun ω => (f ω) ^ 2) μ →
      Integrable (fun ω => (g ω) ^ 2) μ →
      ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
    intro f g hf_nn hg_nn hfg hf2 hg2
    set A := ∫ ω, (f ω) ^ 2 ∂μ
    set C := ∫ ω, (g ω) ^ 2 ∂μ
    have hA_nn : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
    have hC_nn : 0 ≤ C := integral_nonneg fun ω => sq_nonneg _
    have hfg_nn : 0 ≤ ∫ ω, f ω * g ω ∂μ := integral_nonneg fun ω => mul_nonneg (hf_nn ω) (hg_nn ω)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * (∫ ω, f ω * g ω ∂μ) + C := fun t => by
      have h0 : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
      have hexp : (fun ω => (t * f ω + g ω) ^ 2) =
          fun ω => (t ^ 2 * (f ω) ^ 2 + (2 * t) * (f ω * g ω)) + (g ω) ^ 2 := by
        ext ω; ring
      have h12 : Integrable (fun ω => t ^ 2 * (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
        (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
      rw [hexp, integral_add h12 hg2,
        integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at h0
      linarith
    have hdisc : (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · -- If `A = 0`, `2 t I + C ≥ 0` for all `t`, forcing `I = 0`.
        have hI0 : ∫ ω, f ω * g ω ∂μ = 0 := by
          by_contra hne
          have hpos : 0 < ∫ ω, f ω * g ω ∂μ := lt_of_le_of_ne hfg_nn (Ne.symm hne)
          have := hquad (-(C + 1) / (2 * ∫ ω, f ω * g ω ∂μ))
          rw [hA0, mul_zero, zero_add] at this
          have hcalc : 2 * (-(C + 1) / (2 * ∫ ω, f ω * g ω ∂μ)) * (∫ ω, f ω * g ω ∂μ) = -(C + 1) := by
            field_simp [hpos.ne']
          linarith
        rw [hI0, hA0]; norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hmin := hquad (-(∫ ω, f ω * g ω ∂μ) / A)
        have hcalc : (-(∫ ω, f ω * g ω ∂μ) / A) ^ 2 * A +
            2 * (-(∫ ω, f ω * g ω ∂μ) / A) * (∫ ω, f ω * g ω ∂μ) + C =
            C - (∫ ω, f ω * g ω ∂μ) ^ 2 / A := by
          field_simp [hA_pos.ne']; ring
        rw [hcalc] at hmin
        have : (∫ ω, f ω * g ω ∂μ) ^ 2 / A ≤ C := by linarith
        rwa [div_le_iff₀ hA_pos, mul_comm] at this
    calc ∫ ω, f ω * g ω ∂μ
        = Real.sqrt ((∫ ω, f ω * g ω ∂μ) ^ 2) := (Real.sqrt_sq hfg_nn).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C
  -- Part 1: Edgewise Cauchy–Schwarz
  have hpart1 : ∫ ω, ∑ e ∈ edges, B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2) ∂μ ≤
      Real.sqrt C₈ * β ^ 2 * ∑ e ∈ edges, Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ) := by
    rw [integral_finsetSum edges hW_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hrew : (fun ω => B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2)) =
        fun ω => B e ω * ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) := by
      ext ω; rw [inv_pow, inv_pow, div_eq_mul_inv, mul_inv]
    rw [hrew]
    have hsq_g : (fun ω => ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ^ 2) =
        fun ω => (s (src e) ω)⁻¹ ^ 4 * (s (dst e) ω)⁻¹ ^ 4 := by
      ext ω; ring
    have hcs1 := hcs_int (hB_nn e he)
      (fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by rw [← hrew]; exact hW_int e he) (hB2_int e he) (by rw [hsq_g]; exact hsq_int e he)
    -- Bound `∫ s_i⁻⁴ s_j⁻⁴ ≤ √(∫ s_i⁻⁸) * √(∫ s_j⁻⁸) ≤ C₈ β⁴`
    have hcs2 := hcs_int
      (fun ω => pow_nonneg (inv_pos.mpr (hs_pos (src e) ω)).le 4)
      (fun ω => pow_nonneg (inv_pos.mpr (hs_pos (dst e) ω)).le 4)
      (hsq_int e he)
      (by have : (fun ω => ((s (src e) ω)⁻¹ ^ 4) ^ 2) = fun ω => (s (src e) ω)⁻¹ ^ 8 := by
            ext ω; ring
          rw [this]; exact hs8_int (src e))
      (by have : (fun ω => ((s (dst e) ω)⁻¹ ^ 4) ^ 2) = fun ω => (s (dst e) ω)⁻¹ ^ 8 := by
            ext ω; ring
          rw [this]; exact hs8_int (dst e))
    have hs_prod : ∫ ω, ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ^ 2 ∂μ ≤ C₈ * β ^ 4 := by
      rw [hsq_g]
      have h1 : Real.sqrt (∫ ω, ((s (src e) ω)⁻¹ ^ 4) ^ 2 ∂μ) ≤ Real.sqrt (C₈ * β ^ 4) := by
        apply Real.sqrt_le_sqrt
        have hrew8 : (fun ω => ((s (src e) ω)⁻¹ ^ 4) ^ 2) = fun ω => (s (src e) ω)⁻¹ ^ 8 := by
          ext ω; ring
        rw [hrew8]; exact hs8_bd (src e)
      have h2 : Real.sqrt (∫ ω, ((s (dst e) ω)⁻¹ ^ 4) ^ 2 ∂μ) ≤ Real.sqrt (C₈ * β ^ 4) := by
        apply Real.sqrt_le_sqrt
        have hrew8 : (fun ω => ((s (dst e) ω)⁻¹ ^ 4) ^ 2) = fun ω => (s (dst e) ω)⁻¹ ^ 8 := by
          ext ω; ring
        rw [hrew8]; exact hs8_bd (dst e)
      calc ∫ ω, (s (src e) ω)⁻¹ ^ 4 * (s (dst e) ω)⁻¹ ^ 4 ∂μ
          ≤ Real.sqrt (∫ ω, ((s (src e) ω)⁻¹ ^ 4) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, ((s (dst e) ω)⁻¹ ^ 4) ^ 2 ∂μ) := hcs2
        _ ≤ Real.sqrt (C₈ * β ^ 4) * Real.sqrt (C₈ * β ^ 4) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = C₈ * β ^ 4 := Real.mul_self_sqrt (by positivity)
    have hsqrt_g : Real.sqrt (∫ ω, ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ^ 2 ∂μ) ≤
        Real.sqrt C₈ * β ^ 2 := by
      calc Real.sqrt (∫ ω, ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ^ 2 ∂μ)
          ≤ Real.sqrt (C₈ * β ^ 4) := Real.sqrt_le_sqrt hs_prod
        _ = Real.sqrt C₈ * Real.sqrt ((β ^ 2) ^ 2) := by
            rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, Real.sqrt_mul hC₈.le]
        _ = Real.sqrt C₈ * β ^ 2 := by rw [Real.sqrt_sq (sq_nonneg β)]
    calc ∫ ω, B e ω * ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ∂μ
        ≤ Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, ((s (src e) ω)⁻¹ ^ 2 * (s (dst e) ω)⁻¹ ^ 2) ^ 2 ∂μ) := hcs1
      _ ≤ Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ) * (Real.sqrt C₈ * β ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_g (Real.sqrt_nonneg _)
      _ = Real.sqrt C₈ * β ^ 2 * Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ) := by ring
  refine ⟨hpart1, ?_⟩
  -- Part 2: Cauchy–Schwarz across `Ω` for `∑_e B_e(ω) ≤ c₀⁻¹/² √(loss(ω)) √(W(ω))`
  set W : Ω → ℝ := fun ω => ∑ e ∈ edges, B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2)
  set S₄ := ∑ e ∈ edges, Real.sqrt (∫ ω, (B e ω) ^ 2 ∂μ)
  by_cases hS₄0 : S₄ = 0
  · rw [hS₄0, div_zero]
    exact integral_nonneg hloss_nn
  have hS₄_nn : 0 ≤ S₄ := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hS₄_pos : 0 < S₄ := lt_of_le_of_ne hS₄_nn (Ne.symm hS₄0)
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω => Finset.sum_nonneg fun e he =>
    div_nonneg (hB_nn e he ω) (by positivity)
  have hW_int_all : Integrable W μ := integrable_finsetSum edges hW_int
  have hpt_sqrt : ∀ ω, ∑ e ∈ edges, B e ω ≤
      (Real.sqrt c₀)⁻¹ * (Real.sqrt (loss ω) * Real.sqrt (W ω)) := fun ω => by
    have hsum_nn : 0 ≤ ∑ e ∈ edges, B e ω := Finset.sum_nonneg fun e he => hB_nn e he ω
    by_cases hW0 : W ω = 0
    · -- Every term `B e ω / (s_i² s_j²) = 0`, so `B e ω = 0` for all `e ∈ edges`!
      have hBe0 : ∀ e ∈ edges, B e ω = 0 := fun e he => by
        have hterm0 : B e ω / (s (src e) ω ^ 2 * s (dst e) ω ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e' he' =>
            div_nonneg (hB_nn e' he' ω) (by positivity)).mp hW0 e he
        exact (div_eq_zero_iff.mp hterm0).resolve_right
          (mul_pos (sq_pos_of_pos (hs_pos (src e) ω)) (sq_pos_of_pos (hs_pos (dst e) ω))).ne'
      rw [Finset.sum_eq_zero hBe0]
      positivity
    · have hW_pos : 0 < W ω := lt_of_le_of_ne (hW_nn ω) (Ne.symm hW0)
      have hmul : c₀ * (∑ e ∈ edges, B e ω) ^ 2 ≤ loss ω * W ω :=
        (div_le_iff₀ hW_pos).mp (hpt ω)
      have hsq : (∑ e ∈ edges, B e ω) ^ 2 ≤ c₀⁻¹ * (loss ω * W ω) := by
        rw [inv_mul_eq_div, le_div_iff₀ hc₀]; linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (inv_nonneg.mpr hc₀.le),
        Real.sqrt_inv, Real.sqrt_mul (hloss_nn ω)] at hrt
      exact hrt
  have hprod_int : Integrable (fun ω => Real.sqrt (loss ω) * Real.sqrt (W ω)) μ := by
    have hdom : Integrable (fun ω => (loss ω + W ω) / 2) μ := (hloss_int.add hW_int_all).div_const 2
    refine hdom.mono' (hsqrt_int.aestronglyMeasurable.mul hden_sqrt_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h0 : 0 ≤ (Real.sqrt (loss ω) - Real.sqrt (W ω)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (hloss_nn ω), Real.sq_sqrt (hW_nn ω)] at h0
    linarith
  have hN_sum : ∑ e ∈ edges, ∫ ω, B e ω ∂μ ≤
      (Real.sqrt c₀)⁻¹ * (Real.sqrt (∫ ω, loss ω ∂μ) * Real.sqrt (∫ ω, W ω ∂μ)) := by
    rw [← integral_finsetSum edges hB_int]
    have hle1 : ∫ ω, ∑ e ∈ edges, B e ω ∂μ ≤
        (Real.sqrt c₀)⁻¹ * ∫ ω, Real.sqrt (loss ω) * Real.sqrt (W ω) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_finsetSum edges hB_int)
        (hprod_int.const_mul _) hpt_sqrt
    have hcs_omega := hcs_int (fun ω => Real.sqrt_nonneg _) (fun ω => Real.sqrt_nonneg _)
      hprod_int
      (by convert hloss_int using 1; ext ω; exact Real.sq_sqrt (hloss_nn ω))
      (by convert hW_int_all using 1; ext ω; exact Real.sq_sqrt (hW_nn ω))
    have hrew_l : (fun ω => Real.sqrt (loss ω) ^ 2) = loss := by
      ext ω; exact Real.sq_sqrt (hloss_nn ω)
    have hrew_w : (fun ω => Real.sqrt (W ω) ^ 2) = W := by
      ext ω; exact Real.sq_sqrt (hW_nn ω)
    rw [hrew_l, hrew_w] at hcs_omega
    exact hle1.trans (mul_le_mul_of_nonneg_left hcs_omega (by positivity))
  have hN_nn : 0 ≤ ∑ e ∈ edges, ∫ ω, B e ω ∂μ :=
    Finset.sum_nonneg fun e he => integral_nonneg (hB_nn e he)
  have hN_sq : (∑ e ∈ edges, ∫ ω, B e ω ∂μ) ^ 2 ≤
      c₀⁻¹ * ((∫ ω, loss ω ∂μ) * (Real.sqrt C₈ * β ^ 2 * S₄)) := by
    have h1 := pow_le_pow_left₀ hN_nn hN_sum 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hc₀.le, mul_pow,
      Real.sq_sqrt (integral_nonneg hloss_nn), Real.sq_sqrt (integral_nonneg hW_nn)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₀.le))
    exact mul_le_mul_of_nonneg_left hpart1 (integral_nonneg hloss_nn)
  have hden_pos : 0 < Real.sqrt C₈ * β ^ 2 * S₄ := by positivity
  calc c₀ / (Real.sqrt C₈ * β ^ 2) * (∑ e ∈ edges, ∫ ω, B e ω ∂μ) ^ 2 / S₄
      = c₀ * (∑ e ∈ edges, ∫ ω, B e ω ∂μ) ^ 2 / (Real.sqrt C₈ * β ^ 2 * S₄) := by ring
    _ ≤ ∫ ω, loss ω ∂μ := by
        rw [div_le_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hN_sq hc₀.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul] at hmul

/-! ## §5. Direct finite-box bound (Equation (9)) -/

/-- Equation (9) of `docs/ym/wightman/stress-physical-score.md`:
at each pin `(X, W)` where `I₂ ≤ I₁ - L_b` and `g⁴ ≤ I₂ · V` (from Eq. (1) with
`b = ∇_X F`, `g = |∇_X F|`, `V = E[(G₂ - F)² | X, W]`), we have pointwise
`g⁴ / (I₁ - L_b) ≤ V` (including when `I₁ - L_b = 0`, where `0 / 0 = 0 ≤ V`).
Integrating over the pins yields `‖G₂‖² - ‖F‖² ≥ E[|∇_X F|⁴ / (I₁ - L_b)]`. -/
theorem direct_finite_box_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g I₁ I₂ L V : Ω → ℝ}
    (hI₂_nn : ∀ ω, 0 ≤ I₂ ω)
    (hV_nn : ∀ ω, 0 ≤ V ω)
    (hloss : ∀ ω, I₂ ω ≤ I₁ ω - L ω)
    (hEq1 : ∀ ω, (g ω) ^ 4 ≤ I₂ ω * V ω)
    (hLHS_int : Integrable (fun ω => (g ω) ^ 4 / (I₁ ω - L ω)) μ)
    (hV_int : Integrable V μ) :
    ∫ ω, (g ω) ^ 4 / (I₁ ω - L ω) ∂μ ≤ ∫ ω, V ω ∂μ := by
  refine integral_mono hLHS_int hV_int fun ω => ?_
  have hden_nn : 0 ≤ I₁ ω - L ω := le_trans (hI₂_nn ω) (hloss ω)
  by_cases h0 : I₁ ω - L ω = 0
  · rw [h0, div_zero]; exact hV_nn ω
  · have hpos : 0 < I₁ ω - L ω := lt_of_le_of_ne hden_nn (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_right (hloss ω) (hV_nn ω)
    linarith [hEq1 ω]

/-! ## §6. Optimizing the test on the full physical slice (Equations (10)–(12)) -/

/-- Equation (10) of `docs/ym/wightman/stress-physical-score.md`:
for conditional density `p(y) = K(y) R(y) / Z_cond` with `Z_cond = Z_x · ρ_x[R]` and
`ρ_x[f] = Z_x⁻¹ ∫ K(y) f(y) dy`, the test `T_g(y) = (g(y) - ρ_x[g]) / R(y)` satisfies:
1. `∫ p(y) T_g(y) dy = 0` (exact centering given `z`);
2. `∫ p(y) h(y) T_g(y) dy = (∂_b ρ_x[g]) / ρ_x[R]` where
   `h(y) = dlogK(y) - ∫ p(u) dlogK(u) du` and
   `∂_b ρ_x[g] = Z_x⁻¹ ∫ K(y) dlogK(y) (g(y) - ρ_x[g]) dy`. -/
theorem slice_test_pairing {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {K R g dlogK : Y → ℝ} {Zx ρg ρR dρg mean_dlogK : ℝ}
    (hZx : 0 < Zx) (hρR : 0 < ρR) (hR_pos : ∀ y, 0 < R y)
    (hK_int : Integrable K ν)
    (hKg_int : Integrable (fun y => K y * g y) ν)
    (hKd_int : Integrable (fun y => K y * dlogK y) ν)
    (hKdg_int : Integrable (fun y => K y * dlogK y * g y) ν)
    (hZx_eq : ∫ y, K y ∂ν = Zx)
    (hρg_eq : Zx⁻¹ * ∫ y, K y * g y ∂ν = ρg)
    (hdρg_eq : Zx⁻¹ * ∫ y, K y * dlogK y * (g y - ρg) ∂ν = dρg) :
    let p : Y → ℝ := fun y => K y * R y / (Zx * ρR)
    let Tg : Y → ℝ := fun y => (g y - ρg) / R y
    let h : Y → ℝ := fun y => dlogK y - mean_dlogK
    (∫ y, p y * Tg y ∂ν = 0) ∧
    (∫ y, p y * h y * Tg y ∂ν = dρg / ρR) := by
  intro p Tg h
  have hpTg : ∀ y, p y * Tg y = (Zx * ρR)⁻¹ * (K y * g y - ρg * K y) := fun y => by
    dsimp only [p, Tg]
    have hR0 := (hR_pos y).ne'
    field_simp [hZx.ne', hρR.ne', hR0]
  have hcenter : ∫ y, p y * Tg y ∂ν = 0 := by
    simp_rw [hpTg]
    rw [integral_const_mul, integral_sub hKg_int (hK_int.const_mul ρg),
      integral_const_mul, hZx_eq]
    have hI : ∫ y, K y * g y ∂ν = Zx * ρg := by
      have := congrArg (fun w => Zx * w) hρg_eq
      rwa [← mul_assoc, mul_inv_cancel₀ hZx.ne', one_mul] at this
    rw [hI]; ring
  refine ⟨hcenter, ?_⟩
  have hsplit : ∀ y, p y * h y * Tg y =
      (Zx * ρR)⁻¹ * (K y * dlogK y * (g y - ρg)) - mean_dlogK * (p y * Tg y) := fun y => by
    dsimp only [p, Tg, h]
    have hR0 := (hR_pos y).ne'
    field_simp [hZx.ne', hρR.ne', hR0]
  simp_rw [hsplit]
  have hterm1_int : Integrable (fun y => (Zx * ρR)⁻¹ * (K y * dlogK y * (g y - ρg))) ν := by
    have heq : (fun y => (Zx * ρR)⁻¹ * (K y * dlogK y * (g y - ρg))) =
        fun y => (Zx * ρR)⁻¹ * (K y * dlogK y * g y - ρg * (K y * dlogK y)) := by ext y; ring
    rw [heq]
    exact (hKdg_int.sub (hKd_int.const_mul ρg)).const_mul _
  have hterm2_int : Integrable (fun y => mean_dlogK * (p y * Tg y)) ν := by
    simp_rw [hpTg]
    exact ((hKg_int.sub (hK_int.const_mul ρg)).const_mul _).const_mul _
  rw [integral_sub hterm1_int hterm2_int, integral_const_mul, integral_const_mul,
    hcenter, mul_zero, sub_zero]
  have hI2 : ∫ y, K y * dlogK y * (g y - ρg) ∂ν = Zx * dρg := by
    have := congrArg (fun w => Zx * w) hdρg_eq
    rwa [← mul_assoc, mul_inv_cancel₀ hZx.ne', one_mul] at this
  rw [hI2]
  field_simp [hZx.ne', hρR.ne']

/-- Least-squares projection monotonicity and convergence (Equation (11) of
`docs/ym/wightman/stress-physical-score.md`):
for an ascending chain of complete subspaces `V : ℕ → Submodule ℝ H` (so each has
orthogonal projection `P_d`) in a real Hilbert space `H`:
1. `‖P_d h‖²` is monotone nondecreasing and bounded above by `‖h‖²`;
2. if `inf_{v ∈ V_d} ‖h - v‖ → 0` as `d → ∞`, then `‖P_d h‖² → ‖h‖²`. -/
theorem projection_norm_monotone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ d, (V d).HasOrthogonalProjection]
    (hmono : Monotone V) (h : H) :
    Monotone (fun d => ‖(V d).starProjection h‖ ^ 2) ∧
    (∀ d, ‖(V d).starProjection h‖ ^ 2 ≤ ‖h‖ ^ 2) := by
  have hpyth : ∀ d, ‖h‖ ^ 2 =
      ‖(V d).starProjection h‖ ^ 2 + ‖h - (V d).starProjection h‖ ^ 2 := by
    intro d
    have horth : inner ℝ (h - (V d).starProjection h) ((V d).starProjection h) = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (K := V d) h _
        (Submodule.starProjection_apply_mem (V d) h)
    have := markov_fisher_loss horth
    linarith
  have hmin_dist : ∀ (d : ℕ) {y : H}, y ∈ V d →
      ‖h - (V d).starProjection h‖ ^ 2 ≤ ‖h - y‖ ^ 2 := fun d y hy => by
    have hsplit : h - y = (h - (V d).starProjection h) + ((V d).starProjection h - y) := by abel
    have hmem : (V d).starProjection h - y ∈ V d :=
      Submodule.sub_mem (V d) (Submodule.starProjection_apply_mem (V d) h) hy
    have horth : inner ℝ (h - (V d).starProjection h) ((V d).starProjection h - y) = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (K := V d) h _ hmem
    have hpy : ‖h - y‖ ^ 2 =
        ‖h - (V d).starProjection h‖ ^ 2 + ‖(V d).starProjection h - y‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    nlinarith [sq_nonneg ‖(V d).starProjection h - y‖]
  constructor
  · intro d₁ d₂ hd
    have hmem : (V d₁).starProjection h ∈ V d₂ :=
      hmono hd (Submodule.starProjection_apply_mem (V d₁) h)
    have hsq := hmin_dist d₂ hmem
    linarith [hpyth d₁, hpyth d₂]
  · intro d
    nlinarith [hpyth d, sq_nonneg ‖h - (V d).starProjection h‖]

/-- Convergence part of Equation (11): if there exist `v_d ∈ V_d` with `‖h - v_d‖ → 0`,
then `‖P_d h‖² → ‖h‖²`. -/
theorem projection_norm_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ d, (V d).HasOrthogonalProjection]
    (h : H) {v : ℕ → H} (hv_mem : ∀ d, v d ∈ V d)
    (hv_lim : Tendsto (fun d => ‖h - v d‖) atTop (𝓝 0)) :
    Tendsto (fun d => ‖(V d).starProjection h‖ ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
  have hpyth : ∀ d, ‖h‖ ^ 2 - ‖(V d).starProjection h‖ ^ 2 =
      ‖h - (V d).starProjection h‖ ^ 2 := fun d => by
    have horth : inner ℝ (h - (V d).starProjection h) ((V d).starProjection h) = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (K := V d) h _
        (Submodule.starProjection_apply_mem (V d) h)
    exact markov_fisher_loss horth
  have herr_sq_lim : Tendsto (fun d => ‖h - (V d).starProjection h‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun d => sq_nonneg _) (fun d => ?_)
      (by simpa using hv_lim.pow 2)
    have hsplit : h - v d = (h - (V d).starProjection h) + ((V d).starProjection h - v d) := by abel
    have hmem : (V d).starProjection h - v d ∈ V d :=
      Submodule.sub_mem (V d) (Submodule.starProjection_apply_mem (V d) h) (hv_mem d)
    have horth : inner ℝ (h - (V d).starProjection h) ((V d).starProjection h - v d) = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (K := V d) h _ hmem
    have hpy : ‖h - v d‖ ^ 2 =
        ‖h - (V d).starProjection h‖ ^ 2 + ‖(V d).starProjection h - v d‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    nlinarith [sq_nonneg ‖(V d).starProjection h - v d‖]
  have hrew : (fun d => ‖(V d).starProjection h‖ ^ 2) =
      fun d => ‖h‖ ^ 2 - ‖h - (V d).starProjection h‖ ^ 2 := by
    ext d; linarith [hpyth d]
  rw [hrew]
  simpa using tendsto_const_nhds.sub herr_sq_lim

/-- Equation (12) of `docs/ym/wightman/stress-physical-score.md`:
given the conditional approximation error
`I_loss - L_d ≤ C_err · exp(16 β n) · β² n² · b² · exp(-2 c' d / β)`
and the horizontal lower bound (6)
`I_loss ≥ c_m · exp(-10 k β) · s_*⁴ · b²`,
whenever `2 c' d / β ≥ 16 β n + 10 k β + log(C_err β² n² / (c_m δ s_*⁴))`,
we have `L_d ≥ (1 - δ) I_loss`. -/
theorem finite_degree_bound {I_loss L_d C_err c_m c' β n k δ s_star bsq d : ℝ}
    (_hI_nn : 0 ≤ I_loss) (hCerr : 0 < C_err) (hcm : 0 < c_m) (_hc' : 0 < c')
    (hβ : 0 < β) (hn : 0 < n) (hδ : 0 < δ) (hs : 0 < s_star) (hbsq : 0 ≤ bsq)
    (herr : I_loss - L_d ≤ C_err * exp (16 * β * n) * β ^ 2 * n ^ 2 * bsq * exp (-(2 * c' * d / β)))
    (hlo : c_m * exp (-10 * k * β) * s_star ^ 4 * bsq ≤ I_loss)
    (hd : 16 * β * n + 10 * k * β +
        Real.log (C_err * β ^ 2 * n ^ 2 / (c_m * δ * s_star ^ 4)) ≤ 2 * c' * d / β) :
    (1 - δ) * I_loss ≤ L_d := by
  have hfrac_pos : 0 < C_err * β ^ 2 * n ^ 2 / (c_m * δ * s_star ^ 4) := by positivity
  have hexp_le : exp (-(2 * c' * d / β)) ≤
      exp (-(16 * β * n + 10 * k * β)) * (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)) := by
    have hneg : -(2 * c' * d / β) ≤
        -(16 * β * n + 10 * k * β) +
        Real.log (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)) := by
      have hlog_inv : Real.log (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)) =
          -Real.log (C_err * β ^ 2 * n ^ 2 / (c_m * δ * s_star ^ 4)) := by
        rw [← Real.log_inv, inv_div]
      linarith
    calc exp (-(2 * c' * d / β))
        ≤ exp (-(16 * β * n + 10 * k * β) +
            Real.log (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2))) := exp_le_exp.mpr hneg
      _ = exp (-(16 * β * n + 10 * k * β)) *
            exp (Real.log (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2))) := Real.exp_add _ _
      _ = exp (-(16 * β * n + 10 * k * β)) *
            (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)) := by
            rw [Real.exp_log (by positivity)]
  have hmul : C_err * exp (16 * β * n) * β ^ 2 * n ^ 2 * bsq * exp (-(2 * c' * d / β)) ≤
      δ * (c_m * exp (-10 * k * β) * s_star ^ 4 * bsq) := by
    have hstep := mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ C_err * exp (16 * β * n) * β ^ 2 * n ^ 2 * bsq)
    refine hstep.trans_eq ?_
    have hexp_comb : exp (16 * β * n) * exp (-(16 * β * n + 10 * k * β)) = exp (-10 * k * β) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C_err * exp (16 * β * n) * β ^ 2 * n ^ 2 * bsq *
          (exp (-(16 * β * n + 10 * k * β)) *
            (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)))
        = (exp (16 * β * n) * exp (-(16 * β * n + 10 * k * β))) *
          ((C_err * β ^ 2 * n ^ 2) * (c_m * δ * s_star ^ 4 / (C_err * β ^ 2 * n ^ 2)) * bsq) := by
            ring
      _ = exp (-10 * k * β) * (c_m * δ * s_star ^ 4 * bsq) := by
            rw [hexp_comb, mul_div_cancel₀ _ (by positivity)]
      _ = δ * (c_m * exp (-10 * k * β) * s_star ^ 4 * bsq) := by ring
  have herr_le : I_loss - L_d ≤ δ * I_loss :=
    herr.trans (hmul.trans (mul_le_mul_of_nonneg_left hlo hδ.le))
  linarith

/-! ## §7. SU(2) character recurrence for the one-cycle physical kernel -/

/-- SU(2) character recurrence (`docs/ym/wightman/stress-physical-score.md` §7):
`χ_l(cos θ) = sin(l θ) / sin θ` obeys `χ_{l+1}(cos θ) = 2 cos θ · χ_l(cos θ) - χ_{l-1}(cos θ)`
for every `l ≥ 1` and `sin θ ≠ 0`. -/
theorem su2_char_recurrence (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Real.sin (((l + 2 : ℕ) : ℝ) * θ) / Real.sin θ =
      2 * Real.cos θ * (Real.sin (((l + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
      Real.sin ((l : ℝ) * θ) / Real.sin θ := by
  have htrig : Real.sin (((l + 2 : ℕ) : ℝ) * θ) + Real.sin ((l : ℝ) * θ) =
      2 * Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
    have h1 : ((l + 2 : ℕ) : ℝ) * θ = ((l + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (l : ℝ) * θ = ((l + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  set s2 := Real.sin (((l + 2 : ℕ) : ℝ) * θ)
  set s1 := Real.sin (((l + 1 : ℕ) : ℝ) * θ)
  set s0 := Real.sin ((l : ℝ) * θ)
  field_simp [hsin]
  linarith

end YMMassGap.StressPhysicalScore
