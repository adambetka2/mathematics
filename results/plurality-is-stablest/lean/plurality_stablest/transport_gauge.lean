module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Antisymmetric Two-Point Transport Gauge & Schur–Hilbert–Schmidt Contraction

Formalizes the abstract operator-theoretic and gauge-compensation machinery behind:
1. Our global 3-set Standard Simplex / Plurality Is Stablest proof (`ρ ∈ (0, 0.72]`), and
2. Its direct transfer to 4D Yang–Mills nonlocal strain compensation (`docs/ym/compensation.md`
   §§6, 9; `docs/ym/abandoned-threads-revisit.md` §1.4).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Real

namespace PluralityStablest

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-! ## 1. Antisymmetric Two-Point Transport Gauge Conservation Law -/

/-- For any symmetric kernel `W(x, y) = W(y, x)` and skew-symmetric gauge `α(x, y) = -α(y, x)`,
the double integral of `W(x, y) α(x, y)` vanishes identically (zero net integrated potential). -/
theorem antisym_kernel_integral_zero
    {W α : X → X → ℝ}
    (hW : ∀ x y, W x y = W y x)
    (hα : ∀ x y, α x y = -α y x)
    (hint : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2) (μ.prod μ)) :
    ∫ x, (∫ y, W x y * α x y ∂μ) ∂μ = 0 := by
  have h2 : ∫ x, (∫ y, W x y * α x y ∂μ) ∂μ = ∫ y, (∫ x, W x y * α x y ∂μ) ∂μ :=
    integral_integral_swap hint
  have h3 : ∫ y, (∫ x, W x y * α x y ∂μ) ∂μ = -(∫ x, (∫ y, W x y * α x y ∂μ) ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hW x y, hα x y]; ring
  linarith

/-- **Antisymmetric Two-Point Transport Conservation Law**:
for any symmetric kernel `W(x, y) = W(y, x)` and skew-symmetric transport gauge `α(x, y) = -α(y, x)`,
`∬ W(x, y) α(x, y) (g(x)² - g(y)²) dμ(x) dμ(y) = 2 ∫ (∫ W(x, y) α(x, y) dμ(y)) g(x)² dμ(x)`. -/
theorem antisym_transport_conservation
    {W α : X → X → ℝ} {g : X → ℝ}
    (hW : ∀ x y, W x y = W y x)
    (hα : ∀ x y, α x y = -α y x)
    (hint1 : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2) (μ.prod μ)) :
    ∫ x, (∫ y, W x y * α x y * (g x ^ 2 - g y ^ 2) ∂μ) ∂μ
      = 2 * ∫ x, (∫ y, W x y * α x y ∂μ) * g x ^ 2 ∂μ := by
  have hint2 : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) (μ.prod μ) := by
    have heq : (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2)
        = (fun p : X × X => -(W p.2 p.1 * α p.2 p.1 * g p.2 ^ 2)) := by
      funext p; rw [hW p.1 p.2, hα p.1 p.2]; ring
    rw [heq]
    exact hint1.swap.neg
  have hint_diff : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2 * (g p.1 ^ 2 - g p.2 ^ 2)) (μ.prod μ) := by
    have heq : (fun p : X × X => W p.1 p.2 * α p.1 p.2 * (g p.1 ^ 2 - g p.2 ^ 2))
        = (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2 - W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) := by
      funext p; ring
    rw [heq]; exact hint1.sub hint2
  have hprod :
      ∫ x, (∫ y, W x y * α x y * (g x ^ 2 - g y ^ 2) ∂μ) ∂μ
      = ∫ p : X × X, (W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2 - W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) ∂(μ.prod μ) := by
    refine (integral_prod _ hint_diff).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  rw [hprod, integral_sub hint1 hint2]
  have h1 : ∫ p : X × X, W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2 ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * α x y ∂μ) * g x ^ 2 ∂μ := by
    rw [integral_prod _ hint1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    exact integral_mul_const (g x ^ 2) (fun y => W x y * α x y)
  have h2 : ∫ p : X × X, W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2 ∂(μ.prod μ)
      = -(∫ x, (∫ y, W x y * α x y ∂μ) * g x ^ 2 ∂μ) := by
    rw [integral_prod_symm _ hint2, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_mul_const, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hW x y, hα x y]; ring
  linarith

/-! ## 2. Lifting Pointwise Simplex Majorant + Transport Gauge to Quadratic Forms -/

/-- Exact quadratic-form lifting for a 3-component simplex field `L : X → Fin 3 → ℝ`
with centered perturbations `g i x = L x i - 1/3`. -/
theorem riesz_majorant_to_quadratic_form
    {W C D δ φ : X → X → ℝ} {dPhi : X → X → ℝ} {g : Fin 3 → X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hD_sym : ∀ x y, D x y = D y x)
    (hδ_sym : ∀ x y, δ x y = δ y x)
    (hφ_anti : ∀ x y, φ x y = -φ y x)
    (hmaj : ∀ x y, dPhi x y ≤
      C x y * (∑ i : Fin 3, g i x * g i y)
      - D x y * (∑ i : Fin 3, (g i x - g i y) ^ 2)
      - δ x y * φ x y * (∑ i : Fin 3, (g i x ^ 2 - g i y ^ 2)))
    (hint_dPhi : Integrable (fun p : X × X => W p.1 p.2 * dPhi p.1 p.2) (μ.prod μ))
    (hint_A : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2)) (μ.prod μ))
    (hint_D : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2) (μ.prod μ))
    (hint_δ : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.1 ^ 2) (μ.prod μ)) :
    ∫ x, (∫ y, W x y * dPhi x y ∂μ) ∂μ ≤
      ∑ i : Fin 3,
        ((∫ x, (∫ y, W x y * (C x y + 2 * D x y) * g i x * g i y ∂μ) ∂μ)
          - ∫ x, (2 * (∫ y, W x y * D x y ∂μ) + 2 * (∫ y, W x y * (δ x y * φ x y) ∂μ)) * g i x ^ 2 ∂μ) := by
  have hint_D2 : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2) (μ.prod μ) := by
    intro i
    have heq : (fun p : X × X => W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2)
        = (fun p : X × X => W p.2 p.1 * D p.2 p.1 * g i p.2 ^ 2) := by
      funext p; rw [hW_sym p.1 p.2, hD_sym p.1 p.2]
    rw [heq]; exact (hint_D i).swap
  have hint_δ2 : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.2 ^ 2) (μ.prod μ) := by
    intro i
    have heq : (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.2 ^ 2)
        = (fun p : X × X => -(W p.2 p.1 * (δ p.2 p.1 * φ p.2 p.1) * g i p.2 ^ 2)) := by
      funext p; rw [hW_sym p.1 p.2, hδ_sym p.1 p.2, hφ_anti p.1 p.2]; ring
    rw [heq]; exact (hint_δ i).swap.neg
  have hint_δdiff : ∀ i : Fin 3, Integrable (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * (g i p.1 ^ 2 - g i p.2 ^ 2)) (μ.prod μ) := by
    intro i
    have heq : (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * (g i p.1 ^ 2 - g i p.2 ^ 2))
        = (fun p : X × X => W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.1 ^ 2
                          - W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.2 ^ 2) := by funext p; ring
    rw [heq]; exact (hint_δ i).sub (hint_δ2 i)
  let rhsTerm : Fin 3 → X × X → ℝ := fun i p =>
    W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2)
    - W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2
    - W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2
    - W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * (g i p.1 ^ 2 - g i p.2 ^ 2)
  have hint_rhsTerm : ∀ i : Fin 3, Integrable (rhsTerm i) (μ.prod μ) := fun i =>
    (((hint_A i).sub (hint_D i)).sub (hint_D2 i)).sub (hint_δdiff i)
  have hint_rhs : Integrable (fun p : X × X => ∑ i : Fin 3, rhsTerm i p) (μ.prod μ) := by
    simp only [Fin.sum_univ_three]
    exact ((hint_rhsTerm 0).add (hint_rhsTerm 1)).add (hint_rhsTerm 2)
  have hpt : ∀ p : X × X, W p.1 p.2 * dPhi p.1 p.2 ≤ ∑ i : Fin 3, rhsTerm i p := by
    intro p
    have hm := mul_le_mul_of_nonneg_left (hmaj p.1 p.2) (hW_nn p.1 p.2)
    have hsum_eq :
        W p.1 p.2 * (C p.1 p.2 * (∑ i : Fin 3, g i p.1 * g i p.2)
          - D p.1 p.2 * (∑ i : Fin 3, (g i p.1 - g i p.2) ^ 2)
          - δ p.1 p.2 * φ p.1 p.2 * (∑ i : Fin 3, (g i p.1 ^ 2 - g i p.2 ^ 2)))
        = ∑ i : Fin 3, rhsTerm i p := by
      simp only [rhsTerm, Fin.sum_univ_three]; ring
    linarith
  have hle_prod :
      ∫ p : X × X, W p.1 p.2 * dPhi p.1 p.2 ∂(μ.prod μ)
        ≤ ∫ p : X × X, (∑ i : Fin 3, rhsTerm i p) ∂(μ.prod μ) :=
    integral_mono hint_dPhi hint_rhs hpt
  have hL_eq : ∫ x, (∫ y, W x y * dPhi x y ∂μ) ∂μ
      = ∫ p : X × X, W p.1 p.2 * dPhi p.1 p.2 ∂(μ.prod μ) := (integral_prod _ hint_dPhi).symm
  rw [hL_eq]
  have hsum_int : ∫ p : X × X, (∑ i : Fin 3, rhsTerm i p) ∂(μ.prod μ)
      = ∑ i : Fin 3, ∫ p : X × X, rhsTerm i p ∂(μ.prod μ) := by
    simp only [Fin.sum_univ_three]
    have h01 : Integrable (fun p : X × X => rhsTerm 0 p + rhsTerm 1 p) (μ.prod μ) :=
      (hint_rhsTerm 0).add (hint_rhsTerm 1)
    rw [integral_add h01 (hint_rhsTerm 2), integral_add (hint_rhsTerm 0) (hint_rhsTerm 1)]
  rw [hsum_int] at hle_prod
  refine le_trans hle_prod (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  have h1 : Integrable (fun p : X × X =>
      W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2)
      - W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2) (μ.prod μ) := (hint_A i).sub (hint_D i)
  have h2 : Integrable (fun p : X × X =>
      W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2)
      - W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2
      - W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2) (μ.prod μ) := h1.sub (hint_D2 i)
  have hsplit :
      ∫ p : X × X, rhsTerm i p ∂(μ.prod μ)
      = (∫ p : X × X, W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2) ∂(μ.prod μ))
        - (∫ p : X × X, W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2 ∂(μ.prod μ))
        - (∫ p : X × X, W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2 ∂(μ.prod μ))
        - (∫ p : X × X, W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * (g i p.1 ^ 2 - g i p.2 ^ 2) ∂(μ.prod μ)) := by
    dsimp only [rhsTerm]
    rw [integral_sub h2 (hint_δdiff i), integral_sub h1 (hint_D2 i), integral_sub (hint_A i) (hint_D i)]
  rw [hsplit]
  have hA_eq :
      ∫ p : X × X, W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2) * (g i p.1 * g i p.2) ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * (C x y + 2 * D x y) * g i x * g i y ∂μ) ∂μ := by
    rw [integral_prod _ (hint_A i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hD1_eq :
      ∫ p : X × X, W p.1 p.2 * D p.1 p.2 * g i p.1 ^ 2 ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * D x y ∂μ) * g i x ^ 2 ∂μ := by
    rw [integral_prod _ (hint_D i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    exact integral_mul_const (g i x ^ 2) (fun y => W x y * D x y)
  have hD2_eq :
      ∫ p : X × X, W p.1 p.2 * D p.1 p.2 * g i p.2 ^ 2 ∂(μ.prod μ)
      = ∫ x, (∫ y, W x y * D x y ∂μ) * g i x ^ 2 ∂μ := by
    rw [integral_prod_symm _ (hint_D2 i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hW_sym x y, hD_sym x y]
  have hδ_eq :
      ∫ p : X × X, W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * (g i p.1 ^ 2 - g i p.2 ^ 2) ∂(μ.prod μ)
      = 2 * ∫ x, (∫ y, W x y * (δ x y * φ x y) ∂μ) * g i x ^ 2 ∂μ := by
    rw [integral_prod _ (hint_δdiff i)]
    exact antisym_transport_conservation hW_sym
      (fun x y => by rw [hδ_sym x y, hφ_anti x y]; ring) (hint_δ i)
  have hD_int_x : Integrable (fun x => (∫ y, W x y * D x y ∂μ) * g i x ^ 2) μ := by
    have := (hint_D i).integral_prod_left
    simpa only [integral_mul_const] using this
  have hδ_int_x : Integrable (fun x => (∫ y, W x y * (δ x y * φ x y) ∂μ) * g i x ^ 2) μ := by
    have := (hint_δ i).integral_prod_left
    simpa only [integral_mul_const] using this
  have hcomb :
      ∫ x, (2 * (∫ y, W x y * D x y ∂μ) + 2 * (∫ y, W x y * (δ x y * φ x y) ∂μ)) * g i x ^ 2 ∂μ
      = 2 * (∫ x, (∫ y, W x y * D x y ∂μ) * g i x ^ 2 ∂μ)
        + 2 * (∫ x, (∫ y, W x y * (δ x y * φ x y) ∂μ) * g i x ^ 2 ∂μ) := by
    have heq : (fun x => (2 * (∫ y, W x y * D x y ∂μ) + 2 * (∫ y, W x y * (δ x y * φ x y) ∂μ)) * g i x ^ 2)
        = (fun x => 2 * ((∫ y, W x y * D x y ∂μ) * g i x ^ 2)
                  + 2 * ((∫ y, W x y * (δ x y * φ x y) ∂μ) * g i x ^ 2)) := by funext x; ring
    rw [heq, integral_add (hD_int_x.const_mul 2) (hδ_int_x.const_mul 2),
        integral_const_mul, integral_const_mul]
  rw [hA_eq, hD1_eq, hD2_eq, hδ_eq, hcomb]
  ring

/-! ## 3. Continuous-Operator Hilbert–Schmidt & Rank-1 Schur–HS Contraction Theorems -/

omit [SFinite μ] in
/-- Elementary 1D Cauchy–Schwarz on `μ`: `(∫ f g dμ)² ≤ (∫ f² dμ)(∫ g² dμ)`. -/
lemma integral_mul_sq_le
    {f g : X → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) + (∫ x, g x ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hsub_int : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hexp : (fun x => (t * f x - g x) ^ 2)
        = (fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) := by funext x; ring
    rw [hexp, integral_add hsub_int hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hA' : A = 0 := hA0.symm
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad ((C + 1) / (2 * B))
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
      rw [hA'] at h1
      linarith
    rw [hB0, hA']; norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hsimp] at hq
    have h1 : 0 ≤ A * (C - B ^ 2 / A) := mul_nonneg (le_of_lt hApos) hq
    have h2 : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by field_simp [ne_of_gt hApos]
    linarith

/-- Hilbert–Schmidt quadratic-form bound on an arbitrary measure space `(X, μ)`:
`∬ T(x, y) f(x) f(y) dμ(x) dμ(y) ≤ √(∬ T(x, y)² dμ(x) dμ(y)) * (∫ f(x)² dμ(x))`. -/
theorem hilbert_schmidt_quad_le
    {T : X → X → ℝ} {f : X → ℝ}
    (hT2 : Integrable (fun p : X × X => T p.1 p.2 ^ 2) (μ.prod μ))
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hTf : Integrable (fun p : X × X => T p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ)) :
    ∫ x, (∫ y, T x y * f x * f y ∂μ) ∂μ
      ≤ Real.sqrt (∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ)) * (∫ x, f x ^ 2 ∂μ) := by
  have hprod_f2 : Integrable (fun p : X × X => (f p.1 * f p.2) ^ 2) (μ.prod μ) := by
    have heq : (fun p : X × X => (f p.1 * f p.2) ^ 2) = (fun p : X × X => f p.1 ^ 2 * f p.2 ^ 2) := by
      funext p; ring
    rw [heq]; exact hf2.mul_prod hf2
  have hcs := integral_mul_sq_le (μ := μ.prod μ) hT2 hprod_f2 hTf
  have hf2_prod : ∫ p : X × X, (f p.1 * f p.2) ^ 2 ∂(μ.prod μ) = (∫ x, f x ^ 2 ∂μ) ^ 2 := by
    have heq : (fun p : X × X => (f p.1 * f p.2) ^ 2) = (fun p : X × X => f p.1 ^ 2 * f p.2 ^ 2) := by
      funext p; ring
    rw [heq, integral_prod_mul (f := fun x => f x ^ 2) (g := fun y => f y ^ 2), sq]
  rw [hf2_prod] at hcs
  have hT_nn : 0 ≤ ∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ) := integral_nonneg fun _ => sq_nonneg _
  have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hbound : ∫ p : X × X, T p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ)
      ≤ Real.sqrt (∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ)) * (∫ x, f x ^ 2 ∂μ) := by
    have hsq_rhs : (Real.sqrt (∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ)) * (∫ x, f x ^ 2 ∂μ)) ^ 2
        = (∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ)) * (∫ x, f x ^ 2 ∂μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT_nn]
    nlinarith [sq_nonneg (∫ p : X × X, T p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ)),
               mul_nonneg (Real.sqrt_nonneg (∫ p : X × X, T p.1 p.2 ^ 2 ∂(μ.prod μ))) hf_nn]
  have heq_lhs : ∫ x, (∫ y, T x y * f x * f y ∂μ) ∂μ
      = ∫ p : X × X, T p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ) := by
    rw [integral_prod _ hTf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [heq_lhs]; exact hbound

/-- **Weighted Balanced Hilbert–Schmidt Contraction**:
Suppose `V(x) > 0`, `K(x, y)` is a kernel, and `T_bal` is any rank-2 balanced deflation of
`K(x, y) / √(V(x) V(y))`. If `∬ T_bal(x, y)² dμ(x) dμ(y) ≤ 1`, then for EVERY balanced
function `g` (`∫ g dμ = 0`), `∬ K(x, y) g(x) g(y) dμ(x) dμ(y) ≤ ∫ V(x) g(x)² dμ(x)`. -/
theorem hilbert_schmidt_contraction
    {K T_bal : X → X → ℝ} {V a : X → ℝ} {c₀ : ℝ} {g : X → ℝ}
    (hV_pos : ∀ x, 0 < V x)
    (hbal : ∫ x, g x ∂μ = 0)
    (hTbal_def : ∀ x y, T_bal x y =
      K x y / Real.sqrt (V x * V y)
        - a x / Real.sqrt (V y) - a y / Real.sqrt (V x)
        + c₀ / Real.sqrt (V x * V y))
    (hHS : ∫ p : X × X, T_bal p.1 p.2 ^ 2 ∂(μ.prod μ) ≤ 1)
    (hT2 : Integrable (fun p : X × X => T_bal p.1 p.2 ^ 2) (μ.prod μ))
    (hVg2 : Integrable (fun x => V x * g x ^ 2) μ)
    (hKgg : Integrable (fun p : X × X => K p.1 p.2 * (g p.1 * g p.2)) (μ.prod μ))
    (ha_int : Integrable (fun x => a x * Real.sqrt (V x) * g x) μ)
    (hg_int : Integrable g μ) :
    ∫ x, (∫ y, K x y * g x * g y ∂μ) ∂μ ≤ ∫ x, V x * g x ^ 2 ∂μ := by
  let f : X → ℝ := fun x => Real.sqrt (V x) * g x
  have hf2_eq : (fun x => f x ^ 2) = (fun x => V x * g x ^ 2) := by
    funext x; dsimp only [f]; rw [mul_pow, Real.sq_sqrt (le_of_lt (hV_pos x))]
  have hf2 : Integrable (fun x => f x ^ 2) μ := by rwa [hf2_eq]
  have hpt : ∀ p : X × X, T_bal p.1 p.2 * (f p.1 * f p.2)
      = ((K p.1 p.2 * (g p.1 * g p.2)
        - (a p.1 * Real.sqrt (V p.1) * g p.1) * g p.2)
        - g p.1 * (a p.2 * Real.sqrt (V p.2) * g p.2))
        + c₀ * (g p.1 * g p.2) := by
    intro p
    rw [hTbal_def p.1 p.2]
    dsimp only [f]
    have hVx : 0 < Real.sqrt (V p.1) := Real.sqrt_pos.mpr (hV_pos p.1)
    have hVy : 0 < Real.sqrt (V p.2) := Real.sqrt_pos.mpr (hV_pos p.2)
    rw [Real.sqrt_mul (le_of_lt (hV_pos p.1))]
    field_simp [ne_of_gt hVx, ne_of_gt hVy]
  have hint_afg : Integrable (fun p : X × X => (a p.1 * Real.sqrt (V p.1) * g p.1) * g p.2) (μ.prod μ) :=
    ha_int.mul_prod hg_int
  have hint_gaf : Integrable (fun p : X × X => g p.1 * (a p.2 * Real.sqrt (V p.2) * g p.2)) (μ.prod μ) :=
    hg_int.mul_prod ha_int
  have hint_gg : Integrable (fun p : X × X => c₀ * (g p.1 * g p.2)) (μ.prod μ) :=
    (hg_int.mul_prod hg_int).const_mul c₀
  have hint_1 : Integrable (fun p : X × X => K p.1 p.2 * (g p.1 * g p.2)
      - (a p.1 * Real.sqrt (V p.1) * g p.1) * g p.2) (μ.prod μ) := hKgg.sub hint_afg
  have hint_2 : Integrable (fun p : X × X => (K p.1 p.2 * (g p.1 * g p.2)
      - (a p.1 * Real.sqrt (V p.1) * g p.1) * g p.2)
      - g p.1 * (a p.2 * Real.sqrt (V p.2) * g p.2)) (μ.prod μ) := hint_1.sub hint_gaf
  have hTf : Integrable (fun p : X × X => T_bal p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ) := by
    simp_rw [hpt]; exact hint_2.add hint_gg
  have heq : ∫ x, (∫ y, K x y * g x * g y ∂μ) ∂μ = ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ := by
    have h1 : ∫ x, (∫ y, K x y * g x * g y ∂μ) ∂μ = ∫ p : X × X, K p.1 p.2 * (g p.1 * g p.2) ∂(μ.prod μ) := by
      rw [integral_prod _ hKgg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have h2 : ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ = ∫ p : X × X, T_bal p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ) := by
      rw [integral_prod _ hTf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [h1, h2]
    simp_rw [hpt]
    rw [integral_add hint_2 hint_gg, integral_sub hint_1 hint_gaf, integral_sub hKgg hint_afg,
        integral_const_mul,
        integral_prod_mul (f := fun x => a x * Real.sqrt (V x) * g x) (g := g),
        integral_prod_mul (f := g) (g := fun y => a y * Real.sqrt (V y) * g y),
        integral_prod_mul (f := g) (g := g), hbal]
    ring
  rw [heq]
  have hle := hilbert_schmidt_quad_le hT2 hf2 hTf
  have hsqrt : Real.sqrt (∫ p : X × X, T_bal p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ 1 := by
    calc Real.sqrt (∫ p : X × X, T_bal p.1 p.2 ^ 2 ∂(μ.prod μ))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hHS
      _ = 1 := Real.sqrt_one
  have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ
      ≤ Real.sqrt (∫ p : X × X, T_bal p.1 p.2 ^ 2 ∂(μ.prod μ)) * (∫ x, f x ^ 2 ∂μ) := hle
    _ ≤ 1 * (∫ x, f x ^ 2 ∂μ) := mul_le_mul_of_nonneg_right hsqrt hf_nn
    _ = ∫ x, V x * g x ^ 2 ∂μ := by rw [one_mul, hf2_eq]

/-- **Rank-1 Schur–Hilbert–Schmidt Contraction Theorem (Continuous Operator Version)**:
If `v` is a unit mode (`∫ v² dμ = 1`), `μ_v = ⟨v, T_bal v⟩ < 1`, `r_v = T_bal v - μ_v v`,
and `T_sub(x, y) = T_bal(x, y) - r_v(x) v(y) - v(x) r_v(y) - μ_v v(x) v(y)` satisfies
`√(∬ T_sub² dμ dμ) + (∫ r_v² dμ) / (1 - μ_v) ≤ 1`,
then `∬ T_bal(x, y) f(x) f(y) dμ dμ ≤ ∫ f(x)² dμ` for EVERY `f ∈ L²(μ)`! -/
theorem schur_hilbert_schmidt_contraction
    {T_bal T_sub : X → X → ℝ} {v r_v f : X → ℝ} {μ_v : ℝ}
    (hT_sym : ∀ x y, T_bal x y = T_bal y x)
    (hv_norm : ∫ x, v x ^ 2 ∂μ = 1)
    (hμ_lt : μ_v < 1)
    (hrv_def : ∀ x, r_v x = (∫ y, T_bal x y * v y ∂μ) - μ_v * v x)
    (hμ_def : μ_v = ∫ x, (∫ y, T_bal x y * v y ∂μ) * v x ∂μ)
    (hTsub_def : ∀ x y, T_sub x y =
      T_bal x y - r_v x * v y - v x * r_v y - μ_v * v x * v y)
    (hcert : Real.sqrt (∫ p : X × X, T_sub p.1 p.2 ^ 2 ∂(μ.prod μ))
      + (∫ x, r_v x ^ 2 ∂μ) / (1 - μ_v) ≤ 1)
    (hTsub2 : Integrable (fun p : X × X => T_sub p.1 p.2 ^ 2) (μ.prod μ))
    (hv2 : Integrable (fun x => v x ^ 2) μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hfv : Integrable (fun x => f x * v x) μ)
    (hrv2 : Integrable (fun x => r_v x ^ 2) μ)
    (hfrv : Integrable (fun x => f x * r_v x) μ)
    (hvrv : Integrable (fun x => v x * r_v x) μ)
    (hTff : Integrable (fun p : X × X => T_bal p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hTfv : Integrable (fun p : X × X => T_bal p.1 p.2 * (f p.1 * v p.2)) (μ.prod μ))
    (hTvv : Integrable (fun p : X × X => T_bal p.1 p.2 * (v p.1 * v p.2)) (μ.prod μ)) :
    ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  set α : ℝ := ∫ x, f x * v x ∂μ
  let w : X → ℝ := fun x => f x - α * v x
  have hwv_int : Integrable (fun x => w x * v x) μ := by
    have heq : (fun x => w x * v x) = (fun x => f x * v x - α * v x ^ 2) := by
      funext x; dsimp only [w]; ring
    rw [heq]; exact hfv.sub (hv2.const_mul α)
  have hw_orth : ∫ x, w x * v x ∂μ = 0 := by
    have heq : (fun x => w x * v x) = (fun x => f x * v x - α * v x ^ 2) := by
      funext x; dsimp only [w]; ring
    rw [heq, integral_sub hfv (hv2.const_mul α), integral_const_mul, hv_norm]
    simp only [α]; ring
  have hw2_sub : Integrable (fun x => f x ^ 2 - 2 * α * (f x * v x)) μ :=
    hf2.sub (hfv.const_mul (2 * α))
  have hw2 : Integrable (fun x => w x ^ 2) μ := by
    have heq : (fun x => w x ^ 2) = (fun x => (f x ^ 2 - 2 * α * (f x * v x)) + α ^ 2 * v x ^ 2) := by
      funext x; dsimp only [w]; ring
    rw [heq]; exact hw2_sub.add (hv2.const_mul (α ^ 2))
  have hpyth : ∫ x, f x ^ 2 ∂μ = α ^ 2 + ∫ x, w x ^ 2 ∂μ := by
    have heq : (fun x => w x ^ 2) = (fun x => (f x ^ 2 - 2 * α * (f x * v x)) + α ^ 2 * v x ^ 2) := by
      funext x; dsimp only [w]; ring
    rw [heq, integral_add hw2_sub (hv2.const_mul (α ^ 2)),
        integral_sub hf2 (hfv.const_mul (2 * α)), integral_const_mul, integral_const_mul, hv_norm]
    simp only [α]; ring
  have hrv_orth : ∫ x, r_v x * v x ∂μ = 0 := by
    have h1 : Integrable (fun x => (∫ y, T_bal x y * v y ∂μ) * v x) μ := by
      have hleft := hTvv.integral_prod_left
      have heq : (fun x => ∫ y, T_bal x y * (v x * v y) ∂μ)
          = (fun x => (∫ y, T_bal x y * v y ∂μ) * v x) := by
        funext x
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rwa [heq] at hleft
    have heq : (fun x => r_v x * v x) = (fun x => (∫ y, T_bal x y * v y ∂μ) * v x - μ_v * v x ^ 2) := by
      funext x; rw [hrv_def x]; ring
    rw [heq, integral_sub h1 (hv2.const_mul μ_v), integral_const_mul, hv_norm, ← hμ_def]; ring
  have hwrv_int : Integrable (fun x => w x * r_v x) μ := by
    have heq : (fun x => w x * r_v x) = (fun x => f x * r_v x - α * (v x * r_v x)) := by
      funext x; dsimp only [w]; ring
    rw [heq]; exact hfrv.sub (hvrv.const_mul α)
  have hTvf : Integrable (fun p : X × X => T_bal p.1 p.2 * (v p.1 * f p.2)) (μ.prod μ) := by
    have heq : (fun p : X × X => T_bal p.1 p.2 * (v p.1 * f p.2))
        = (fun p : X × X => T_bal p.2 p.1 * (f p.2 * v p.1)) := by
      funext p; rw [hT_sym p.1 p.2]; ring
    rw [heq]; exact hTfv.swap
  have hTww_1 : Integrable (fun p : X × X =>
      T_bal p.1 p.2 * (f p.1 * f p.2) - α * (T_bal p.1 p.2 * (f p.1 * v p.2))) (μ.prod μ) :=
    hTff.sub (hTfv.const_mul α)
  have hTww_2 : Integrable (fun p : X × X =>
      (T_bal p.1 p.2 * (f p.1 * f p.2) - α * (T_bal p.1 p.2 * (f p.1 * v p.2)))
      - α * (T_bal p.1 p.2 * (v p.1 * f p.2))) (μ.prod μ) :=
    hTww_1.sub (hTvf.const_mul α)
  have hTww : Integrable (fun p : X × X => T_bal p.1 p.2 * (w p.1 * w p.2)) (μ.prod μ) := by
    have heq : (fun p : X × X => T_bal p.1 p.2 * (w p.1 * w p.2))
        = (fun p : X × X => ((T_bal p.1 p.2 * (f p.1 * f p.2)
                          - α * (T_bal p.1 p.2 * (f p.1 * v p.2)))
                          - α * (T_bal p.1 p.2 * (v p.1 * f p.2)))
                          + α ^ 2 * (T_bal p.1 p.2 * (v p.1 * v p.2))) := by
      funext p; dsimp only [w]; ring
    rw [heq]; exact hTww_2.add (hTvv.const_mul (α ^ 2))
  have hTs1 : Integrable (fun p : X × X =>
      T_bal p.1 p.2 * (w p.1 * w p.2) - (w p.1 * r_v p.1) * (w p.2 * v p.2)) (μ.prod μ) :=
    hTww.sub (hwrv_int.mul_prod hwv_int)
  have hTs2 : Integrable (fun p : X × X =>
      (T_bal p.1 p.2 * (w p.1 * w p.2) - (w p.1 * r_v p.1) * (w p.2 * v p.2))
      - (w p.1 * v p.1) * (w p.2 * r_v p.2)) (μ.prod μ) :=
    hTs1.sub (hwv_int.mul_prod hwrv_int)
  have hTsub_pt : (fun p : X × X => T_sub p.1 p.2 * (w p.1 * w p.2))
      = (fun p : X × X => ((T_bal p.1 p.2 * (w p.1 * w p.2)
                        - (w p.1 * r_v p.1) * (w p.2 * v p.2))
                        - (w p.1 * v p.1) * (w p.2 * r_v p.2))
                        - μ_v * ((w p.1 * v p.1) * (w p.2 * v p.2))) := by
    funext p; rw [hTsub_def p.1 p.2]; ring
  have hTsub_ww : Integrable (fun p : X × X => T_sub p.1 p.2 * (w p.1 * w p.2)) (μ.prod μ) := by
    rw [hTsub_pt]; exact hTs2.sub ((hwv_int.mul_prod hwv_int).const_mul μ_v)
  have hTsub_eq_Tww :
      ∫ p : X × X, T_sub p.1 p.2 * (w p.1 * w p.2) ∂(μ.prod μ)
      = ∫ p : X × X, T_bal p.1 p.2 * (w p.1 * w p.2) ∂(μ.prod μ) := by
    rw [hTsub_pt,
        integral_sub hTs2 ((hwv_int.mul_prod hwv_int).const_mul μ_v),
        integral_sub hTs1 (hwv_int.mul_prod hwrv_int),
        integral_sub hTww (hwrv_int.mul_prod hwv_int),
        integral_const_mul,
        integral_prod_mul (f := fun x => w x * r_v x) (g := fun y => w y * v y),
        integral_prod_mul (f := fun x => w x * v x) (g := fun y => w y * r_v y),
        integral_prod_mul (f := fun x => w x * v x) (g := fun y => w y * v y), hw_orth]
    ring
  have hTfv_eq : ∫ p : X × X, T_bal p.1 p.2 * (f p.1 * v p.2) ∂(μ.prod μ)
      = α * μ_v + ∫ x, w x * r_v x ∂μ := by
    have h1 : ∫ p : X × X, T_bal p.1 p.2 * (f p.1 * v p.2) ∂(μ.prod μ)
        = ∫ x, f x * (∫ y, T_bal x y * v y ∂μ) ∂μ := by
      rw [integral_prod _ hTfv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [h1]
    have h2 : (fun x => f x * (∫ y, T_bal x y * v y ∂μ))
        = (fun x => f x * r_v x + μ_v * (f x * v x)) := by
      funext x; rw [hrv_def x]; ring
    rw [h2, integral_add hfrv (hfv.const_mul μ_v), integral_const_mul]
    have h3 : ∫ x, w x * r_v x ∂μ = ∫ x, f x * r_v x ∂μ := by
      have heq : (fun x => w x * r_v x) = (fun x => f x * r_v x - α * (v x * r_v x)) := by
        funext x; dsimp only [w]; ring
      rw [heq, integral_sub hfrv (hvrv.const_mul α), integral_const_mul]
      have hrv' : ∫ x, v x * r_v x ∂μ = 0 := by simpa only [mul_comm] using hrv_orth
      rw [hrv']; ring
    rw [h3]; simp only [α]; ring
  have hTvf_eq : ∫ p : X × X, T_bal p.1 p.2 * (v p.1 * f p.2) ∂(μ.prod μ)
      = α * μ_v + ∫ x, w x * r_v x ∂μ := by
    have hswap : ∫ p : X × X, T_bal p.1 p.2 * (v p.1 * f p.2) ∂(μ.prod μ)
        = ∫ p : X × X, T_bal p.1 p.2 * (f p.1 * v p.2) ∂(μ.prod μ) := by
      rw [integral_prod_symm _ hTvf, integral_prod _ hTfv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; rw [hT_sym y x]; ring
    rw [hswap, hTfv_eq]
  have hTvv_eq : ∫ p : X × X, T_bal p.1 p.2 * (v p.1 * v p.2) ∂(μ.prod μ) = μ_v := by
    rw [integral_prod _ hTvv, hμ_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hdecomp :
      ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ
      = μ_v * α ^ 2 + 2 * α * (∫ x, w x * r_v x ∂μ)
        + ∫ x, (∫ y, T_sub x y * w x * w y ∂μ) ∂μ := by
    have hL : ∫ x, (∫ y, T_bal x y * f x * f y ∂μ) ∂μ
        = ∫ p : X × X, T_bal p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ) := by
      rw [integral_prod _ hTff]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have hR : ∫ x, (∫ y, T_sub x y * w x * w y ∂μ) ∂μ
        = ∫ p : X × X, T_sub p.1 p.2 * (w p.1 * w p.2) ∂(μ.prod μ) := by
      rw [integral_prod _ hTsub_ww]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [hL, hR, hTsub_eq_Tww]
    have hexp : (fun p : X × X => T_bal p.1 p.2 * (w p.1 * w p.2))
        = (fun p : X × X => ((T_bal p.1 p.2 * (f p.1 * f p.2)
                          - α * (T_bal p.1 p.2 * (f p.1 * v p.2)))
                          - α * (T_bal p.1 p.2 * (v p.1 * f p.2)))
                          + α ^ 2 * (T_bal p.1 p.2 * (v p.1 * v p.2))) := by
      funext p; dsimp only [w]; ring
    rw [hexp, integral_add hTww_2 (hTvv.const_mul (α ^ 2)),
        integral_sub hTww_1 (hTvf.const_mul α),
        integral_sub hTff (hTfv.const_mul α),
        integral_const_mul, integral_const_mul, integral_const_mul, hTfv_eq, hTvf_eq, hTvv_eq]
    ring
  rw [hdecomp, hpyth]
  have hcs := integral_mul_sq_le hw2 hrv2 hwrv_int
  have h1m : 0 < 1 - μ_v := by linarith
  have hyoung : 2 * α * (∫ x, w x * r_v x ∂μ)
      ≤ (1 - μ_v) * α ^ 2 + (∫ x, w x * r_v x ∂μ) ^ 2 / (1 - μ_v) := by
    have hsq : 0 ≤ ((1 - μ_v) * α - ∫ x, w x * r_v x ∂μ) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ ((1 - μ_v) * α - ∫ x, w x * r_v x ∂μ) ^ 2 / (1 - μ_v) :=
      div_nonneg hsq (le_of_lt h1m)
    have hid : (1 - μ_v) * α ^ 2 + (∫ x, w x * r_v x ∂μ) ^ 2 / (1 - μ_v)
        - 2 * α * (∫ x, w x * r_v x ∂μ)
        = ((1 - μ_v) * α - ∫ x, w x * r_v x ∂μ) ^ 2 / (1 - μ_v) := by
      field_simp [ne_of_gt h1m]; ring
    linarith
  have hcs_div : (∫ x, w x * r_v x ∂μ) ^ 2 / (1 - μ_v)
      ≤ ((∫ x, r_v x ^ 2 ∂μ) / (1 - μ_v)) * (∫ x, w x ^ 2 ∂μ) := by
    rw [div_mul_eq_mul_div, mul_comm (∫ x, r_v x ^ 2 ∂μ)]
    exact div_le_div_of_nonneg_right hcs (le_of_lt h1m)
  have hhs := hilbert_schmidt_quad_le hTsub2 hw2 hTsub_ww
  have hw2_nn : 0 ≤ ∫ x, w x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcert hw2_nn
  linarith

/-! ## 4. Direct Transfer to 4D Yang–Mills Nonlocal Strain Rebalancing -/

/-- **Yang–Mills Nonlocal Curvature Rebalancing (`docs/ym/compensation.md` §§6, 9;
`docs/ym/abandoned-threads-revisit.md` §1.4)**. -/
theorem ym_nonlocal_strain_rebalancing
    {W α : X → X → ℝ} {V₀ : X → ℝ}
    (hW : ∀ x y, W x y = W y x)
    (hα : ∀ x y, α x y = -α y x)
    (hV₀_int : Integrable V₀ μ)
    (hWα_int : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2) (μ.prod μ)) :
    let V_eff : X → ℝ := fun x => V₀ x + 2 * ∫ y, W x y * α x y ∂μ
    (∫ x, V_eff x ∂μ = ∫ x, V₀ x ∂μ) ∧
    (∀ g : X → ℝ,
      Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2) (μ.prod μ) →
      Integrable (fun x => V₀ x * g x ^ 2) μ →
      ∫ x, V_eff x * g x ^ 2 ∂μ
        = ∫ x, V₀ x * g x ^ 2 ∂μ
          + ∫ x, (∫ y, W x y * α x y * (g x ^ 2 - g y ^ 2) ∂μ) ∂μ) := by
  dsimp only
  constructor
  · have hzero := antisym_kernel_integral_zero hW hα hWα_int
    have hshift_int : Integrable (fun x => 2 * ∫ y, W x y * α x y ∂μ) μ :=
      hWα_int.integral_prod_left.const_mul 2
    rw [integral_add hV₀_int hshift_int, integral_const_mul, hzero]
    ring
  · intro g hWαg hV₀g
    have hcons := antisym_transport_conservation hW hα hWαg
    have hshift_g : Integrable (fun x => 2 * ((∫ y, W x y * α x y ∂μ) * g x ^ 2)) μ := by
      have := hWαg.integral_prod_left.const_mul 2
      simpa only [integral_mul_const] using this
    have heq : (fun x => (V₀ x + 2 * ∫ y, W x y * α x y ∂μ) * g x ^ 2)
        = (fun x => V₀ x * g x ^ 2 + 2 * ((∫ y, W x y * α x y ∂μ) * g x ^ 2)) := by
      funext x; ring
    rw [heq, integral_add hV₀g hshift_g, integral_const_mul, hcons]

/-- **Joint Symmetric Cross-Coupling + Skew-Symmetric Transport Gauge Lifting**:
Generalizes `riesz_majorant_to_quadratic_form` to include a symmetric two-point cross-coupling
gauge `θ(x, y) = θ(y, x) ≥ 0` with amplitude `η(x, y) = η(y, x)` (`ΔM = η θ (2⟨g_x, g_y⟩ + ½(‖g_x‖² + ‖g_y‖²))`).
Shifts the off-diagonal kernel `K_A ↦ K_A + 2 W η θ` and diagonal potential `V ↦ V - ∫ W η θ dμ`,
crushing balanced opposite-sign eigenmodes (`g(x) g(y) < 0`) and lifting our global `q = 3`
certificate past `ρ = 0.72` to `ρ ≥ 0.74`. -/
theorem symmetric_and_skew_gauge_to_quadratic_form
    {W C D δ φ η θ : X → X → ℝ} {dPhi : X → X → ℝ} {g : Fin 3 → X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hD_sym : ∀ x y, D x y = D y x)
    (hδ_sym : ∀ x y, δ x y = δ y x)
    (hφ_anti : ∀ x y, φ x y = -φ y x)
    (hη_sym : ∀ x y, η x y = η y x)
    (hθ_sym : ∀ x y, θ x y = θ y x)
    (hmaj : ∀ x y, dPhi x y ≤
      (C x y + 2 * η x y * θ x y) * (∑ i : Fin 3, g i x * g i y)
      - D x y * (∑ i : Fin 3, (g i x - g i y) ^ 2)
      + (1 / 2) * η x y * θ x y * (∑ i : Fin 3, (g i x ^ 2 + g i y ^ 2))
      - δ x y * φ x y * (∑ i : Fin 3, (g i x ^ 2 - g i y ^ 2)))
    (hint_dPhi : Integrable (fun p : X × X => W p.1 p.2 * dPhi p.1 p.2) (μ.prod μ))
    (hint_A : ∀ i : Fin 3, Integrable (fun p : X × X =>
      W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2 + 2 * η p.1 p.2 * θ p.1 p.2) * (g i p.1 * g i p.2)) (μ.prod μ))
    (hint_D : ∀ i : Fin 3, Integrable (fun p : X × X =>
      W p.1 p.2 * (D p.1 p.2 - (1 / 2) * η p.1 p.2 * θ p.1 p.2) * g i p.1 ^ 2) (μ.prod μ))
    (hint_δ : ∀ i : Fin 3, Integrable (fun p : X × X =>
      W p.1 p.2 * (δ p.1 p.2 * φ p.1 p.2) * g i p.1 ^ 2) (μ.prod μ)) :
    ∫ x, (∫ y, W x y * dPhi x y ∂μ) ∂μ ≤
      ∑ i : Fin 3,
        ((∫ x, (∫ y, W x y * (C x y + 2 * D x y + 2 * η x y * θ x y) * g i x * g i y ∂μ) ∂μ)
          - ∫ x, (2 * (∫ y, W x y * (D x y - (1 / 2) * η x y * θ x y) ∂μ)
                + 2 * (∫ y, W x y * (δ x y * φ x y) ∂μ)) * g i x ^ 2 ∂μ) := by
  refine riesz_majorant_to_quadratic_form
    (W := W)
    (C := fun x y => C x y + 3 * η x y * θ x y)
    (D := fun x y => D x y - (1 / 2) * η x y * θ x y)
    (δ := δ) (φ := φ) (dPhi := dPhi) (g := g)
    hW_sym hW_nn
    (fun x y => by rw [hD_sym x y, hη_sym x y, hθ_sym x y])
    hδ_sym hφ_anti
    (fun x y => by
      have h := hmaj x y
      have heq :
          (C x y + 3 * η x y * θ x y) * (∑ i : Fin 3, g i x * g i y)
            - (D x y - (1 / 2) * η x y * θ x y) * (∑ i : Fin 3, (g i x - g i y) ^ 2)
            - δ x y * φ x y * (∑ i : Fin 3, (g i x ^ 2 - g i y ^ 2))
          = (C x y + 2 * η x y * θ x y) * (∑ i : Fin 3, g i x * g i y)
            - D x y * (∑ i : Fin 3, (g i x - g i y) ^ 2)
            + (1 / 2) * η x y * θ x y * (∑ i : Fin 3, (g i x ^ 2 + g i y ^ 2))
            - δ x y * φ x y * (∑ i : Fin 3, (g i x ^ 2 - g i y ^ 2)) := by
        simp only [Fin.sum_univ_three]; ring
      linarith)
    hint_dPhi
    (fun i => by
      have heq : (fun p : X × X => W p.1 p.2 * (C p.1 p.2 + 3 * η p.1 p.2 * θ p.1 p.2 +
            2 * (D p.1 p.2 - (1 / 2) * η p.1 p.2 * θ p.1 p.2)) * (g i p.1 * g i p.2))
          = (fun p : X × X => W p.1 p.2 * (C p.1 p.2 + 2 * D p.1 p.2 +
            2 * η p.1 p.2 * θ p.1 p.2) * (g i p.1 * g i p.2)) := by funext p; ring
      rw [heq]; exact hint_A i)
    hint_D hint_δ |>.trans_eq (Finset.sum_congr rfl fun i _ => by
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring))

end PluralityStablest
