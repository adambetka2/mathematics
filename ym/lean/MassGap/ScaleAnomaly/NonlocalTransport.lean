module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Real

namespace YMMassGap.ScaleAnomaly.NonlocalTransport

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem skew_transport_net_zero
    {W α : X → X → ℝ}
    (hW : ∀ x y, W x y = W y x)
    (hα : ∀ x y, α x y = -α y x)
    (hint : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2) (μ.prod μ)) :
    ∫ x, (∫ y, W x y * α x y ∂μ) ∂μ = 0 := by
  have hswap : ∫ x, (∫ y, W x y * α x y ∂μ) ∂μ = ∫ y, (∫ x, W x y * α x y ∂μ) ∂μ :=
    integral_integral_swap hint
  have hneg : ∫ y, (∫ x, W x y * α x y ∂μ) ∂μ = -(∫ x, (∫ y, W x y * α x y ∂μ) ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hW x y, hα x y]; ring
  linarith

theorem nonlocal_curvature_rebalancing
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
  · have hzero := skew_transport_net_zero hW hα hWα_int
    have hshift : Integrable (fun x => 2 * ∫ y, W x y * α x y ∂μ) μ :=
      hWα_int.integral_prod_left.const_mul 2
    rw [integral_add hV₀_int hshift, integral_const_mul, hzero]
    ring
  · intro g hint1 hV₀g
    have hint2 : Integrable (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) (μ.prod μ) := by
      have heq : (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2)
          = (fun p : X × X => -(W p.2 p.1 * α p.2 p.1 * g p.2 ^ 2)) := by
        funext p; rw [hW p.1 p.2, hα p.1 p.2]; ring
      rw [heq]; exact hint1.swap.neg
    have hint_diff : Integrable
        (fun p : X × X => W p.1 p.2 * α p.1 p.2 * (g p.1 ^ 2 - g p.2 ^ 2)) (μ.prod μ) := by
      have heq : (fun p : X × X => W p.1 p.2 * α p.1 p.2 * (g p.1 ^ 2 - g p.2 ^ 2))
          = (fun p : X × X => W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2
                            - W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) := by funext p; ring
      rw [heq]; exact hint1.sub hint2
    have hcons :
        ∫ x, (∫ y, W x y * α x y * (g x ^ 2 - g y ^ 2) ∂μ) ∂μ
        = 2 * ∫ x, (∫ y, W x y * α x y ∂μ) * g x ^ 2 ∂μ := by
      have hprod :
          ∫ x, (∫ y, W x y * α x y * (g x ^ 2 - g y ^ 2) ∂μ) ∂μ
          = ∫ p : X × X, (W p.1 p.2 * α p.1 p.2 * g p.1 ^ 2
                        - W p.1 p.2 * α p.1 p.2 * g p.2 ^ 2) ∂(μ.prod μ) := by
        refine (integral_prod _ hint_diff).symm.trans ?_
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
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
    have hshift_g : Integrable (fun x => 2 * ((∫ y, W x y * α x y ∂μ) * g x ^ 2)) μ := by
      have := hint1.integral_prod_left.const_mul 2
      simpa only [integral_mul_const] using this
    have heq : (fun x => (V₀ x + 2 * ∫ y, W x y * α x y ∂μ) * g x ^ 2)
        = (fun x => V₀ x * g x ^ 2 + 2 * ((∫ y, W x y * α x y ∂μ) * g x ^ 2)) := by
      funext x; ring
    rw [heq, integral_add hV₀g hshift_g, integral_const_mul, hcons]

theorem indefinite_curvature_rebalanced_positive {V_UV V_IR : ℝ}
    (havg : 0 < V_UV + V_IR) :
    let V₀ : Bool → ℝ := fun b => if b then V_IR else V_UV
    ∃ α : Bool → Bool → ℝ,
      (∀ x y, α x y = -α y x) ∧
      let V_eff : Bool → ℝ := fun x => V₀ x + 2 * (α x false + α x true)
      (V_eff false + V_eff true = V₀ false + V₀ true) ∧
      (∀ x, 0 < V_eff x) := by
  dsimp only
  let c : ℝ := (V_UV - V_IR) / 4
  let α : Bool → Bool → ℝ := fun x y =>
    if x = y then 0 else if x then c else -c
  refine ⟨α, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [α]
  · simp [α, c]; ring
  · intro x
    cases x <;> simp [α, c] <;> linarith

theorem nonlocal_doob_dirichlet_eq
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ)
      = -(1 / 2 : ℝ) * ∫ p : X × X,
          W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2 ∂(μ.prod μ) := by
  have hint_Wfh2 : Integrable (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) := by
    have heq : (fun p : X × X => W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
        = (fun p : X × X => W p.2 p.1 * (h p.1 / h p.2) * f p.2 ^ 2) := by
      funext p; rw [hW_sym p.1 p.2]
    rw [heq]; exact hint_Wfh.swap
  have hpt : (fun p : X × X => W p.1 p.2 * h p.1 * h p.2 * (f p.1 / h p.1 - f p.2 / h p.2) ^ 2)
      = (fun p : X × X => (W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
                        + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2)
                        - 2 * (W p.1 p.2 * (f p.1 * f p.2))) := by
    funext p
    have hx : h p.1 ≠ 0 := ne_of_gt (hh_pos p.1)
    have hy : h p.2 ≠ 0 := ne_of_gt (hh_pos p.2)
    field_simp [hx, hy]; ring
  have hadd : Integrable
      (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2
                      + W p.1 p.2 * (h p.1 / h p.2) * f p.2 ^ 2) (μ.prod μ) :=
    hint_Wfh.add hint_Wfh2
  rw [hpt, integral_sub hadd (hint_Wff.const_mul 2),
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
  rw [hI1, hI2, hI3]; ring

theorem nonlocal_doob_dirichlet_nonpos
    {W : X → X → ℝ} {h κ f : X → ℝ}
    (hW_sym : ∀ x y, W x y = W y x)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hh_pos : ∀ x, 0 < h x)
    (hκ_def : ∀ x, κ x * h x = ∫ y, W x y * h y ∂μ)
    (hint_Wff : Integrable (fun p : X × X => W p.1 p.2 * (f p.1 * f p.2)) (μ.prod μ))
    (hint_Wfh : Integrable (fun p : X × X => W p.1 p.2 * (h p.2 / h p.1) * f p.1 ^ 2) (μ.prod μ)) :
    (∫ x, (∫ y, W x y * f x * f y ∂μ) ∂μ) - (∫ x, κ x * f x ^ 2 ∂μ) ≤ 0 := by
  rw [nonlocal_doob_dirichlet_eq hW_sym hh_pos hκ_def hint_Wff hint_Wfh]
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

end YMMassGap.ScaleAnomaly.NonlocalTransport
