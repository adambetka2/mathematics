module

public import MassGap.Feedback.Localized

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (K : Submodule ℝ H) [K.HasOrthogonalProjection] {ι : Type*}

theorem sum_innovations (f : H) (s : Finset ι) (g : ι → H)
    (hz : ∀ i ∈ s, ∀ b ∈ K, ⟪b,g i⟫ = 0)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i,g j⟫ = 0)
    (hp : ∀ i ∈ s, ⟪f,g i⟫ = ‖g i‖^2) :
    ∑ i ∈ s, ‖g i‖^2 ≤ flexibility K f := by
  classical
  have ha : ⟪f-K.starProjection f,∑ i ∈ s, g i⟫ = ∑ i ∈ s, ‖g i‖^2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sub_left,hp i hi,hz i hi _ (fitted K f),sub_zero]
  have hb : ‖∑ i ∈ s, g i‖^2 = ∑ i ∈ s, ‖g i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j hj h => ho i hi j hj (Ne.symm h)),
        real_inner_self_eq_norm_sq]
  have hc := sq_nonneg ‖f-K.starProjection f - ∑ i ∈ s, g i‖
  rw [norm_sub_sq_real,ha,hb] at hc
  unfold flexibility
  linarith only [hc]

theorem summed_exchange (f : H) (s : Finset ι) (g : ι → H)
    (hz : ∀ i ∈ s, ∀ b ∈ K, ⟪b,g i⟫ = 0)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i,g j⟫ = 0)
    (hp : ∀ i ∈ s, ⟪f,g i⟫ = ‖g i‖^2)
    (h : ℝ) (w D : ι → ℝ)
    (hl : ∀ i ∈ s, Real.exp (-(2*h*w i))*D i ≤ 4*‖g i‖^2) :
    ∑ i ∈ s, Real.exp (-(2*h*w i))*D i ≤ 4*flexibility K f := by
  refine (Finset.sum_le_sum hl).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_innovations K f s g hz ho hp) (by norm_num)

end YMMassGap.Feedback
