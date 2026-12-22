module

public import MassGap.Feedback.Exchange

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Feedback

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem overlap {τ : X → X} (hm : MeasurePreserving τ μ μ) (he : MeasurableEmbedding τ)
    {W f g : X → ℝ} (hw : ∀ x, 0 ≤ W x) (hg : ∀ x, g (τ x) = g x)
    (hi : Integrable (fun x => W x * (f x - g x)^2) μ)
    (hj : Integrable (fun x => min (W x) (W (τ x)) * (f (τ x) - f x)^2) μ) :
    (∫ x, min (W x) (W (τ x)) * (f (τ x) - f x)^2 ∂μ) ≤
      4 * ∫ x, W x * (f x - g x)^2 ∂μ := by
  let d := fun x => W x * (f x - g x)^2
  have ht : Integrable (fun x => d (τ x)) μ := hm.integrable_comp_of_integrable hi
  have hu : (∫ x, 2*(d (τ x)+d x) ∂μ) = 4*∫ x, d x ∂μ := by
    rw [integral_const_mul,integral_add ht hi,hm.integral_comp he d]
    ring
  refine (integral_mono hj ((ht.add hi).const_mul 2) ?_).trans hu.le
  intro x
  change _ ≤ 2*(d (τ x)+d x)
  dsimp only [d]
  rw [hg]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (W x) (W (τ x))) (sq_nonneg (f x - g x))
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (W x) (W (τ x))) (sq_nonneg (f (τ x) - g x))
  have h₃ := mul_nonneg (le_min (hw x) (hw (τ x))) (sq_nonneg (f (τ x) + f x - 2*g x))
  linarith only [h₁,h₂,h₃]

theorem mirror_overlap {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] (ν : Measure G) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] (x z : G) (c : ℝ) {W f : G → ℝ} (hw : ∀ y, 0 ≤ W y)
    (hi : Integrable (fun y => W y * (f y - c)^2) ν)
    (hj : Integrable (fun y => min (W y) (W (mirror x z y)) * (f (mirror x z y) - f y)^2) ν) :
    (∫ y, min (W y) (W (mirror x z y)) * (f (mirror x z y) - f y)^2 ∂ν) ≤
      4 * ∫ y, W y * (f y - c)^2 ∂ν :=
  overlap (g:=fun _ => c) (mirror_preserves ν x z)
    (((MeasurableEquiv.inv G).trans (MeasurableEquiv.mulLeft x)).trans
      (MeasurableEquiv.mulRight z)).measurableEmbedding hw (fun _ => rfl) hi hj

end YMMassGap.Feedback
