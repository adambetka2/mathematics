module

public import MassGap.Feedback.Bridge
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable {Ω : Type*} {boundary : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [hm : Fact (boundary ≤ m)]

def residual (B : MeasurableSpace Ω) [hb : Fact (B ≤ m)] (x : Lp ℝ 2 μ) : ℝ :=
  ‖x - (condExpL2 ℝ ℝ hb.out x : Lp ℝ 2 μ)‖^2

theorem residual_eq (x : Lp ℝ 2 μ) :
    residual boundary x = flexibility (lpMeas ℝ ℝ boundary 2 μ) x := rfl

theorem physical {S : Spectrum} {h η : ℝ}
    (B : Path S (lpMeas ℝ ℝ boundary 2 μ) h) (hh : 0 < h) (hi : 0 < η) (hl : η < 1)
    (hr : ∃ᶠ t in atTop, ∃ ht : S.cut < t, η ≤ residual boundary (B t ht).mid) :
    Real.log ((1+η)/(1-η))/(2*h) ≤ S.edge :=
  detector B hh hr hi hl

theorem zero_limit {S : Spectrum} {h : ℝ}
    (B : Path S (lpMeas ℝ ℝ boundary 2 μ) h) (hh : 0 < h) (hz : S.edge = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ ht : S.cut < t, residual boundary (B t ht).mid < ε :=
  free_edge B hh hz he

theorem twins (x y : Lp ℝ 2 μ)
    (he : condExpL2 ℝ ℝ hm.out x = condExpL2 ℝ ℝ hm.out y)
    (hu : ‖x‖ = ‖y‖)
    (hi : ⟪x - (condExpL2 ℝ ℝ hm.out x : Lp ℝ 2 μ),
             y - (condExpL2 ℝ ℝ hm.out y : Lp ℝ 2 μ)⟫ = 0) :
    ‖x-y‖^2 = 2*residual boundary x := by
  let K := lpMeas ℝ ℝ boundary 2 μ
  have : K.HasOrthogonalProjection := by unfold K; infer_instance
  have hc : K.starProjection x = K.starProjection y :=
    congrArg (fun z : K => (z : Lp ℝ 2 μ)) he
  have hx := split K x
  have hy := split K y
  rw [hc,hu] at hx
  have hs : (x-K.starProjection x) - (y-K.starProjection y) = x-y := by rw [hc]; abel
  change ⟪x-K.starProjection x,y-K.starProjection y⟫ = 0 at hi
  rw [← hs,norm_sub_sq_real,hi,residual_eq]
  change ‖x-K.starProjection x‖^2 - 2*0 + ‖y-K.starProjection y‖^2 =
    2*flexibility K x
  unfold flexibility at *
  linarith

end YMMassGap.Feedback
