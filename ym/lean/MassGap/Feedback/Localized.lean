module

public import MassGap.Feedback.Overlap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.Feedback

variable {G : Type*} [Group G]

def reference (p : G → ℝ) (s : ℝ) (x z y : G) := s * (p (x⁻¹*y)*p (y⁻¹*z))

theorem local_share {p : G → ℝ} (hc : ∀ a g, p (g⁻¹*a*g) = p a)
    {x z : G} {s h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    {W : G → ℝ} (hn : ∀ y, 0 ≤ W y)
    (bounds : ∀ y, exp (-(2*h*w))*reference p s x z y ≤ W y ∧
                   W y ≤ reference p s x z y) (y : G) :
    exp (-(2*h*w))*W y ≤ min (W y) (W (mirror x z y)) ∧
    exp (-(2*h*w))*W (mirror x z y) ≤ min (W y) (W (mirror x z y)) := by
  have he : reference p s x z (mirror x z y) = reference p s x z y := by
    unfold reference
    rw [heat_exchange hc]
  have hi (u : G) : exp (-(2*h*w))*W u ≤ W u :=
    mul_le_of_le_one_left (hn u) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hj (u : G) := mul_le_mul_of_nonneg_left (bounds u).2 (exp_pos (-(2*h*w))).le
  have hl := (bounds (mirror x z y)).1
  have hu := hj (mirror x z y)
  rw [he] at hl hu
  exact ⟨le_min (hi y) ((hj y).trans hl),le_min (hu.trans (bounds y).1) (hi _)⟩

theorem local_exchange [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {p : G → ℝ} (hc : ∀ a g, p (g⁻¹*a*g) = p a)
    {x z : G} {s h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    {W : G → ℝ} (hn : ∀ y, 0 ≤ W y)
    (bounds : ∀ y, exp (-(2*h*w))*reference p s x z y ≤ W y ∧
                   W y ≤ reference p s x z y)
    {f : G → ℝ} (c : ℝ)
    (hi : Integrable (fun y => W y * (f y - c)^2) μ)
    (hj : Integrable (fun y => min (W y) (W (mirror x z y)) * (f (mirror x z y) - f y)^2) μ)
    (hr : Integrable (fun y => W y * (f (mirror x z y) - f y)^2) μ) :
    exp (-(2*h*w)) * (∫ y, W y * (f (mirror x z y) - f y)^2 ∂μ) ≤
      4 * ∫ y, W y * (f y - c)^2 ∂μ := by
  rw [← integral_const_mul]
  refine (integral_mono (hr.const_mul _) hj ?_).trans (mirror_overlap μ x z c hn hi hj)
  intro y
  change exp _ * (W y * (f (mirror x z y) - f y)^2) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (local_share hc hh hw hn bounds y).1 (sq_nonneg _)

theorem local_oscillation {X ι : Type*} (P : Finset ι) {U : ι → X → ℝ} {w : ι → ℝ}
    (hw : ∀ i ∈ P, ∀ x y, U i x - U i y ≤ w i) (x y : X) :
    (∑ i ∈ P, U i x) - (∑ i ∈ P, U i y) ≤ ∑ i ∈ P, w i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => hw i hi x y

end YMMassGap.Feedback
