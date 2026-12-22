module

public import Gromov.Physics.Dilation.Bundle

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature

open Metric
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def residual (F : V → W) (a z : V) := F (a+z) - F a - fderiv ℝ F a z

theorem uniform [ProperSpace V] {K U : Set V} {F : V → W}
    (hK : IsCompact K) (hU : IsOpen U) (hu : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ a ∈ K,
      (∀ z, ‖z‖ ≤ δ → a+z ∈ U) ∧
      ∀ z w, ‖z‖ ≤ δ → ‖w‖ ≤ δ →
        ‖residual F a z - residual F a w‖ ≤ C * max ‖z‖ ‖w‖ * ‖z-w‖ := by
  obtain ⟨δ,hδ,hi⟩ := hK.exists_cthickening_subset_open hU hu
  have hd {x} (hx : x ∈ cthickening δ K) := hF.contDiffAt (hU.mem_nhds (hi hx))
  have hd' {x} (hx : x ∈ cthickening δ K) := (hd hx).fderiv_right (m := ∞) (by simp)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (cthickening δ K) := fun x hx =>
    ((hd' hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F)) hc
  refine ⟨δ,max C 1,hδ,by positivity,fun a ha => ?_⟩
  have hs := closedBall_subset_cthickening ha δ
  have hmem {z : V} {d : ℝ} (hz : ‖z‖ ≤ d) : a+z ∈ closedBall a d := by
    simpa [mem_closedBall,dist_eq_norm] using hz
  refine ⟨fun z hz => hi (hs (hmem hz)), fun z w hz hw => ?_⟩
  let d := max ‖z‖ ‖w‖
  have hsub := closedBall_subset_closedBall (x := a) (show d ≤ δ from max_le hz hw)
  have hb (x) (hx : x ∈ closedBall a d) : ‖fderiv ℝ F x - fderiv ℝ F a‖ ≤ max C 1 * d := by
    have H := (convex_closedBall a δ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hd' (hs hy)).differentiableAt (by simp))
      (fun y hy => hC y (hs hy)) (mem_closedBall_self hδ.le) (hsub hx)
    exact H.trans (mul_le_mul (le_max_left _ _)
      (by simpa [mem_closedBall,dist_eq_norm] using hx) (norm_nonneg _) (by positivity))
  have H := (convex_closedBall a d).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hd (hs (hsub hy))).differentiableAt (by simp))
    hb (hmem (le_max_right ‖z‖ ‖w‖)) (hmem (le_max_left ‖z‖ ‖w‖))
  rw [add_sub_add_left_eq_sub,map_sub] at H
  unfold residual
  convert H using 2
  abel

end Gromov.Physics.Dilation
