module

public import Gromov.Physics.Defect.All
public import Gromov.Physics.Obstruction.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

open Projected.Channels

theorem estimate {F : Expansion} {k : Fin 10} (h : Regular F) (hw : Weighted F k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
      ∀ x ∈ ball, ‖remPair F (t,r,x)‖ ≤ C*(|weights t k|+|r|) := by
  obtain ⟨g,hg,he⟩ := hw
  have hc : ContinuousOn (fderiv ℝ (remPair F)) patch := fun _ hp =>
    ((smooth h hp).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := patch_compact.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := patch_compact.exists_bound_of_continuousOn
    (hg.comp (show Continuous (fun w : Box => (w.1,w.2.2)) by fun_prop)).continuousOn
  let K := max 1 (max C D)
  have hcK : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hdK : D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,fun t r ht hr x hx => ?_⟩
  have hsub : slice x ⊆ patch := by
    rintro ⟨a,b,c⟩ ⟨ha,hb,hc'⟩
    change c = x at hc'
    subst c
    exact ⟨ha,hb,hx⟩
  have hcv : Convex ℝ (slice x) := (convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_singleton _))
  have hs : (t,0,x) ∈ slice x := ⟨abs_le.mp ht,by norm_num [Set.mem_Icc],rfl⟩
  have hm := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (smooth h (hsub hp)).differentiableAt (by simp))
    (fun p hp => (hC p (hsub hp)).trans hcK) hs
    (show (t,r,x) ∈ slice x from ⟨abs_le.mp ht,abs_le.mp hr,rfl⟩)
  have hd : ‖((t,r,x) : Box) - (t,0,x)‖ = |r| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rw [hd] at hm
  have hl : ‖remPair F (t,0,x)‖ ≤ K*|weights t k| := by
    rw [at_zero,he,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD _ (hsub hs)).trans hdK) (abs_nonneg _)
  rw [mul_add,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hm hl)

theorem all_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 → ∀ x ∈ ball, ∀ k,
      ‖remPair (Frames.frame k) (t,r,x)‖ ≤ C*(|weights t k|+|r|) := by
  choose D hd hh using fun k => estimate (Frames.regular k) (weighted k)
  obtain ⟨C,hc⟩ := (Set.finite_range D).bddAbove
  refine ⟨C,(hd 0).trans (hc (Set.mem_range_self _)),fun t r ht hr x hx k => ?_⟩
  exact (hh k t r ht hr x hx).trans
    (mul_le_mul_of_nonneg_right (hc (Set.mem_range_self _)) (by positivity))

end Gromov.Physics.Defect
