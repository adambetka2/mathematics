module

public import Gromov.Physics.Einstein.FlatCorrection.Spaces

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev ball := closedBallE 1
abbrev μB := (volume : Measure (Vec 3)).restrict unitBall

variable {A : Vec 3 → E →L[ℝ] F}

theorem multiplier_exists (ha : ContinuousOn A ball) :
    ∃ T : L2B E →L[ℝ] L2B F, ∀ u, (T u : Vec 3 → F) =ᵐ[μB] (fun x => A x (u x)) := by
  obtain ⟨C, hC⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn ha
  have hb (u : L2B E) : ∀ᵐ x ∂μB, ‖A x (u x)‖ ≤ C * ‖u x‖ := by
    filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hC x (unitBall_subset_closedBallE_one hx)) (norm_nonneg _))
  have hl (u : L2B E) : MemLp (fun x => A x (u x)) 2 μB := by
    apply MemLp.of_le_mul (Lp.memLp u) _ (hb u)
    have hcont : Continuous fun p : (E →L[ℝ] F) × E => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact hcont.comp_aestronglyMeasurable
      (((ha.mono unitBall_subset_closedBallE_one).aestronglyMeasurable
        unitBall_measurableSet).prodMk (Lp.aestronglyMeasurable u))
  let T (u : L2B E) := (hl u).toLp (fun x => A x (u x))
  have ht (u : L2B E) : (T u : Vec 3 → F) =ᵐ[μB] fun x => A x (u x) :=
    MemLp.coeFn_toLp (hl u)
  let L : L2B E →ₗ[ℝ] L2B F :=
    { toFun := T
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [ht (u+v), Lp.coeFn_add u v, Lp.coeFn_add (T u) (T v), ht u, ht v]
          with x h1 h2 h3 h4 h5
        rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,map_add]
      map_smul' := by
        intro c u
        change T (c • u) = c • T u
        apply Lp.ext
        filter_upwards [ht (c • u), Lp.coeFn_smul c u, Lp.coeFn_smul c (T u), ht u]
          with x h1 h2 h3 h4
        rw [h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,map_smul] }
  have hn (u : L2B E) : ‖L u‖ ≤ C * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht u, hb u] with x h1 h2
    exact (congrArg norm h1).le.trans h2
  exact ⟨L.mkContinuous C hn, ht⟩

def multiply (A : Vec 3 → E →L[ℝ] F) : L2B E →L[ℝ] L2B F := by
  classical
  exact if h : ContinuousOn A ball then (multiplier_exists h).choose else 0

theorem multiply_ae (ha : ContinuousOn A ball) (u : L2B E) :
    (multiply A u : Vec 3 → F) =ᵐ[μB] fun x => A x (u x) := by
  rw [multiply, dite_eq_left ha]
  exact (multiplier_exists ha).choose_spec u

theorem multiply_le (ha : ContinuousOn A ball) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ ball, ‖A x‖ ≤ C) : ‖multiply A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae ha u, ae_restrict_mem unitBall_measurableSet] with x hh hx
  rw [hh]
  exact ((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb x (unitBall_subset_closedBallE_one hx)) (norm_nonneg _))

end Gromov.Physics.Shrinking
