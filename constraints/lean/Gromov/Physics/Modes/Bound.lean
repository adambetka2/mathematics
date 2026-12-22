module

public import Gromov.Physics.Modes.Concentrate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

theorem val_bound (n : ℕ) (h : Test) :
    ‖embedL2R3 (copy (a_ge n) (a n)⁻¹ h)‖ ≤ ‖embedL2R3 h‖ := by
  have hp := a_pos n
  rw [norm_copy (a_ge n) (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
    ((inv_le_one_of_one_le₀ (a_ge n)).trans (one_le_pow₀ (a_ge n))))

theorem grad_bound (n : ℕ) (h : Test) (i : Fin 3) :
    ‖embedL2R3 (pderivCcInfB i (copy (a_ge n) (a n)⁻¹ h))‖ ≤
    ‖embedL2R3 (pderivCcInfB i h)‖ := by
  have hp := a_pos n
  rw [copy_derivative,norm_copy (a_ge n) (by positivity)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [show (a n)⁻¹ * (a n)^2 / (a n)^3 = ((a n)⁻¹)^2 by field_simp]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (a_ge n))

theorem hess_size (n : ℕ) (h : Test) (i j : Fin 3) :
    ‖embedL2R3 (pderivCcInfB j (pderivCcInfB i (copy (a_ge n) (a n)⁻¹ h)))‖ =
    ‖embedL2R3 (pderivCcInfB j (pderivCcInfB i h))‖ := by
  have hp := a_pos n
  rw [copy_derivative,copy_derivative,norm_copy (a_ge n) (by positivity)]
  rw [show (a n)⁻¹ * (a n)^2 * (a n)^2 / (a n)^3 = 1 by field_simp,one_mul]

theorem uniform (h : Test) (n : ℕ) : ‖sequence h n‖ ≤ ‖embedH02 h‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖embedH2 (copy (a_ge n) (a n)⁻¹ h)‖ ≤ ‖embedH2 h‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [H2Space.norm_sq_eq,H2Space.norm_sq_eq]
    refine add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (val_bound n h) _)
      (sum_le_sum fun i _ => ?_)) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    · exact pow_le_pow_left₀ (norm_nonneg _) (grad_bound n h i) _
    · exact le_of_eq (congrArg (fun r : ℝ => r^2) (hess_size n h i j))
  · change ‖embedH01 (0 : Test)‖ ≤ _
    rw [map_zero,norm_zero]
    exact norm_nonneg _

end Gromov.Physics.Modes
