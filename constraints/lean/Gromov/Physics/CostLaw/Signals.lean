module

public import Gromov.Physics.CostLaw.Examples

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

variable {f : Y} {s t : ℝ}

theorem inner_signal (hf : data f = innerRows) (hs : 0 < s) (ht : |t| ≤ 1) (i : Fin 10) :
    s^8 * Q t (s^2) f i = if i = 6 then s^2/(|t|+s^2) else 0 := by
  rw [scaled hs ht, hf, innerRows, poly_one]
  fin_cases i <;> norm_num [addr,denom,MomentTable.power]
  field_simp

theorem middle_signal (hf : data f = middleRows) (hs : 0 < s) (ht : |t| ≤ 1) (i : Fin 10) :
    s^5 * Q t (s^2) f i = if i = 8 then s*t/(|t|^2+s^2)
      else if i = 1 then s/(1+s^2) else if i = 3 then 2*s/(1+s^2) else 0 := by
  rw [scaled hs ht,hf,middleRows,poly_add,poly_add,poly_one,poly_one,poly_one]
  fin_cases i <;> norm_num [addr,denom,MomentTable.power] <;> field_simp

theorem outer_signal (hf : data f = outerRows) (hs : 0 < s) (ht : |t| ≤ 1) (i : Fin 10) :
    s^2 * Q t (s^2) f i = if i = 4 then t/(1+s^2) else 0 := by
  rw [scaled hs ht,hf,outerRows,poly_one]
  fin_cases i <;> norm_num [addr,denom,MomentTable.power]
  field_simp

theorem signal_le (d : ℕ) (f : Y) (hs : 0 < s) (t : ℝ) (i : Fin 10) :
    |s^d*Q t (s^2) f i| ≤ s^d * profile t (s^2) f := by
  rw [abs_mul,abs_pow,abs_of_pos hs,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
    (le_add_of_nonneg_left (norm_nonneg f))) (by positivity)

theorem inner_peak (hf : data f = innerRows) (hs : 0 < s) :
    1/2 ≤ s^8 * profile 0 (s^2) f := by
  have he := signal_le 8 f hs 0 6
  rw [inner_signal hf hs (by norm_num)] at he
  norm_num [div_self (by positivity : s^2 ≠ 0)] at he
  linarith

theorem middle_peak (hf : data f = middleRows) (hs : 0 < s) (hs' : s ≤ 1) :
    1/2 ≤ s^5 * profile s (s^2) f := by
  have he := signal_le 5 f hs s 8
  rw [middle_signal hf hs (by rw [abs_of_pos hs]; exact hs')] at he
  rw [ite_eq_left rfl,abs_of_pos hs,abs_of_pos (by positivity : 0 < s*s/(s^2+s^2))] at he
  exact le_trans (le_of_eq (by field_simp; ring)) he

theorem outer_peak (hf : data f = outerRows) (hs : 0 < s) (hs' : s ≤ 1) :
    1/2 ≤ s^2 * profile 1 (s^2) f := by
  have he := signal_le 2 f hs 1 4
  rw [outer_signal hf hs (by norm_num),ite_eq_left rfl,abs_of_pos (by positivity : 0 < 1/(1+s^2))] at he
  exact le_trans ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith)) he

end Gromov.Physics.CostLaw
