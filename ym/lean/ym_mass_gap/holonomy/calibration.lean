module

public import ym_mass_gap.holonomy.running
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Calibration of the fundamental SU(2) running coefficient.
This computes the coefficient in the running hypothesis. Running itself
is an input, as in WilsonData. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Matrix
namespace YMMassGap.Holonomy

def basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, Complex.I; Complex.I, 0],
    !![0, 1; -1, 0],
    !![Complex.I, 0; 0, -Complex.I]]

def comm (i j : Fin 3) := basis i * basis j - basis j * basis i

theorem normalized (i j : Fin 3) :
    -(basis i * basis j).trace.re = if i=j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [trace,diag_apply,Fin.sum_univ_two,mul_apply,basis,Complex.mul_re]

theorem comm_norm (i j : Fin 3) :
    -(comm i j * comm i j).trace.re = if i=j then 0 else 8 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [trace,diag_apply,Fin.sum_univ_two,mul_apply,comm,basis,
      Complex.mul_re,Complex.mul_im]

def casimir : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, -(comm i j * comm i j).trace.re) / (2 * 3)

theorem casimir_value : casimir = 8 := by
  unfold casimir
  simp_rw [comm_norm]
  norm_num [Fin.sum_univ_three]

theorem coefficient : 2 * (11 * casimir / (48*π^2)) = slope := by
  rw [casimir_value,slope]
  ring

theorem concrete_exponent : 8*slope+1/50 < 3 := by
  have p := Real.pi_gt_d2
  unfold slope
  rw [← lt_sub_iff_add_lt,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

end YMMassGap.Holonomy
