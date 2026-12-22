module

public import Gromov.Physics.Sobolev.Ray
public import Gromov.Physics.Sobolev.Control

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Physics.Dilation (insert)

abbrev μI : Measure ℝ := volume.restrict (Set.Ioc 0 1)

def factor : ℝ := 20 * size / (μB.real Set.univ)

theorem volume_pos : 0 < μB.real Set.univ := by
  rw [Measure.real,μB,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos unitBall_volume_pos.ne' unitBall_volume_lt_top.ne

theorem factor_nonneg : 0 ≤ factor :=
  div_nonneg (mul_nonneg (by norm_num) size_nonneg) volume_pos.le

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integrable (f : CcInfB V) (x : E) :
    Integrable (Function.uncurry (fun y s => ‖radial f.1 x shift s y‖)) (μB.prod μI) := by
  let G := Function.uncurry (fun y s => ‖radial f.1 x shift s y‖)
  have hc : Continuous G := by
    have hh := (CcInfB.contDiff f).continuous
    unfold G Function.uncurry radial
    fun_prop
  rw [μB,μI,Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact
    ((closedBallE_isCompact 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
    (Set.prod_mono unitBall_subset_closedBallE_one Set.Ioc_subset_Icc_self)

theorem sup [CompleteSpace V] (f : CcInfB V) {x : E} (hx : x ∈ ball) :
    ‖f.1 x‖ ≤ factor * lpNorm (jac f).1 4 volume := by
  let g (y : E) (s : ℝ) := ‖radial (jac f).1 x shift s y‖
  let b := lpNorm (jac f).1 4 volume
  have hi : Integrable (Function.uncurry g) (μB.prod μI) := integrable (jac f) x
  have hI : μI.real Set.univ = 1 := by simp [Measure.real,μI]
  have hu : μB.real Set.univ * ‖f.1 x‖ ≤ 20 * (b * size) := by
    calc
      _ = ∫ _y, ‖f.1 x‖ ∂μB := by rw [integral_const,smul_eq_mul]
      _ ≤ ∫ y, 20 * ∫ s, g y s ∂μI ∂μB := by
        apply integral_mono_ae (integrable_const _) (hi.integral_prod_left.const_mul _)
        filter_upwards [ae_restrict_mem unitBall_measurableSet] with y hy
        exact ray_bound f hx (unitBall_subset_closedBallE_one hy)
      _ = 20 * (∫ s, ∫ y, g y s ∂μB ∂μI) := by
        rw [integral_const_mul,integral_integral_swap hi]
      _ ≤ 20 * ∫ _s, b * size ∂μI :=
        mul_le_mul_of_nonneg_left (integral_mono hi.integral_prod_right
          (integrable_const _) (radial_bound (jac f) x shift)) (by norm_num)
      _ = _ := by rw [integral_const,hI,one_smul]
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ volume_pos]
  convert hu using 1 <;> ring

def supConst := factor * (sconst D * 9)
theorem sup_nonneg : 0 ≤ supConst :=
  mul_nonneg factor_nonneg (mul_nonneg spos (by norm_num))

theorem h_sup (v : Tests) {x : E} (hx : x ∈ ball) :
    ‖field v.1 x‖ ≤ supConst * ‖Dilation.insert v‖ :=
  (sup (mat v.1) hx).trans (by
    unfold supConst
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_four v) factor_nonneg)

end Gromov.Physics.Sobolev
