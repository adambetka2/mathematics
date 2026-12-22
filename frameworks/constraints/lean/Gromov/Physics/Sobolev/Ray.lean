module

public import Gromov.Physics.Sobolev.Rescale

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def shift : E := fun _ => 4

omit [CompleteSpace V] in
theorem at_end (f : CcInfB V) {x y : E} (hx : x ∈ ball) (hy : y ∈ ball) :
    f.1 (x+(shift+y)) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have he := (mem_unitBall_iff_euclNorm _).mp (CcInfB.tsupport_subset f hm)
  have hi := (le_abs_self _).trans ((coord_abs_le_euclNorm (x+(shift+y)) 0).trans he.le)
  change x 0 + (4 + y 0) ≤ 1 at hi
  linarith [(abs_le.mp ((coord_abs_le_euclNorm x 0).trans hx)).1,
    (abs_le.mp ((coord_abs_le_euclNorm y 0).trans hy)).1]

theorem speed_bound {y : E} (hy : y ∈ ball) : ‖shift+y‖ ≤ 5 := by
  have hc : ‖shift‖ ≤ 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    norm_num [shift]
  have hv : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    (coord_abs_le_euclNorm y i).trans hy
  linarith [norm_add_le shift y]

theorem ray_bound (f : CcInfB V) {x y : E} (hx : x ∈ ball) (hy : y ∈ ball) :
    ‖f.1 x‖ ≤ 20 * ∫ s in Set.Ioc (0:ℝ) 1, ‖radial (jac f).1 x shift s y‖ := by
  let v := shift+y
  let z (s : ℝ) := x + s^4 • v
  let g (s : ℝ) := (fderiv ℝ f.1 (z s)) ((4*s^3) • v)
  have hz : Continuous z := by unfold z; fun_prop
  have hD : Continuous (fderiv ℝ f.1) := (CcInfB.contDiff (jac f)).continuous
  have hg : Continuous g := (hD.comp hz).clm_apply (by fun_prop)
  have hd (s : ℝ) : HasDerivAt (f.1 ∘ z) (g s) s := by
    have hh : HasDerivAt z ((4*s^3) • v) s := by
      simpa [z] using (((hasDerivAt_pow 4 s).smul_const v).const_add x)
    exact ((CcInfB.contDiff f).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hh
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hg.intervalIntegrable (0:ℝ) 1)
  have h1 : f.1 (z 1) = 0 := by simpa [z,v] using at_end f hx hy
  have h0 : z 0 = x := by simp [z]
  rw [intervalIntegral.integral_of_le zero_le_one,Function.comp_apply,Function.comp_apply,h1,h0,
    zero_sub] at he
  let q (s : ℝ) := radial (jac f).1 x shift s y
  have hq : Continuous q := by
    change Continuous (fun s : ℝ => s^3 • fderiv ℝ f.1 (z s))
    exact (by fun_prop : Continuous (fun s : ℝ => s^3)).smul (hD.comp hz)
  calc
    ‖f.1 x‖ = ‖∫ s in Set.Ioc (0:ℝ) 1, g s‖ := by rw [he,norm_neg]
    _ ≤ _ := (norm_integral_le_integral_norm _).trans (by
      rw [← integral_const_mul]
      refine integral_mono hg.norm.integrableOn_Ioc
        (hq.norm.const_mul 20).integrableOn_Ioc fun s => ?_
      have ht := (fderiv ℝ f.1 (z s)).le_opNorm v
      change ‖fderiv ℝ f.1 (z s) ((4*s^3) • v)‖ ≤ 20 * ‖s^3 • fderiv ℝ f.1 (z s)‖
      rw [map_smul,norm_smul,norm_smul,norm_mul,show ‖(4:ℝ)‖ = 4 by norm_num]
      calc
        _ ≤ 4 * ‖s^3‖ * (‖fderiv ℝ f.1 (z s)‖ * 5) := by
          exact mul_le_mul_of_nonneg_left (ht.trans
            (mul_le_mul_of_nonneg_left (speed_bound hy) (norm_nonneg _))) (by positivity)
        _ = _ := by ring)

end Gromov.Physics.Sobolev
