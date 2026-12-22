module

public import Gromov.Physics.Defect.Jets
public import Gromov.Physics.Frames.Mode6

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

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private def grad1 : Frames.Field (Vec 3) := fun _ _ => ![0, -2/3, 1/3]
private def h1 : Frames.Field (SMat 3) := fun _ _ => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
private def z1 : Frames.Field (SMat 3) := fun _ _ => ![![0, 1/3, 0], ![-1/3, 0, 0], ![0, 0, 0]]

private lemma grad1_eq (t : ℝ) (x : Vec 3) (a : Fin 3) :
    pderiv a (f6.n1 t) x = grad1 t x a := by
  simp only [f6]
  simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const]
  fin_cases a <;> simp [grad1] <;> (try left) <;> ring

private lemma h1_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    hes f6.n1 t x a b = h1 t x a b := by
  change pderiv a (fun y => pderiv b (f6.n1 t) y) x = _
  simp only [grad1_eq]
  fin_cases b <;> simp [grad1] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [h1] <;> (try left) <;> ring

private lemma z1_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    jac f6.v1 t x a b = z1 t x a b := by
  unfold jac
  fin_cases b <;> simp [f6] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [z1] <;> (try left) <;> ring

private def grad2 : Frames.Field (Vec 3) := fun _ x => ![2*(x 1)/3 + 2*(x 2)/3, 2*(x 0)/3, 2*(x 0)/3]
private def h2 : Frames.Field (SMat 3) := fun _ _ => ![![0, 2/3, 2/3], ![2/3, 0, 0], ![2/3, 0, 0]]
private def z2 : Frames.Field (SMat 3) := fun _ x => ![![0, 0, 0], ![0, -4*(x 1)/3 + 2*(x 2)/3, 2*(x 1)/3 - (x 2)/3], ![0, 2*(x 1)/3 - (x 2)/3, -(x 1)/3 + (x 2)/6]]

private lemma grad2_eq (t : ℝ) (x : Vec 3) (a : Fin 3) :
    pderiv a (f6.n2 t) x = grad2 t x a := by
  simp only [f6]
  simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const]
  fin_cases a <;> simp [grad2] <;> (try left) <;> ring

private lemma h2_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    hes f6.n2 t x a b = h2 t x a b := by
  change pderiv a (fun y => pderiv b (f6.n2 t) y) x = _
  simp only [grad2_eq]
  fin_cases b <;> simp [grad2] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [h2] <;> (try left) <;> ring

private lemma z2_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    jac f6.v2 t x a b = z2 t x a b := by
  unfold jac
  fin_cases b <;> simp [f6] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [z2] <;> (try left) <;> ring

private def grad3 : Frames.Field (Vec 3) := fun t x => ![2*t*(x 1)*(x 2)/9 - 2*(x 0)*(x 2)/3, 2*t*(x 0)*(x 2)/9 - 5*(x 1)^2/3 + 7*(x 1)*(x 2)/3 - 5*(x 2)^2/12, 2*t*(x 0)*(x 1)/9 - (x 0)^2/3 + 7*(x 1)^2/6 - 5*(x 1)*(x 2)/6 + 5*(x 2)^2/24]
private def h3 : Frames.Field (SMat 3) := fun t x => ![![-2*(x 2)/3, 2*t*(x 2)/9, 2*t*(x 1)/9 - 2*(x 0)/3], ![2*t*(x 2)/9, -10*(x 1)/3 + 7*(x 2)/3, 2*t*(x 0)/9 + 7*(x 1)/3 - 5*(x 2)/6], ![2*t*(x 1)/9 - 2*(x 0)/3, 2*t*(x 0)/9 + 7*(x 1)/3 - 5*(x 2)/6, -5*(x 1)/6 + 5*(x 2)/12]]
private def z3 : Frames.Field (SMat 3) := fun t x => ![![4*t*(x 1)*(x 2)/9 - 2*t*(x 2)^2/9, -2*t*(x 0)*(x 2)/9 + 2*(x 1)^2/3 + 4*(x 1)*(x 2)/3 - 5*(x 2)^2/6, -2*t*(x 0)*(x 1)/9 + 2*t*(x 0)*(x 2)/9 - 4*(x 1)^2/3 + (x 1)*(x 2)/3 + (x 2)^2/6], ![4*t*(x 0)*(x 2)/9 - 2*(x 1)^2/3 + (x 2)^2/6, -2*t*(x 1)*(x 2)/3 + 2*t*(x 2)^2/9 + 4*(x 0)*(x 1)/3 + 4*(x 0)*(x 2)/3, -t*(x 0)^2/9 + t*(x 1)^2/3 - 2*t*(x 1)*(x 2)/9 - t*(x 2)^2/3 - 8*(x 0)*(x 1)/3 + (x 0)*(x 2)/3], ![4*t*(x 0)*(x 1)/9 - 4*t*(x 0)*(x 2)/9 + (x 1)*(x 2)/3 - (x 2)^2/6, -t*(x 0)^2/9 - t*(x 1)^2/3 + 4*t*(x 1)*(x 2)/9 + t*(x 2)^2/3 + 4*(x 0)*(x 1)/3 - 5*(x 0)*(x 2)/3, t*(x 0)^2/9 - t*(x 1)^2/9 - 2*t*(x 1)*(x 2)/3 + t*(x 2)^2/3 + (x 0)*(x 1)/3 + (x 0)*(x 2)/3]]

private lemma grad3_eq (t : ℝ) (x : Vec 3) (a : Fin 3) :
    pderiv a (f6.n3 t) x = grad3 t x a := by
  simp only [f6]
  simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const]
  fin_cases a <;> simp [grad3] <;> (try left) <;> ring

private lemma h3_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    hes f6.n3 t x a b = h3 t x a b := by
  change pderiv a (fun y => pderiv b (f6.n3 t) y) x = _
  simp only [grad3_eq]
  fin_cases b <;> simp [grad3] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [h3] <;> (try left) <;> ring

private lemma z3_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    jac f6.v3 t x a b = z3 t x a b := by
  unfold jac
  fin_cases b <;> simp [f6] <;>
    simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const] <;>
    fin_cases a <;> simp [z3] <;> (try left) <;> ring

theorem cancels6 : Cancels f6 := by
  constructor <;> intro t x a b
  · rw [h1_eq]
    fin_cases a <;> fin_cases b <;> rfl
  · fin_cases a <;> fin_cases b <;>
      simp only [a0,rev,curvature,drift,tr,Fin.sum_univ_three,h2_eq,z1_eq] <;>
      simp [f6,h2,z1,baseK,baseD,vacDKFormula,matOne] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [b0,stress,tr,Fin.sum_univ_three,z1_eq] <;>
      simp [f6,z1,baseK,matOne] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [b1,stress,tr,Fin.sum_univ_three,z2_eq] <;>
      simp [f6,z2,baseK,firstK,matOne] <;> ring

private def aa : Frames.Field (SMat 3) := fun _ x => ![![0, -4*(x 2)/9, 2*(x 1)/9], ![-4*(x 2)/9, 0, 2*(x 0)/9], ![2*(x 1)/9, 2*(x 0)/9, 0]]
private def bb : Frames.Field (SMat 3) := fun _ x => ![![2*(x 0)^2/9 - 2*(x 1)^2/9 - 2*(x 2)^2/9, -2*(x 0)*(x 2)/9, -2*(x 0)*(x 1)/9 + 2*(x 0)*(x 2)/9], ![-2*(x 0)*(x 2)/9, 2*(x 0)^2/9 - 2*(x 1)^2/9 - 4*(x 1)*(x 2)/9 + 2*(x 2)^2/9, 2*(x 0)^2/9 - 2*(x 1)*(x 2)/9], ![-2*(x 0)*(x 1)/9 + 2*(x 0)*(x 2)/9, 2*(x 0)^2/9 - 2*(x 1)*(x 2)/9, -4*(x 1)*(x 2)/9]]

theorem weighted6 : Weighted f6 6 := by
  refine ⟨fun w => (aa w.1 w.2, bb w.1 w.2), ?_, ?_⟩
  · apply Continuous.prodMk <;>
      refine continuous_pi fun a => continuous_pi fun b => ?_
    all_goals fin_cases a <;> fin_cases b <;> simp [aa,bb] <;> fun_prop
  · intro t x
    apply Prod.ext
    · funext a b
      change a1 f6 t x a b = Projected.Channels.weights t 6 * aa t x a b
      fin_cases a <;> fin_cases b <;>
        simp only [a1,rev,curvature,polar,drift,tr,Fin.sum_univ_three,h3_eq,z2_eq,z1_eq] <;>
        simp [aa,Projected.Channels.weights,f6,h3,z1,z2,baseK,baseD,vacDKFormula,firstK,firstD,matOne] <;> ring
    · funext a b
      change b2 f6 t x a b = Projected.Channels.weights t 6 * bb t x a b
      fin_cases a <;> fin_cases b <;>
        simp only [b2,stress,tr,Fin.sum_univ_three,z3_eq] <;>
        simp [bb,Projected.Channels.weights,f6,z3,baseK,firstK,secondK,matOne] <;> ring

end Gromov.Physics.Defect
