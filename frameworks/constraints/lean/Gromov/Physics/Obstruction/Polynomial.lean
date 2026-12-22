module

public import Gromov.Physics.Shrinking.Vacuum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def u (x : Vec 3) : ℝ := 2*x 1 - x 2
def quad (x : Vec 3) : ℝ := x 0^2 - x 1^2 - x 2^2

def n (t r : ℝ) (x : Vec 3) : ℝ := x 0*u x + (r*x 2 + 3*t)*quad x/2
def lapse (t r : ℝ) (x : Vec 3) : ℝ := r^2*n t r x

def b : Vec 3 := ![0,-3/2,-3]
def rot (x : Vec 3) : Vec 3 := ![x 1/2,-x 0/2,0]
def cubic (x : Vec 3) : Vec 3 := ![-u x^3/12,x 0*u x^2/2,-x 0*u x^2/4]
def remainder (r : ℝ) (x : Vec 3) : Vec 3 := rot x + r^2 • cubic x
def shift (r : ℝ) (x : Vec 3) : Vec 3 := b + r • remainder r x

def rotation : SMat 3 := ![![0,-1/2,0],![1/2,0,0],![0,0,0]]
def gradient (x : Vec 3) : SMat 3 :=
  ![![0,u x^2/2,-u x^2/4],![-u x^2/2,2*x 0*u x,-x 0*u x],
    ![u x^2/4,-x 0*u x,x 0*u x/2]]

def h0 (t : ℝ) : SMat 3 := ![![3*t,2,-1],![2,-3*t,0],![-1,0,-3*t]]
def h1 (x : Vec 3) : SMat 3 :=
  ![![x 2,0,x 0],![0,-x 2,-x 1],![x 0,-x 1,-3*x 2]]

theorem lapse_smooth (t r : ℝ) : ContDiff ℝ ∞ (lapse t r) := by
  unfold lapse n quad u; fun_prop

theorem shift_smooth (r : ℝ) : ContDiff ℝ ∞ (shift r) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [shift, remainder, rot, cubic, u, b] <;> fun_prop

private def gradN (t r : ℝ) (x : Vec 3) : Vec 3 :=
  ![u x + (r*x 2 + 3*t)*x 0, 2*x 0 - (r*x 2 + 3*t)*x 1,
    -x 0 - (r*x 2 + 3*t)*x 2 + r*quad x/2]

private lemma partial_lapse (t r : ℝ) (x : Vec 3) (i : Fin 3) :
    pderiv i (lapse t r) x = r^2 * gradN t r x i := by
  unfold lapse n quad u gradN
  simp (disch := fun_prop) only [pow_two, div_eq_mul_inv, pderiv_add, pderiv_sub,
    pderiv_mul, pderiv_coord, pderiv_const]
  fin_cases i <;> simp [u, quad] <;> left <;> ring

theorem lapse_second (t r : ℝ) (x : Vec 3) (i j : Fin 3) :
    pderiv i (fun y => pderiv j (lapse t r) y) x =
      r^2 * (h0 t i j + r*h1 x i j) := by
  simp only [partial_lapse]
  fin_cases j <;> simp [gradN, u, quad, pow_two, div_eq_mul_inv] <;>
    simp (disch := fun_prop) only [pderiv_add, pderiv_sub, pderiv_neg, pderiv_mul,
      pderiv_coord, pderiv_const] <;>
    fin_cases i <;> simp [h0, h1] <;> (try left) <;> ring

theorem shift_first (r : ℝ) (x : Vec 3) (i j : Fin 3) :
    pderiv i (fun y => shift r y j) x =
      r * (rotation i j + r^2 * gradient x i j) := by
  fin_cases j <;> simp [shift, b, remainder, rot, cubic, u, pow_succ, div_eq_mul_inv] <;>
    simp (disch := fun_prop) only [pderiv_add, pderiv_sub, pderiv_neg, pderiv_mul,
      pderiv_coord, pderiv_const] <;>
    fin_cases i <;> simp [rotation, gradient, u] <;> (try left) <;> ring

end Gromov.Physics.Obstruction
