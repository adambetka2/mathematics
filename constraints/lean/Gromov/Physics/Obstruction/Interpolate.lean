module

public import Gromov.Physics.Obstruction.Cancel
public import Gromov.Physics.Shrinking.Uniform

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def s (r : ℝ) (x : Vec 3) : ℝ := (vacA (r • x))⁻¹
def ds (r : ℝ) (x : Vec 3) : ℝ :=
  -(2*x 0 + r*(x 0^2+x 1^2)) / (vacA (r • x) * (1+vacA (r • x)))
def dv (r : ℝ) (x : Vec 3) : ℝ := -x 1 * s r x
def dw (r : ℝ) (x : Vec 3) : ℝ := x 0 * s r x + ds r x

def dK (t r : ℝ) (x : Vec 3) : SMat 3 :=
  ![![t*x 2,x 2,dv r x],![x 2,-t*x 2,dw r x],
    ![dv r x,dw r x,-t*x 2-r*(t^2+1)*x 2^2/2]]

def dD (t r : ℝ) (x : Vec 3) : DK :=
  let v := vacV (r • x)
  let w := vacW (r • x)
  let a := dv r x * w * s r x
  let c := dv r x * v * s r x
  let e := -(dw r x * (w+1)*s r x + ds r x)
  ![ ![![0,0,-a],![0,0,c],![-a,c,0]],
     ![![0,0,e],![0,0,a],![e,a,0]],
     ![![0,0,0],![0,0,0],![0,0,-(t^2+1)*x 2]] ]

variable {r : ℝ} {x : Vec 3}

lemma s_eq (hp : r • x ∈ vacPatch3) : s r x = 1+r*ds r x := by
  have ha := vacA_pos hp
  have hb : 0 < 1 + vacA (r • x) := by positivity
  have he := vacA_sq (r • x)
  simp only [Pi.smul_apply, smul_eq_mul] at he
  unfold s ds
  field_simp
  nlinarith only [he]

lemma v_eq (r : ℝ) (x : Vec 3) : vacV (r • x) = r*dv r x := by
  simp only [vacV, dv, s, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

lemma w_eq (hp : r • x ∈ vacPatch3) : vacW (r • x) = 1+r*dw r x := by
  change (1+r*x 0)/vacA (r • x) = 1+r*(x 0*s r x + ds r x)
  rw [div_eq_mul_inv]
  change (1+r*x 0)*s r x = _
  rw [s_eq hp]
  ring

theorem expandK (t : ℝ) (hp : r • x ∈ vacPatch3) :
    (bg t r x).1 = baseK + r • dK t r x := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [bg, frame, vacK3, baseK, dK, v_eq, w_eq hp] <;> ring

theorem expandD (t : ℝ) (hp : r • x ∈ vacPatch3) :
    (bg t r x).2 = baseD t + r • dD t r x := by
  have hs : (vacA (r • x))⁻¹ = 1 + r * ds r x := s_eq hp
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [bg, frame, vacDKFormula, baseD, dD, v_eq, w_eq hp, s, hs] <;> ring

theorem zeroK (t : ℝ) (x : Vec 3) : dK t 0 x = firstK t x := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [firstK, dK, dv, dw, s, ds, vacA] <;> ring

theorem zeroD (t : ℝ) (x : Vec 3) : dD t 0 x = firstD t x := by
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [firstD, dD, dv, dw, s, ds, vacV, vacW, vacA] <;> ring

end Gromov.Physics.Obstruction
