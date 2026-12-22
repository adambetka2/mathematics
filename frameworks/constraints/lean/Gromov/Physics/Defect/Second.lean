module

public import Gromov.Physics.Defect.Jets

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

def ev (r : ℝ) (x : Vec 3) : ℝ := -x 1 * ds r x
def ew (r : ℝ) (x : Vec 3) : ℝ := -(dv r x)^2/(1 + vacW (r • x))
def eK (t r : ℝ) (x : Vec 3) : SMat 3 :=
  ![![0,0,ev r x],![0,0,ew r x],![ev r x,ew r x,-(t^2+1)*x 2^2/2]]

variable {r : ℝ} {x : Vec 3}

lemma one_w_pos (hp : r • x ∈ vacPatch3) : 0 < 1+vacW (r • x) := by
  have ha := vacA_pos hp
  have hb : 0 < 1+(r • x) 0 := by
    change -1 < (r • x) 0 at hp
    linarith
  unfold vacW
  exact add_pos one_pos (div_pos hb ha)

lemma dv_eq (hp : r • x ∈ vacPatch3) : dv r x = -x 1 + r * ev r x := by
  rw [dv,s_eq hp,ev]
  ring

lemma dw_eq (hp : r • x ∈ vacPatch3) : dw r x = r * ew r x := by
  by_cases hr : r = 0
  · subst r
    simp [dw, s, ds, vacA]
    ring
  have he := vacV_sq_add_vacW_sq hp
  have hw := one_w_pos hp
  rw [v_eq, w_eq hp] at he
  unfold ew
  field_simp
  rw [w_eq hp]
  apply mul_left_cancel₀ hr
  linarith only [he]

theorem expand2 (t : ℝ) (hp : r • x ∈ vacPatch3) :
    dK t r x = firstK t x + r • eK t r x := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [dK,firstK,eK,dv_eq hp,dw_eq hp]
  ring

theorem zero2 (t : ℝ) (x : Vec 3) : eK t 0 x = secondK t x := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [eK,secondK,ev,ew,ds,dv,s,vacW,vacA] <;> ring

end Gromov.Physics.Defect
