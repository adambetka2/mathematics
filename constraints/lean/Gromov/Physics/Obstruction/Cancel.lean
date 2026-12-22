module

public import Gromov.Physics.Obstruction.FlatAdjoint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def baseK : SMat 3 := ![![0,0,0],![0,-2,1],![0,1,-1/2]]
def baseD (t : ℝ) : DK := vacDKFormula t 0 1 1 0

def firstK (t : ℝ) (x : Vec 3) : SMat 3 :=
  ![![t*x 2,x 2,-x 1],![x 2,-t*x 2,0],![-x 1,0,-t*x 2]]

def firstD (t : ℝ) (x : Vec 3) : DK :=
  ![ ![![0,0,x 1],![0,0,0],![x 1,0,0]],
     ![![0,0,x 0],![0,0,-x 1],![x 0,-x 1,0]],
     ![![0,0,0],![0,0,0],![0,0,-(t^2+1)*x 2]] ]

theorem constant_cancel (t : ℝ) (i j : Fin 3) :
    rev (h0 t) i j + drift b rotation baseK (baseD t) i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rev, h0, tr, drift, b, rotation, baseK, baseD, vacDKFormula, Fin.sum_univ_succ,
      matOne] <;> ring

theorem rigid_stress (i j : Fin 3) : rotation i j + rotation j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> ring

theorem rigid_trace : tr rotation = 0 := by simp [tr, rotation, Fin.sum_univ_succ]

def leadH (t : ℝ) (x : Vec 3) : SMat 3 :=
  fun i j => rev (h1 x) i j + drift (rot x) 0 baseK (baseD t) i j +
    drift b rotation (firstK t x) (firstD t x) i j
def leadK (t : ℝ) (x : Vec 3) : SMat 3 := stress (n t 0 x) (gradient x) baseK

theorem lead_h (t : ℝ) (x : Vec 3) (i j : Fin 3) :
    leadH t x i j = t * x 2 *
      (![![-3*t,1,0],![1,-3*t,0],![0,0,0]] : SMat 3) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [leadH, rev, h1, tr, drift, b, rotation, rot, baseK, baseD, firstK, firstD,
      vacDKFormula, Fin.sum_univ_succ, matOne] <;> ring

theorem lead_k (t : ℝ) (x : Vec 3) (i j : Fin 3) :
    leadK t x i j = -3*t*quad x/2 *
      (![![5,0,0],![0,1,2],![0,2,4]] : SMat 3) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [leadK, stress, gradient, n, tr, baseK, Fin.sum_univ_succ, matOne] <;>
    ring

end Gromov.Physics.Obstruction
