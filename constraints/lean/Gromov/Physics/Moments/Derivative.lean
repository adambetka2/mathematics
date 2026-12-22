module

public import Gromov.Physics.Moments.Raw

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

def prev : Fin 3 → Basis → Basis :=
  ![![0,0,2,3,1,2,6,3,8,9,4,5,6,13,7,8,16,9,18,19,10,11,12,13,24,14,15,16,28,17,18,31,19,33,34],
    ![0,1,0,3,4,1,2,7,3,9,10,4,5,6,14,7,8,17,9,19,20,10,11,12,13,25,14,15,16,29,17,18,32,19,34],
    ![0,1,2,0,4,5,6,1,2,3,10,11,12,13,4,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,15,16,17,18,19]]

set_option maxHeartbeats 3200000 in
theorem mon_derivative (j : Fin 3) (m : Basis) :
    pderiv j (mon m) = fun x => (exponents m j : ℝ) * mon (prev j m) x := by
  funext x
  unfold mon
  fin_cases j <;> fin_cases m <;>
    simp [exponents,prev,pow_succ] <;>
    simp (disch := fun_prop) only [pderiv_coord,pderiv_const,pderiv_mul] <;>
    simp <;> ring

def axis (j : Fin 3) : Basis := ⟨j.val+1,by omega⟩

theorem mon_zero (m : Basis) : mon m 0 = if m = 0 then 1 else 0 := by
  fin_cases m <;> simp [mon,exponents]

theorem at_zero (j : Fin 3) (m : Basis) :
    (exponents m j : ℝ) * mon (prev j m) 0 = if m = axis j then 1 else 0 := by
  rw [mon_zero]
  fin_cases j <;> fin_cases m <;> norm_num [prev,exponents,axis]

variable {φ : Bump}

theorem integrate_centre (h : Centred φ) (m : Basis) :
    integrate φ m = if m = 0 then 1 else 0 := (h m).trans (mon_zero m)

theorem integrate_partial (h : Centred φ) (j : Fin 3) (m : Basis) :
    integrate (pderivCcInfB j φ) m = if m = axis j then -1 else 0 := by
  change Sensors.avg _ (mon m) = _
  rw [avg_parts _ (mon_smooth m),mon_derivative,avg_mul,h _,at_zero]
  split <;> simp

end Gromov.Physics.Moments
