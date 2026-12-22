module

public import Gromov.Physics.Moments.Derivative
public import Gromov.Physics.Sensors.Tests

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

def atom (v : ℝ) (i m : Basis) : ℝ := v * (if m = i then 1 else 0)

def low (r : ℝ) (z : State) (k : Fin 4) (m : Basis) : ℝ :=
  ![atom (r*z 0) 0 m + atom (z 1) 1 m + atom (z 2) 2 m + atom (z 3) 3 m,
    atom (r*z 4) 0 m - atom (z 7/2) 2 m - atom (z 8/2) 3 m,
    atom (r*z 5) 0 m + atom (z 7/2) 1 m - atom (z 9/2) 3 m,
    atom (r*z 6) 0 m + atom (z 8/2) 1 m + atom (z 9/2) 2 m] k

theorem h_load (φ : Bump) (k : Fin 4) (m : Basis) :
    table (loadH φ) k m = if k = 0 then integrate φ m else 0 := table_load 0 _ _ _

theorem v_load (φ : Bump) (j : Fin 3) (k : Fin 4) (m : Basis) :
    table (loadV φ j) k m = if k = j.succ then integrate φ m else 0 := table_load j.succ _ _ _

set_option maxHeartbeats 1400000 in
theorem table_state {φ : Bump} (h : Centred φ) (r : ℝ) (z : State) :
    table (∑ i, z i • loads r φ i) = low r z := by
  funext k m
  have he (j) : integrate (pderivCcInfB j φ) m = -(if m = axis j then 1 else 0) := by
    rw [integrate_partial h]
    split <;> simp
  have a : axis 0 = 1 := rfl
  have b : axis 1 = 2 := rfl
  have c : axis 2 = 3 := rfl
  fin_cases k <;>
    simp [Fin.sum_univ_succ,loads,rotLoad,map_smul,h_load,v_load,integrate_centre h,he,
      a,b,c,low,atom] <;> ring_nf

theorem table_column {φ : Bump} (h : Centred φ) (t r : ℝ) (j : Fin 10) :
    table (column t r φ j) = low r (D4 t j) := table_state h r _

end Gromov.Physics.Moments
