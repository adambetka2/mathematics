module

public import Gromov.Physics.Fixed.Scalar

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def row (w : Fin 82 → ℝ) (t : ℝ) : Fin 10 → Fin 11 → ℝ :=
  ![![0, 0, 0, 0, w 10, 0, w 22, 0, 0, 0, 0],
    ![0, 0, 0, 0, w 11, 0, w 23, 0, 0, 0, 0],
    ![0, 0, 0, 0, w 12, 0, w 24, 0, 0, 0, 0],
    ![0, 0, 0, 0, w 13, 0, w 25, 0, 0, 0, 0],
    ![0, 0, w 2, 0, w 14 + t*w 15, 0, w 26 + t*w 27, 0, 0, 0, 0],
    ![0, 0, w 3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, w 0, 0, w 4, 0, w 16, 0, w 28, 0, 0],
    ![0, 0, w 1, 0, w 5, 0, w 17 + t*w 29, 0, w 30, 0, 0],
    ![0, 0, 0, 0, w 6 + t*w 8, 0, w 18 + t*w 20, 0, w 31 + t*w 33, 0, 0],
    ![0, 0, 0, 0, w 7 + t*w 9, 0, w 19 + t*w 21, 0, w 32 + t*w 34, 0, 0]]

theorem grouped (w : Fin 82 → ℝ) (t : ℝ) (i : Fin 10) (s : ℝ) :
    sumPoly (row w t i) s = short w i s t := by
  unfold sumPoly short
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> norm_num [row,addr] <;> ring

end Gromov.Physics.Fixed
