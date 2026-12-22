module

public import Gromov.Physics.Frames.Fields

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Frames
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

def f1 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ x => -(x 1)/3
  v1 := fun _ _ => ![0, 0, 0]
  n2 := fun _ _ => 0
  v2 := fun _ x => ![0, -(x 1)^2/3 + (x 2)^2/12, (x 1)^2/3 - (x 1)*(x 2)/6]
  n3 := fun _ x => -7*(x 1)^3/18 + (x 1)^2*(x 2)/6 + (x 1)*(x 2)^2/8 - (x 2)^3/18
  v3 := fun t x => ![2*t*(x 0)*(x 1)*(x 2)/9, -t*(x 0)^2*(x 2)/18 - t*(x 1)^2*(x 2)/6 + t*(x 2)^3/18 + (x 0)*(x 1)*(x 2)/3, -t*(x 0)^2*(x 1)/18 + t*(x 1)^3/18 - t*(x 1)*(x 2)^2/6 - (x 0)*(x 1)^2/3]
  n4 := fun t x => -t*(x 0)^4/216 - t*(x 0)^2*(x 1)^2/216 + t*(x 0)^2*(x 1)*(x 2)/432 + 5*t*(x 0)^2*(x 2)^2/216 - 25*t*(x 1)^3*(x 2)/144 + 13*t*(x 1)^2*(x 2)^2/108 - t*(x 1)*(x 2)^3/16 - t*(x 2)^4/36 - (x 0)^3*(x 1)/72 + (x 0)^3*(x 2)/144 + 7*(x 0)*(x 1)^3/72 + (x 0)*(x 1)^2*(x 2)/16 - (x 0)*(x 1)*(x 2)^2/72 - (x 0)*(x 2)^3/48
  v4 := fun t x => ![(x 0)*(x 1)^2*(x 2)/9, t^2*(x 2)^4/72 - (x 0)^2*(x 1)*(x 2)/9 - 7*(x 1)^4/36 + (x 1)^3*(x 2)/9 + (x 1)^2*(x 2)^2/8 - (x 1)*(x 2)^3/9 + 7*(x 2)^4/192, -t^2*(x 1)*(x 2)^3/18 + (x 0)^2*(x 1)^2/6 + (x 1)^4/12 - 7*(x 1)^3*(x 2)/36 + (x 1)^2*(x 2)^2/24 - 5*(x 1)*(x 2)^3/144 - (x 2)^4/144]

theorem regular1 : Regular f1 := by
  constructor
  · simp only [f1]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f1] <;> fun_prop
  · unfold Smooth; simp only [f1]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f1] <;> fun_prop
  · unfold Smooth; simp only [f1]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f1] <;> fun_prop
  · unfold Smooth; simp only [f1]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f1] <;> fun_prop
  · unfold Smooth; simp only [f1]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f1] <;> fun_prop

private theorem rows1 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 1) = {11, 23, 40, 41, 42, 43, 44} := by
  ext l
  fin_cases l <;> decide

theorem represents1 : Represents f1 1 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows1]
  norm_num [N, V, f1, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
