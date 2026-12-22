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

def f7 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 1]
  n1 := fun _ x => (x 1)/3 - (x 2)/6
  v1 := fun _ _ => ![0, 0, 0]
  n2 := fun t x => -t*(x 0)^2/2 + t*(x 1)^2/2 + t*(x 2)^2/2 - (x 0)*(x 1)
  v2 := fun _ x => ![0, (x 1)^2/3 - (x 1)*(x 2)/3 + (x 2)^2/12, -(x 1)^2/6 + (x 1)*(x 2)/6 - (x 2)^2/24]
  n3 := fun t x => t^2*(x 2)^3/6 + 5*(x 1)^3/18 - 5*(x 1)^2*(x 2)/12 + 5*(x 1)*(x 2)^2/24 + 19*(x 2)^3/144
  v3 := fun t x => ![t*(x 0)*(x 1)^2/3 - 5*t*(x 0)*(x 1)*(x 2)/9 + 7*t*(x 0)*(x 2)^2/36 + (x 1)^3/3 - (x 1)^2*(x 2)/3 + (x 1)*(x 2)^2/12, -2*t*(x 0)^2*(x 1)/3 + 7*t*(x 0)^2*(x 2)/18 + t*(x 1)^3/3 + t*(x 1)^2*(x 2)/6 + 17*t*(x 1)*(x 2)^2/36 - 7*t*(x 2)^3/18 - (x 0)*(x 1)^2 + (x 0)*(x 2)^2/4, 7*t*(x 0)^2*(x 1)/18 - 2*t*(x 0)^2*(x 2)/9 - 7*t*(x 1)^3/18 - t*(x 1)^2*(x 2)/9 + t*(x 1)*(x 2)^2/6 + t*(x 2)^3/36 + (x 0)*(x 1)^2 - (x 0)*(x 1)*(x 2)/2]
  n4 := fun t x => -25*t*(x 0)^2*(x 1)^2/36 + 305*t*(x 0)^2*(x 1)*(x 2)/432 - 155*t*(x 0)^2*(x 2)^2/864 + 17*t*(x 1)^4/54 + 101*t*(x 1)^3*(x 2)/432 + 59*t*(x 1)^2*(x 2)^2/864 - 167*t*(x 1)*(x 2)^3/432 + 55*t*(x 2)^4/432 - (x 0)*(x 1)^3 + 2*(x 0)*(x 1)^2*(x 2)/3 + (x 0)*(x 1)*(x 2)^2/12 - (x 0)*(x 2)^3/12
  v4 := fun t x => ![t^2*(x 0)^3*(x 2)/6 - t^2*(x 0)*(x 1)^2*(x 2)/6 - t^2*(x 0)*(x 2)^3/6 + 5*t*(x 0)^2*(x 1)*(x 2)/12 + t*(x 1)^3*(x 2)/12 + t*(x 1)*(x 2)^3/12 - (x 0)*(x 1)^2*(x 2)/9 + (x 0)*(x 1)*(x 2)^2/18, -t^2*(x 0)^2*(x 1)*(x 2)/6 + t^2*(x 1)^3*(x 2)/6 + t^2*(x 1)*(x 2)^3/3 - 7*t^2*(x 2)^4/72 + t*(x 0)^3*(x 2)/4 - 3*t*(x 0)*(x 1)^2*(x 2)/4 - t*(x 0)*(x 2)^3/4 + 7*(x 0)^2*(x 1)*(x 2)/9 - (x 0)^2*(x 2)^2/36 + 5*(x 1)^4/36 - 5*(x 1)^3*(x 2)/18 + 7*(x 1)^2*(x 2)^2/36 + 7*(x 1)*(x 2)^3/72 - 17*(x 2)^4/192, -t^2*(x 0)^4/24 + t^2*(x 0)^2*(x 1)^2/12 - t^2*(x 0)^2*(x 2)^2/12 - t^2*(x 1)^4/24 + t^2*(x 1)*(x 2)^3/18 + t^2*(x 2)^4/8 - 5*t*(x 0)^3*(x 1)/12 + 5*t*(x 0)*(x 1)^3/12 - t*(x 0)*(x 1)*(x 2)^2/12 - 5*(x 0)^2*(x 1)^2/6 + (x 0)^2*(x 1)*(x 2)/18 + (x 1)^4/72 + (x 1)^3*(x 2)/9 - 3*(x 1)^2*(x 2)^2/16 + 13*(x 1)*(x 2)^3/144 - 5*(x 2)^4/1152]

theorem regular7 : Regular f7 := by
  constructor
  · simp only [f7]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f7] <;> fun_prop
  · unfold Smooth; simp only [f7]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f7] <;> fun_prop
  · unfold Smooth; simp only [f7]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f7] <;> fun_prop
  · unfold Smooth; simp only [f7]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f7] <;> fun_prop
  · unfold Smooth; simp only [f7]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f7] <;> fun_prop

private theorem rows7 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 7) = {1, 5, 17, 29, 30, 67, 68, 69, 70, 71} := by
  ext l
  fin_cases l <;> decide

theorem represents7 : Represents f7 7 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows7]
  norm_num [N, V, f7, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
