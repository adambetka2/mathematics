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

def f8 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun t x => -t*(x 1)/3 + (x 0)
  v1 := fun _ _ => ![0, 0, 0]
  n2 := fun _ _ => 0
  v2 := fun t x => ![-(x 1)^2 + (x 1)*(x 2) - (x 2)^2/4, -t*(x 1)^2/3 + t*(x 2)^2/12 + 2*(x 0)*(x 1) - (x 0)*(x 2), t*(x 1)^2/3 - t*(x 1)*(x 2)/6 - (x 0)*(x 1) + (x 0)*(x 2)/2]
  n3 := fun t x => -7*t*(x 1)^3/18 + t*(x 1)^2*(x 2)/6 + t*(x 1)*(x 2)^2/8 - t*(x 2)^3/18 + 5*(x 0)*(x 1)^2/2 - 5*(x 0)*(x 1)*(x 2)/2 + 5*(x 0)*(x 2)^2/8
  v3 := fun t x => ![2*t^2*(x 0)*(x 1)*(x 2)/9 - t*(x 0)^2*(x 2)/2 - t*(x 1)^2*(x 2)/6 - t*(x 2)^3/6, -t^2*(x 0)^2*(x 2)/18 - t^2*(x 1)^2*(x 2)/6 + t^2*(x 2)^3/18 + t*(x 0)*(x 1)*(x 2) - (x 0)^2*(x 2), -t^2*(x 0)^2*(x 1)/18 + t^2*(x 1)^3/18 - t^2*(x 1)*(x 2)^2/6 + t*(x 0)^3/6 - t*(x 0)*(x 1)^2/2 + t*(x 0)*(x 2)^2/2 + (x 0)^2*(x 1)]
  n4 := fun t x => -t^2*(x 0)^4/216 - t^2*(x 0)^2*(x 1)^2/216 + t^2*(x 0)^2*(x 1)*(x 2)/432 + 5*t^2*(x 0)^2*(x 2)^2/216 - 25*t^2*(x 1)^3*(x 2)/144 + 13*t^2*(x 1)^2*(x 2)^2/108 - t^2*(x 1)*(x 2)^3/16 - t^2*(x 2)^4/36 - 5*t*(x 0)^3*(x 2)/24 + t*(x 0)*(x 1)^3/9 + 107*t*(x 0)*(x 1)^2*(x 2)/72 - 11*t*(x 0)*(x 1)*(x 2)^2/9 + 35*t*(x 0)*(x 2)^3/72 - (x 0)^2*(x 1)^2/3 - (x 0)^2*(x 1)*(x 2)/2 + (x 0)^2*(x 2)^2/3
  v4 := fun t x => ![-t^2*(x 2)^4/24 + t*(x 0)*(x 1)^2*(x 2)/9 - (x 0)^2*(x 1)*(x 2)/6 - 5*(x 1)^4/12 + 3*(x 1)^3*(x 2)/4 - 5*(x 1)^2*(x 2)^2/8 + 5*(x 1)*(x 2)^3/24 - 13*(x 2)^4/192, t^3*(x 2)^4/72 - t*(x 0)^2*(x 1)*(x 2)/9 - 7*t*(x 1)^4/36 + t*(x 1)^3*(x 2)/9 + t*(x 1)^2*(x 2)^2/8 - t*(x 1)*(x 2)^3/9 + 7*t*(x 2)^4/192 + (x 0)^3*(x 2)/6 + 5*(x 0)*(x 1)^3/3 - 29*(x 0)*(x 1)^2*(x 2)/12 + 5*(x 0)*(x 1)*(x 2)^2/4 - 5*(x 0)*(x 2)^3/24, -t^3*(x 1)*(x 2)^3/18 + t^2*(x 0)*(x 2)^3/6 + t*(x 0)^2*(x 1)^2/6 + t*(x 1)^4/12 - 7*t*(x 1)^3*(x 2)/36 + t*(x 1)^2*(x 2)^2/24 - 5*t*(x 1)*(x 2)^3/144 - t*(x 2)^4/144 - (x 0)^3*(x 1)/2 - 7*(x 0)*(x 1)^3/12 + 5*(x 0)*(x 1)^2*(x 2)/4 - 5*(x 0)*(x 1)*(x 2)^2/8 + 13*(x 0)*(x 2)^3/48]

theorem regular8 : Regular f8 := by
  constructor
  · simp only [f8]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f8] <;> fun_prop
  · unfold Smooth; simp only [f8]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f8] <;> fun_prop
  · unfold Smooth; simp only [f8]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f8] <;> fun_prop
  · unfold Smooth; simp only [f8]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f8] <;> fun_prop
  · unfold Smooth; simp only [f8]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f8] <;> fun_prop

private theorem rows8 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 8) = {6, 8, 18, 20, 31, 33, 72, 73, 74, 75, 76} := by
  ext l
  fin_cases l <;> decide

theorem represents8 : Represents f8 8 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows8]
  norm_num [N, V, f8, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
