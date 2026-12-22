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

def f9 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ _ => 0
  v1 := fun t x => ![-t*(x 2)/3, -(x 2), t*(x 0)/3 + (x 1)]
  n2 := fun t x => -t*(x 0)*(x 1)/3 + t*(x 0)*(x 2)/6 - (x 1)^2 - 3*(x 1)*(x 2)/2 + (x 2)^2
  v2 := fun _ _ => ![0, 0, 0]
  n3 := fun t x => -t^2*(x 0)^3/18 + t^2*(x 0)*(x 1)^2/18 + 5*t^2*(x 0)*(x 2)^2/18 - t*(x 0)^2*(x 1)/6 + t*(x 1)^3/6 + t*(x 1)*(x 2)^2/6
  v3 := fun t x => ![t*(x 1)^3/9 - t*(x 1)^2*(x 2)/6 + t*(x 1)*(x 2)^2/12 - t*(x 2)^3/72, -t*(x 0)*(x 1)^2/3 + t*(x 0)*(x 1)*(x 2)/3 - t*(x 0)*(x 2)^2/12 - 2*(x 1)^3/3 - 3*(x 1)^2*(x 2)/2 + 2*(x 1)*(x 2)^2 - 13*(x 2)^3/24, t*(x 0)*(x 1)^2/6 - t*(x 0)*(x 1)*(x 2)/6 + t*(x 0)*(x 2)^2/24 + 7*(x 1)^3/6 - (x 1)^2*(x 2)/2 - 3*(x 1)*(x 2)^2/8 + (x 2)^3/6]
  n4 := fun t x => t^3*(x 0)*(x 2)^3/18 + t^2*(x 1)*(x 2)^3/6 - t*(x 0)^3*(x 1)/18 - t*(x 0)*(x 1)^3/4 + 5*t*(x 0)*(x 1)^2*(x 2)/12 - 7*t*(x 0)*(x 1)*(x 2)^2/72 + 13*t*(x 0)*(x 2)^3/144 - (x 0)^2*(x 1)^2/6 + (x 0)^2*(x 2)^2/6 - 3*(x 1)^4/4 - 5*(x 1)^3*(x 2)/12 + 13*(x 1)^2*(x 2)^2/8 - 47*(x 1)*(x 2)^3/48 + 5*(x 2)^4/24
  v4 := fun t x => ![t^2*(x 0)^2*(x 1)^2/36 + t^2*(x 0)^2*(x 1)*(x 2)/9 - t^2*(x 0)^2*(x 2)^2/16 - t^2*(x 1)^4/108 + t^2*(x 1)^3*(x 2)/27 - t^2*(x 1)^2*(x 2)^2/16 + 2*t^2*(x 1)*(x 2)^3/27 - 11*t^2*(x 2)^4/432 + t*(x 0)*(x 1)^3/18 + 4*t*(x 0)*(x 1)^2*(x 2)/9 + 55*t*(x 0)*(x 1)*(x 2)^2/72 - t*(x 0)*(x 2)^3/2, -t^2*(x 0)^3*(x 1)/18 + t^2*(x 0)*(x 1)^3/27 - 4*t^2*(x 0)*(x 1)^2*(x 2)/27 + 77*t^2*(x 0)*(x 1)*(x 2)^2/216 - t^2*(x 0)*(x 2)^3/9 - 5*t*(x 0)^2*(x 1)^2/36 + t*(x 0)^2*(x 1)*(x 2)/9 - 11*t*(x 0)^2*(x 2)^2/48 + t*(x 1)^4/12 - t*(x 1)^3*(x 2)/3 - 73*t*(x 1)^2*(x 2)^2/144 + 11*t*(x 1)*(x 2)^3/18 + 17*t*(x 2)^4/144 + 2*(x 0)*(x 1)^2*(x 2)/3 + (x 0)*(x 1)*(x 2)^2 - 2*(x 0)*(x 2)^3/3, t^2*(x 0)^3*(x 2)/72 - 23*t^2*(x 0)*(x 1)^2*(x 2)/216 - 5*t^2*(x 0)*(x 1)*(x 2)^2/27 + 11*t^2*(x 0)*(x 2)^3/108 - 2*t*(x 0)^2*(x 1)^2/9 - 13*t*(x 0)^2*(x 1)*(x 2)/72 + t*(x 0)^2*(x 2)^2/4 + 17*t*(x 1)^3*(x 2)/72 - 25*t*(x 1)^2*(x 2)^2/36 - 17*t*(x 1)*(x 2)^3/36 + t*(x 2)^4/4 - 2*(x 0)*(x 1)^3/3 - (x 0)*(x 1)^2*(x 2) + 2*(x 0)*(x 1)*(x 2)^2/3]

theorem regular9 : Regular f9 := by
  constructor
  · simp only [f9]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f9] <;> fun_prop
  · unfold Smooth; simp only [f9]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f9] <;> fun_prop
  · unfold Smooth; simp only [f9]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f9] <;> fun_prop
  · unfold Smooth; simp only [f9]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f9] <;> fun_prop
  · unfold Smooth; simp only [f9]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f9] <;> fun_prop

private theorem rows9 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 9) = {7, 9, 19, 21, 32, 34, 77, 78, 79, 80, 81} := by
  ext l
  fin_cases l <;> decide

theorem represents9 : Represents f9 9 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows9]
  norm_num [N, V, f9, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
