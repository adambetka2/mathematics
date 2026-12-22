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

def f6 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 1, 0]
  n1 := fun _ x => -2*(x 1)/3 + (x 2)/3
  v1 := fun _ x => ![-(x 1)/3, (x 0)/3, 0]
  n2 := fun _ x => 2*(x 0)*(x 1)/3 + 2*(x 0)*(x 2)/3
  v2 := fun _ x => ![0, -2*(x 1)^2/3 + 2*(x 1)*(x 2)/3 - (x 2)^2/6, (x 1)^2/3 - (x 1)*(x 2)/3 + (x 2)^2/12]
  n3 := fun t x => 2*t*(x 0)*(x 1)*(x 2)/9 - (x 0)^2*(x 2)/3 - 5*(x 1)^3/9 + 7*(x 1)^2*(x 2)/6 - 5*(x 1)*(x 2)^2/12 + 5*(x 2)^3/72
  v3 := fun t x => ![4*t*(x 0)*(x 1)*(x 2)/9 - 2*t*(x 0)*(x 2)^2/9 - 2*(x 1)^3/9 + (x 1)*(x 2)^2/6 - (x 2)^3/18, -t*(x 0)^2*(x 2)/9 - t*(x 1)^2*(x 2)/3 + 2*t*(x 1)*(x 2)^2/9 + t*(x 2)^3/9 + 2*(x 0)*(x 1)^2/3 + 4*(x 0)*(x 1)*(x 2)/3 - 5*(x 0)*(x 2)^2/6, -t*(x 0)^2*(x 1)/9 + t*(x 0)^2*(x 2)/9 + t*(x 1)^3/9 - t*(x 1)^2*(x 2)/9 - t*(x 1)*(x 2)^2/3 + t*(x 2)^3/9 - 4*(x 0)*(x 1)^2/3 + (x 0)*(x 1)*(x 2)/3 + (x 0)*(x 2)^2/6]
  n4 := fun t x => -5*t*(x 0)^2*(x 1)*(x 2)/216 + 5*t*(x 0)^2*(x 2)^2/432 - t*(x 1)^4/54 - 65*t*(x 1)^3*(x 2)/216 + 187*t*(x 1)^2*(x 2)^2/432 - 49*t*(x 1)*(x 2)^3/216 + 19*t*(x 2)^4/432 + (x 0)^3*(x 2)/9 + 8*(x 0)*(x 1)^3/9 - (x 0)*(x 1)^2*(x 2)/18 - (x 0)*(x 1)*(x 2)^2 + 11*(x 0)*(x 2)^3/36
  v4 := fun t x => ![-5*t*(x 0)^2*(x 1)*(x 2)/18 - 5*t*(x 0)^2*(x 2)^2/18 - 5*t*(x 1)^3*(x 2)/54 - t*(x 1)^2*(x 2)^2/54 - 7*t*(x 1)*(x 2)^3/108 - t*(x 2)^4/18 + (x 0)*(x 1)^2*(x 2)/3 - 2*(x 0)*(x 1)*(x 2)^2/9 + (x 0)*(x 2)^3/36, t^2*(x 2)^4/36 + t*(x 0)^3*(x 2)/18 + 25*t*(x 0)*(x 1)^2*(x 2)/54 + 7*t*(x 0)*(x 1)*(x 2)^2/27 - 7*t*(x 0)*(x 2)^3/108 - (x 0)^2*(x 1)*(x 2) - 2*(x 0)^2*(x 2)^2/9 - 5*(x 1)^4/18 + 7*(x 1)^3*(x 2)/9 - 4*(x 1)^2*(x 2)^2/9 + (x 1)*(x 2)^3/9 + (x 2)^4/96, -t^2*(x 1)*(x 2)^3/9 + t^2*(x 2)^4/24 + t*(x 0)^3*(x 1)/18 + t*(x 0)^3*(x 2)/9 - 5*t*(x 0)*(x 1)^3/54 - 5*t*(x 0)*(x 1)^2*(x 2)/27 + 35*t*(x 0)*(x 1)*(x 2)^2/108 + 2*t*(x 0)*(x 2)^3/9 + 5*(x 0)^2*(x 1)^2/6 + 4*(x 0)^2*(x 1)*(x 2)/9 - 5*(x 0)^2*(x 2)^2/72 - (x 1)^4/12 - (x 1)^3*(x 2)/3 + 5*(x 1)^2*(x 2)^2/18 - 13*(x 1)*(x 2)^3/72 + 29*(x 2)^4/576]

theorem regular6 : Regular f6 := by
  constructor
  · simp only [f6]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f6] <;> fun_prop
  · unfold Smooth; simp only [f6]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f6] <;> fun_prop
  · unfold Smooth; simp only [f6]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f6] <;> fun_prop
  · unfold Smooth; simp only [f6]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f6] <;> fun_prop
  · unfold Smooth; simp only [f6]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f6] <;> fun_prop

private theorem rows6 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 6) = {0, 4, 16, 28, 63, 64, 65, 66} := by
  ext l
  fin_cases l <;> decide

theorem represents6 : Represents f6 6 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows6]
  norm_num [N, V, f6, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
