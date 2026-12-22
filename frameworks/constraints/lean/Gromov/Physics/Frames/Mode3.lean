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

def f3 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ x => -(x 2)/3
  v1 := fun _ _ => ![0, 0, 0]
  n2 := fun _ _ => 0
  v2 := fun _ x => ![0, -2*(x 1)*(x 2)/3 + (x 2)^2/3, (x 1)^2/3 - (x 2)^2/12]
  n3 := fun _ x => -2*(x 1)^3/9 - (x 1)^2*(x 2)/2 + 2*(x 1)*(x 2)^2/3 - 13*(x 2)^3/72
  v3 := fun t x => ![2*t*(x 0)*(x 2)^2/9, -2*t*(x 1)*(x 2)^2/9 + (x 0)*(x 2)^2/3, -t*(x 0)^2*(x 2)/9 + t*(x 1)^2*(x 2)/9 - t*(x 2)^3/9 - (x 0)*(x 1)*(x 2)/3]
  n4 := fun t x => -t*(x 0)^4/108 - t*(x 0)^2*(x 1)^2/108 + t*(x 0)^2*(x 1)*(x 2)/36 + 5*t*(x 0)^2*(x 2)^2/144 + t*(x 1)^4/54 - 5*t*(x 1)^3*(x 2)/108 - 83*t*(x 1)^2*(x 2)^2/432 + 11*t*(x 1)*(x 2)^3/108 - 43*t*(x 2)^4/432 - (x 0)^3*(x 1)/36 + (x 0)^3*(x 2)/72 + (x 0)*(x 1)^3/12 + (x 0)*(x 1)^2*(x 2)/72 + (x 0)*(x 1)*(x 2)^2/6 - 7*(x 0)*(x 2)^3/72
  v4 := fun t x => ![(x 0)*(x 1)*(x 2)^2/9, -(x 0)^2*(x 2)^2/18 - (x 1)^4/9 - (x 1)^3*(x 2)/3 + 23*(x 1)^2*(x 2)^2/36 - 13*(x 1)*(x 2)^3/36 + (x 2)^4/16, -t^2*(x 2)^4/24 + (x 0)^2*(x 1)*(x 2)/9 + 7*(x 1)^4/36 - (x 1)^3*(x 2)/6 - (x 1)^2*(x 2)^2/8 + (x 1)*(x 2)^3/9 - 37*(x 2)^4/576]

theorem regular3 : Regular f3 := by
  constructor
  · simp only [f3]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f3] <;> fun_prop
  · unfold Smooth; simp only [f3]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f3] <;> fun_prop
  · unfold Smooth; simp only [f3]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f3] <;> fun_prop
  · unfold Smooth; simp only [f3]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f3] <;> fun_prop
  · unfold Smooth; simp only [f3]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f3] <;> fun_prop

private theorem rows3 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 3) = {13, 25, 49, 50, 51, 52, 53} := by
  ext l
  fin_cases l <;> decide

theorem represents3 : Represents f3 3 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows3]
  norm_num [N, V, f3, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
