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

def f0 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ _ => 0
  v1 := fun _ x => ![(x 2)/3, 0, -(x 0)/3]
  n2 := fun _ x => (x 0)*(x 1)/3 - (x 0)*(x 2)/6
  v2 := fun _ _ => ![0, 0, 0]
  n3 := fun t x => t*(x 0)^3/18 - t*(x 0)*(x 1)^2/18 - 5*t*(x 0)*(x 2)^2/18
  v3 := fun _ x => ![-(x 1)^3/9 + (x 1)^2*(x 2)/6 - (x 1)*(x 2)^2/12 + (x 2)^3/72, (x 0)*(x 1)^2/3 - (x 0)*(x 1)*(x 2)/3 + (x 0)*(x 2)^2/12, -(x 0)*(x 1)^2/6 + (x 0)*(x 1)*(x 2)/6 - (x 0)*(x 2)^2/24]
  n4 := fun t x => -t^2*(x 0)*(x 2)^3/18 + (x 0)^3*(x 1)/18 + (x 0)*(x 1)^3/4 - 5*(x 0)*(x 1)^2*(x 2)/12 + 7*(x 0)*(x 1)*(x 2)^2/72 - 13*(x 0)*(x 2)^3/144
  v4 := fun t x => ![-t*(x 0)^2*(x 1)^2/36 - t*(x 0)^2*(x 1)*(x 2)/9 + t*(x 0)^2*(x 2)^2/16 + t*(x 1)^4/108 - t*(x 1)^3*(x 2)/27 + t*(x 1)^2*(x 2)^2/16 - 2*t*(x 1)*(x 2)^3/27 + 11*t*(x 2)^4/432, t*(x 0)^3*(x 1)/18 - t*(x 0)*(x 1)^3/27 + 4*t*(x 0)*(x 1)^2*(x 2)/27 - 77*t*(x 0)*(x 1)*(x 2)^2/216 + t*(x 0)*(x 2)^3/9 - 2*(x 0)^2*(x 1)*(x 2)/9 + (x 0)^2*(x 2)^2/9, -t*(x 0)^3*(x 2)/72 + 23*t*(x 0)*(x 1)^2*(x 2)/216 + 5*t*(x 0)*(x 1)*(x 2)^2/27 - 11*t*(x 0)*(x 2)^3/108 + 2*(x 0)^2*(x 1)^2/9 - (x 0)^2*(x 1)*(x 2)/9]

theorem regular0 : Regular f0 := by
  constructor
  · simp only [f0]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f0] <;> fun_prop
  · unfold Smooth; simp only [f0]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f0] <;> fun_prop
  · unfold Smooth; simp only [f0]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f0] <;> fun_prop
  · unfold Smooth; simp only [f0]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f0] <;> fun_prop
  · unfold Smooth; simp only [f0]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f0] <;> fun_prop

private theorem rows0 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 0) = {10, 22, 35, 36, 37, 38, 39} := by
  ext l
  fin_cases l <;> decide

theorem represents0 : Represents f0 0 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows0]
  norm_num [N, V, f0, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
