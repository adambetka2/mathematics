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

def f2 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ _ => 0
  v1 := fun _ x => ![-(x 1)/3, (x 0)/3, 0]
  n2 := fun _ x => 2*(x 0)*(x 1)/3 - (x 0)*(x 2)/3
  v2 := fun _ _ => ![0, 0, 0]
  n3 := fun t x => 2*t*(x 0)*(x 1)*(x 2)/9
  v3 := fun _ x => ![-2*(x 1)^3/9 + (x 1)^2*(x 2)/3 - (x 1)*(x 2)^2/6 + (x 2)^3/36, 2*(x 0)*(x 1)^2/3 - 2*(x 0)*(x 1)*(x 2)/3 + (x 0)*(x 2)^2/6, -(x 0)*(x 1)^2/3 + (x 0)*(x 1)*(x 2)/3 - (x 0)*(x 2)^2/12]
  n4 := fun _ x => -(x 0)^3*(x 2)/18 + 5*(x 0)*(x 1)^3/9 - 23*(x 0)*(x 1)^2*(x 2)/36 + 5*(x 0)*(x 1)*(x 2)^2/12 - 5*(x 0)*(x 2)^3/72
  v4 := fun t x => ![-5*t*(x 0)^2*(x 1)*(x 2)/18 + 5*t*(x 0)^2*(x 2)^2/36 - 5*t*(x 1)^3*(x 2)/54 + 7*t*(x 1)^2*(x 2)^2/108 - 7*t*(x 1)*(x 2)^3/108 + t*(x 2)^4/36, t*(x 0)^3*(x 2)/18 + 25*t*(x 0)*(x 1)^2*(x 2)/54 - 13*t*(x 0)*(x 1)*(x 2)^2/54 - 7*t*(x 0)*(x 2)^3/108 - 4*(x 0)^2*(x 1)*(x 2)/9 + 2*(x 0)^2*(x 2)^2/9, t*(x 0)^3*(x 1)/18 - t*(x 0)^3*(x 2)/18 - 5*t*(x 0)*(x 1)^3/54 - t*(x 0)*(x 1)^2*(x 2)/54 + 35*t*(x 0)*(x 1)*(x 2)^2/108 - t*(x 0)*(x 2)^3/9 + 4*(x 0)^2*(x 1)^2/9 - 2*(x 0)^2*(x 1)*(x 2)/9]

theorem regular2 : Regular f2 := by
  constructor
  · simp only [f2]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f2] <;> fun_prop
  · unfold Smooth; simp only [f2]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f2] <;> fun_prop
  · unfold Smooth; simp only [f2]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f2] <;> fun_prop
  · unfold Smooth; simp only [f2]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f2] <;> fun_prop
  · unfold Smooth; simp only [f2]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f2] <;> fun_prop

private theorem rows2 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 2) = {12, 24, 45, 46, 47, 48} := by
  ext l
  fin_cases l <;> decide

theorem represents2 : Represents f2 2 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows2]
  norm_num [N, V, f2, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
