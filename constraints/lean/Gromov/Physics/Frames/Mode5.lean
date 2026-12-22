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

def f5 : Expansion where
  n0 := fun _ => 0
  v0 := fun _ => ![1, 0, 0]
  n1 := fun _ _ => 0
  v1 := fun _ _ => ![0, 0, 0]
  n2 := fun _ _ => 0
  v2 := fun _ _ => ![0, 0, 0]
  n3 := fun _ x => -(x 0)*(x 1)*(x 2)/3
  v3 := fun _ _ => ![0, 0, 0]
  n4 := fun _ x => (x 0)^2*(x 1)*(x 2)/3 - (x 1)^3*(x 2)/6
  v4 := fun _ x => ![(x 1)^3*(x 2)/18 - (x 1)^2*(x 2)^2/18 + (x 1)*(x 2)^3/72, -5*(x 0)*(x 1)^2*(x 2)/18 + (x 0)*(x 1)*(x 2)^2/9 + (x 0)*(x 2)^3/72, (x 0)*(x 1)^3/18 + (x 0)*(x 1)^2*(x 2)/9 - 5*(x 0)*(x 1)*(x 2)^2/72]

theorem regular5 : Regular f5 := by
  constructor
  · simp only [f5]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f5] <;> fun_prop
  · unfold Smooth; simp only [f5]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f5] <;> fun_prop
  · unfold Smooth; simp only [f5]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f5] <;> fun_prop
  · unfold Smooth; simp only [f5]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f5] <;> fun_prop
  · unfold Smooth; simp only [f5]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f5] <;> fun_prop

private theorem rows5 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 5) = {3, 61, 62} := by
  ext l
  fin_cases l <;> decide

theorem represents5 : Represents f5 5 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows5]
  norm_num [N, V, f5, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
