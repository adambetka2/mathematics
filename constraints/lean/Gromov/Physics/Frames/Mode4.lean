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

def f4 : Expansion where
  n0 := fun _ => 1
  v0 := fun _ => ![0, 0, 0]
  n1 := fun _ _ => 0
  v1 := fun t x => ![7*t*(x 1)/6 + 2*t*(x 2)/3, -7*t*(x 0)/6 + 2*(x 1) - (x 2), -2*t*(x 0)/3 - (x 1) + (x 2)/2]
  n2 := fun t x => -5*t*(x 0)*(x 1)/3 + 5*t*(x 0)*(x 2)/6 + 5*(x 1)^2/2 - 5*(x 1)*(x 2)/2 + 5*(x 2)^2/8
  v2 := fun t x => ![-t*(x 0)*(x 2), t*(x 1)*(x 2) - 2*(x 0)*(x 2), t*(x 0)^2/2 - t*(x 1)^2/2 + t*(x 2)^2/2 + 2*(x 0)*(x 1)]
  n3 := fun t x => t^2*(x 0)^3/9 - t^2*(x 0)*(x 1)^2/9 - 7*t^2*(x 0)*(x 1)*(x 2)/9 - 5*t^2*(x 0)*(x 2)^2/9 - t*(x 0)^2*(x 1)/6 - t*(x 0)^2*(x 2)/3 + t*(x 1)^3/6 + 4*t*(x 1)^2*(x 2)/3 - 5*t*(x 1)*(x 2)^2/6 + 7*t*(x 2)^3/12 - 2*(x 0)*(x 1)^2/3 - (x 0)*(x 1)*(x 2) + 2*(x 0)*(x 2)^2/3
  v3 := fun t x => ![5*t*(x 1)^3/9 - 5*t*(x 1)^2*(x 2)/6 + 5*t*(x 1)*(x 2)^2/12 - 5*t*(x 2)^3/72 - (x 0)*(x 1)*(x 2)/3, -5*t*(x 0)*(x 1)^2/3 + 5*t*(x 0)*(x 1)*(x 2)/3 - 5*t*(x 0)*(x 2)^2/12 + (x 0)^2*(x 2)/3 + 5*(x 1)^3/3 - 5*(x 1)^2*(x 2)/2 + 5*(x 1)*(x 2)^2/4 - 5*(x 2)^3/24, t^2*(x 2)^3/6 + 5*t*(x 0)*(x 1)^2/6 - 5*t*(x 0)*(x 1)*(x 2)/6 + 5*t*(x 0)*(x 2)^2/24 - 2*(x 0)^2*(x 1)/3 - (x 1)^3/2 + 5*(x 1)^2*(x 2)/4 - 5*(x 1)*(x 2)^2/8 + 13*(x 2)^3/48]
  n4 := fun t x => -t^3*(x 0)*(x 2)^3/9 - t^2*(x 0)^4/24 + t^2*(x 0)^2*(x 1)^2/12 + t^2*(x 0)^2*(x 2)^2/4 - t^2*(x 1)^4/24 + t^2*(x 1)^2*(x 2)^2/6 - t^2*(x 1)*(x 2)^3/6 + 7*t^2*(x 2)^4/24 + t*(x 0)^3*(x 1)/36 + 7*t*(x 0)^3*(x 2)/36 - 49*t*(x 0)*(x 1)^3/36 + 101*t*(x 0)*(x 1)^2*(x 2)/72 - 85*t*(x 0)*(x 1)*(x 2)^2/72 + t*(x 0)*(x 2)^3/16 - (x 0)^4/72 + 23*(x 0)^2*(x 1)^2/72 - 77*(x 0)^2*(x 1)*(x 2)/144 + 11*(x 0)^2*(x 2)^2/72 + 23*(x 1)^4/24 - 79*(x 1)^3*(x 2)/48 + 217*(x 1)^2*(x 2)^2/144 - 17*(x 1)*(x 2)^3/24 + 89*(x 2)^4/384
  v4 := fun t x => ![-t^2*(x 0)^2*(x 1)^2/18 + 3*t^2*(x 0)^2*(x 1)*(x 2)/4 - 13*t^2*(x 0)^2*(x 2)^2/36 + t^2*(x 1)^4/54 + t^2*(x 1)^3*(x 2)/4 - 11*t^2*(x 1)^2*(x 2)^2/108 + 17*t^2*(x 1)*(x 2)^3/216 - 5*t^2*(x 2)^4/108 + t*(x 0)*(x 1)^3/18 - 43*t*(x 0)*(x 1)^2*(x 2)/36 + 83*t*(x 0)*(x 1)*(x 2)^2/72 - 41*t*(x 0)*(x 2)^3/144 + (x 0)^2*(x 1)*(x 2)/6 + (x 1)^4/9 - (x 1)^3*(x 2)/36 - (x 1)^2*(x 2)^2/4 + 11*(x 1)*(x 2)^3/72 - (x 2)^4/36, t^2*(x 0)^3*(x 1)/9 - 7*t^2*(x 0)^3*(x 2)/36 - 2*t^2*(x 0)*(x 1)^3/27 - 143*t^2*(x 0)*(x 1)^2*(x 2)/108 + 7*t^2*(x 0)*(x 1)*(x 2)^2/54 + 97*t^2*(x 0)*(x 2)^3/216 - 5*t*(x 0)^2*(x 1)^2/36 + 5*t*(x 0)^2*(x 1)*(x 2)/4 - 85*t*(x 0)^2*(x 2)^2/144 + t*(x 1)^4/12 + 31*t*(x 1)^3*(x 2)/18 - 95*t*(x 1)^2*(x 2)^2/48 + 31*t*(x 1)*(x 2)^3/48 - 7*t*(x 2)^4/144 - (x 0)^3*(x 2)/6 - 4*(x 0)*(x 1)^3/9 - 83*(x 0)*(x 1)^2*(x 2)/36 + 49*(x 0)*(x 1)*(x 2)^2/18 - 17*(x 0)*(x 2)^3/24, -7*t^2*(x 0)^3*(x 1)/36 + t^2*(x 0)^3*(x 2)/6 + 35*t^2*(x 0)*(x 1)^3/108 + 5*t^2*(x 0)*(x 1)^2*(x 2)/18 - 55*t^2*(x 0)*(x 1)*(x 2)^2/72 + 5*t^2*(x 0)*(x 2)^3/27 - 55*t*(x 0)^2*(x 1)^2/72 + 5*t*(x 0)^2*(x 1)*(x 2)/24 + 25*t*(x 0)^2*(x 2)^2/288 - 37*t*(x 1)^4/72 + 7*t*(x 1)^3*(x 2)/24 + 97*t*(x 1)^2*(x 2)^2/96 - 35*t*(x 1)*(x 2)^3/36 + 11*t*(x 2)^4/48 + (x 0)^3*(x 1)/2 + 17*(x 0)*(x 1)^3/12 - 31*(x 0)*(x 1)^2*(x 2)/18 + 7*(x 0)*(x 1)*(x 2)^2/72 + (x 0)*(x 2)^3/9]

theorem regular4 : Regular f4 := by
  constructor
  · simp only [f4]; fun_prop
  · refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f4] <;> fun_prop
  · unfold Smooth; simp only [f4]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f4] <;> fun_prop
  · unfold Smooth; simp only [f4]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f4] <;> fun_prop
  · unfold Smooth; simp only [f4]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f4] <;> fun_prop
  · unfold Smooth; simp only [f4]; fun_prop
  · unfold Smooth; refine contDiff_pi.mpr fun k => ?_
    fin_cases k <;> simp [f4] <;> fun_prop

private theorem rows4 :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = 4) = {2, 14, 15, 26, 27, 54, 55, 56, 57, 58, 59, 60} := by
  ext l
  fin_cases l <;> decide

theorem represents4 : Represents f4 4 := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows4]
  norm_num [N, V, f4, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring

end Gromov.Physics.Frames
