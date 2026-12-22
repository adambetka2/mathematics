module

public import Gromov.Physics.Moments.Integral
public import Gromov.Physics.Projected.Bridge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

open Projected.Dipole Projected.MomentTable

set_option maxHeartbeats 3200000 in
theorem rows (F : Vec 3 → Source) (u : Source)
    (h : ∀ k m, Computes (fun x => F x k m) (u k m)) (i : Fin 82) :
    Computes (fun x => raw (F x) i) (raw u i) := by
  fin_cases i <;>
    (repeat' first | exact h _ _ | apply Computes.add | apply Computes.div | apply Computes.left | apply Computes.neg)

theorem row_eval (z : Y) (i : Fin 10) (s t : ℝ) :
    Computes (fun x => polynomial (raw (grid z x)) i s t) (polynomial (raw (table z)) i s t) := by
  simp only [polynomial,evaluation]
  refine Computes.sum (F := fun j x => if (addr j).mode = i then
      raw (grid z x) j * t^(addr j).parameter.val * s^(addr j).radius.val else 0) ?_
  intro j
  by_cases h : (addr j).mode = i
  · simp only [h,↓reduceIte]
    exact ((rows _ _ (grid_coord z) j).right _).right _
  · simp only [h,↓reduceIte]
    exact Computes.zero

theorem pointwise {N : Scalar} {V : Shift} (hn : Continuous N) (hv : Continuous V)
    (i : Fin 10) (s t : ℝ)
    (h : ∀ x a b, s^2 * (a * N x + euclInner b (V x)) = polynomial (raw (atPoint x a b)) i s t)
    (z : Y) :
    s^2 * Sensors.measure N V z = polynomial (raw (table z)) i s t := by
  have he : (z.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (ofE3 (z.2 x)) :=
    Filter.Eventually.of_forall fun x => (toE3.apply_symm_apply _).symm
  rw [measure_integral hn hv (a := z.1) (b := fun x => ofE3 (z.2 x)) Filter.EventuallyEq.rfl he,
    ← integral_const_mul,← (row_eval z i s t).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => h x _ _)

end Gromov.Physics.Moments
