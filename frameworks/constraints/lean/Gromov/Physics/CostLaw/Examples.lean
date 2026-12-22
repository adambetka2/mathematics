module

public import Gromov.Physics.CostLaw.Three

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

open Sensors Moments

def SmoothSource (f : Y) := ∃ k φ, f = Moments.load k φ

def innerData (k : Fin 4) (m : Basis) : ℝ := if k = 2 ∧ m = 0 then 1 else 0
def middleData (k : Fin 4) (m : Basis) : ℝ :=
  if k = 0 then (if m = 2 then -3 else if m = 3 then -6 else 0) else 0
def outerData (k : Fin 4) (m : Basis) : ℝ := if k = 1 ∧ m = 7 then -1 else 0

def innerRows : Fin 82 → ℝ := Pi.single 0 1
def middleRows : Fin 82 → ℝ := Pi.single 8 1 + Pi.single 11 1 + Pi.single 13 2
def outerRows : Fin 82 → ℝ := Pi.single 27 1

set_option maxHeartbeats 2600000 in
theorem inner_rows : raw innerData = innerRows := by
  funext l; fin_cases l <;> norm_num [raw,innerData,innerRows,Pi.single_apply]

set_option maxHeartbeats 2600000 in
theorem middle_rows : raw middleData = middleRows := by
  funext l; fin_cases l <;> norm_num [raw,middleData,middleRows,Pi.single_apply]

set_option maxHeartbeats 2600000 in
theorem outer_rows : raw outerData = outerRows := by
  funext l; fin_cases l <;> norm_num [raw,outerData,outerRows,Pi.single_apply]

theorem examples :
    (∃ f, SmoothSource f ∧ data f = innerRows) ∧
    (∃ f, SmoothSource f ∧ data f = middleRows) ∧
    (∃ f, SmoothSource f ∧ data f = outerRows) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨φ,h⟩ := onto (innerData 2)
    have he : table (Moments.load 2 φ) = innerData := by
      funext a m; rw [table_load,h]; simp [innerData,ite_and]
    exact ⟨_,⟨2,φ,rfl⟩,by rw [data,he,inner_rows]⟩
  · obtain ⟨φ,h⟩ := onto (middleData 0)
    have he : table (Moments.load 0 φ) = middleData := by
      funext a m; rw [table_load,h]; simp [middleData]
    exact ⟨_,⟨0,φ,rfl⟩,by rw [data,he,middle_rows]⟩
  · obtain ⟨φ,h⟩ := onto (outerData 1)
    have he : table (Moments.load 1 φ) = outerData := by
      funext a m; rw [table_load,h]; simp [outerData,ite_and]
    exact ⟨_,⟨1,φ,rfl⟩,by rw [data,he,outer_rows]⟩

theorem poly_add (v w : Fin 82 → ℝ) (i : Fin 10) (s t : ℝ) :
    Dipole.polynomial (v+w) i s t = Dipole.polynomial v i s t + Dipole.polynomial w i s t := by
  simp only [Dipole.polynomial,MomentTable.evaluation,Pi.add_apply,add_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  split <;> simp

theorem poly_one (l : Fin 82) (v : ℝ) (i : Fin 10) (s t : ℝ) :
    Dipole.polynomial (Pi.single l v) i s t = if (addr l).mode = i then
      v * t^(addr l).parameter.val * s^(addr l).radius.val else 0 := by
  rw [Dipole.polynomial,MomentTable.evaluation,sum_eq_single_of_mem l (mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp

theorem scaled {s t : ℝ} (hs : 0 < s) (ht : |t| ≤ 1) (f : Y) (i : Fin 10) (d : ℕ) :
    s^d * Q t (s^2) f i = s^d * Dipole.polynomial (data f) i s t / denom i s t := by
  have he : Dipole.polynomial (data f) i s t = denom i s t * Q t (s^2) f i :=
    (matches_all s).at hs le_rfl ht f i
  rw [eq_div_iff (denom_pos i hs t).ne',he]
  ring

end Gromov.Physics.CostLaw
