module

public import Gromov.Physics.Scaling
public import Gromov.Physics.Einstein.SharpCost.Pencil
import all Gromov.Physics.Einstein.Augmented.VacuumExample

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

abbrev Readout := ENYIdx 3
abbrev Entry := EAdjIdx 3
abbrev CMat := Matrix (Fin 10) (Fin 10) ℝ
abbrev Output := Matrix Readout (Fin 10) ℝ

def sensors : Fin 10 → Fin 60 := ![1,2,3,7,8,9,11,12,18,19]

lemma sensors_original (c : Fin 10) : (sensors c).val < 30 := by
  fin_cases c <;> decide

def A (t : ℝ) : Vec 3 → CMat := augMinor3 vacMetric3 (vacK3 t) sensors

private lemma at_zero (t : ℝ) (i j : Fin 3) :
    kidCurvMat3 vacMetric3 (vacK3 t) 0 i j = vacF_axis t 1 i j := by
  rw [show (0 : Vec 3) = ![0,0,0] from by funext a; fin_cases a <;> rfl]
  simpa using kidCurvMat3_vacK3_xaxis t (by norm_num : (-1:ℝ) < 0) i j

local macro "simplify_axis" : tactic =>
  `(tactic| (simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
     vacDM10_axis_mulVec, vacDM02_axis_mulVec, vacDM20_axis_mulVec,
     vacM0_axis_mulVec, vacM1_axis_mulVec, vacM2_axis_mulVec, Pi.add_apply, Pi.sub_apply,
     Pi.neg_apply, SharpCost.sample, v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6,
     v10_7, v10_8, v10_9]; ring))

private def select (a b : SharpCost.State) : SharpCost.State :=
  ![a 1,a 2,a 3,a 7,a 8,a 9,b 1,b 2,b 8,b 9]

private def chooseRows (H : Fin 3 → Fin 3 → CMat) : CMat :=
  fun i c =>
    let blk : Fin 3 := ⟨(sensors i).val / 10, by have := sensors_original i; omega⟩
    let idx : Fin 10 := ⟨(sensors i).val % 10, by omega⟩
    let mk := curvPair3 blk
    H mk.1 mk.2 idx c

private lemma read_rows (H : Fin 3 → Fin 3 → CMat) (w : SharpCost.State) :
    chooseRows H *ᵥ w = select (H 0 1 *ᵥ w) (H 0 2 *ᵥ w) := by
  funext i
  fin_cases i <;> rfl

private lemma select_actual (g K : Vec 3 → SMat 3) (x : Vec 3) (w : SharpCost.State) :
    augMinor3 g K sensors x *ᵥ w =
      select (kidCurvMat3 g K x 0 1 *ᵥ w) (kidCurvMat3 g K x 0 2 *ᵥ w) := by
  have he : augMinor3 g K sensors x = chooseRows (kidCurvMat3 g K x) := by
    funext i c
    simp only [augMinor3,augStack3,sensors_original,↓reduceDIte]
    rfl
  rw [he,read_rows]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private lemma select_axis (t : ℝ) (w : SharpCost.State) :
    select (vacF_axis t 1 0 1 *ᵥ w) (vacF_axis t 1 0 2 *ᵥ w) = SharpCost.sample t w := by
  funext c
  fin_cases c
  · change (vacF_axis t 1 0 1 *ᵥ w) 1 = SharpCost.sample t w 0
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 1 *ᵥ w) 2 = SharpCost.sample t w 1
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 1 *ᵥ w) 3 = SharpCost.sample t w 2
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 1 *ᵥ w) 7 = SharpCost.sample t w 3
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 1 *ᵥ w) 8 = SharpCost.sample t w 4
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 1 *ᵥ w) 9 = SharpCost.sample t w 5
    rw [vacF_axis_01_eq]
    simplify_axis
  · change (vacF_axis t 1 0 2 *ᵥ w) 1 = SharpCost.sample t w 6
    rw [vacF_axis_02_eq]
    simplify_axis
  · change (vacF_axis t 1 0 2 *ᵥ w) 2 = SharpCost.sample t w 7
    rw [vacF_axis_02_eq]
    simplify_axis
  · change (vacF_axis t 1 0 2 *ᵥ w) 8 = SharpCost.sample t w 8
    rw [vacF_axis_02_eq]
    simplify_axis
  · change (vacF_axis t 1 0 2 *ᵥ w) 9 = SharpCost.sample t w 9
    rw [vacF_axis_02_eq]
    simplify_axis

theorem read_centre (t : ℝ) (w : SharpCost.State) :
    A t 0 *ᵥ w = SharpCost.sample t w := by
  rw [A, select_actual,at_zero,at_zero,select_axis]

end Gromov.Physics.Transition
