module

public import Gromov.Physics.Fixed.Solution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def offLevel : Fin 19 → ℕ := ![6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]

def offPick (t : ℝ) (f : Source) : Fin 19 → ℝ :=
  ![raw f 2,
    raw f 3,
    raw f 0,
    raw f 1,
    raw f 10,
    raw f 11,
    raw f 12,
    raw f 13,
    raw f 14 + t*raw f 15,
    raw f 6 + t*raw f 8,
    raw f 7 + t*raw f 9,
    raw f 22,
    raw f 23,
    raw f 25,
    raw f 26 + t*raw f 27,
    raw f 16,
    raw f 17 + t*raw f 29,
    raw f 18 + t*raw f 20,
    raw f 19 + t*raw f 21]

def offMeasure (t : ℝ) : Source →ₗ[ℝ] (Fin 19 → ℝ) where
  toFun := offPick t
  map_add' f g := by funext l; fin_cases l <;> simp [offPick] <;> norm_num [raw] <;> ring
  map_smul' c f := by funext l; fin_cases l <;> simp [offPick] <;> norm_num [raw] <;> ring

def offAssign (t : ℝ) (z : Fin 19 → ℝ) (k : Fin 4) (m : Fin 35) : ℝ :=
  match k.val, m.val with
  | 0,0 => (1)*z 0
  | 0,1 => (-t)*z 5 + (1)*z 9
  | 0,2 => (-3)*z 5
  | 0,3 => (-3)*z 7
  | 0,4 => (4*(t^2 - 5)/(5*t))*z 11 + (9*t/25)*z 13 + (6/25)*z 14 + (-1/t)*z 15 + (-2/t)*z 16 + (-2/5)*z 18
  | 0,5 => (2)*z 11 + (-1)*z 12 + (1/2)*z 13 + (1/2)*z 15
  | 0,6 => (4*t/5)*z 11 + (9*t/25)*z 13 + (6/25)*z 14 + (-2/5)*z 18
  | 0,7 => (-2)*z 11 + (-2)*z 12 + (1)*z 13 + (1)*z 15
  | 0,8 => (-6*t/5)*z 11 + (-6*t/25)*z 13 + (-4/25)*z 14 + (-2/5)*z 18
  | 1,0 => (1)*z 1
  | 1,2 => (-3)*z 6
  | 1,3 => (3)*z 4
  | 1,6 => (t)*z 12 + (-1)*z 17
  | 2,0 => (1)*z 2
  | 2,2 => (-3*t/2)*z 4 + (7*t/4)*z 6 + (1/2)*z 8 + (-1/2)*z 10
  | 2,3 => (-t)*z 4 + (-1)*z 10
  | 2,6 => (-3)*z 12
  | 2,8 => (-3/2)*z 13
  | 3,0 => (1)*z 3
  | _,_ => 0

theorem offOnto (t : ℝ) (ht : t ≠ 0) : Function.Surjective (offMeasure t) := by
  intro z
  refine ⟨offAssign t z, ?_⟩
  funext l
  fin_cases l <;> simp [offMeasure,offPick] <;> norm_num [offAssign,raw] <;> field_simp <;> ring

theorem offCriterion (t : ℝ) (ht : t ≠ 0) (f : Source) (d : ℕ) :
    Allowed f t d ↔ ∀ l, d < offLevel l → offMeasure t f l = 0 := by
  change _ ↔ ∀ l, d < offLevel l → offPick t f l = 0
  constructor
  · intro h l hd
    fin_cases l
    · exact h 4 2 (by change d < 6 at hd; norm_num [index,ht]; omega)
    · exact h 5 2 (by change d < 6 at hd; norm_num [index,ht]; omega)
    · exact h 6 2 (by change d < 6 at hd; norm_num [index,ht]; omega)
    · exact h 7 2 (by change d < 6 at hd; norm_num [index,ht]; omega)
    · exact h 0 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 1 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 2 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 3 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 4 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 8 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 9 4 (by change d < 4 at hd; norm_num [index,ht]; omega)
    · exact h 0 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 1 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 3 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 4 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 6 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 7 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 8 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
    · exact h 9 6 (by change d < 2 at hd; norm_num [index,ht]; omega)
  · intro h i u hd
    fin_cases i <;> fin_cases u
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 4 (by change d < 4; change d + 4 < index 0 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 11 (by change d < 2; change d + 6 < index 0 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 0 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 0 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 0 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 5 (by change d < 4; change d + 4 < index 1 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 12 (by change d < 2; change d + 6 < index 1 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 1 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 1 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 1 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 6 (by change d < 4; change d + 4 < index 2 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 6 < index 2 t at hd; norm_num [index,ht] at hd
      have h11 := h 11 (by change d < 2; omega)
      norm_num [row,raw,offPick] at h11 ⊢
      linarith only [h11]
    · simp [row]
    · change d + 8 < index 2 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 2 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 2 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 7 (by change d < 4; change d + 4 < index 3 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 13 (by change d < 2; change d + 6 < index 3 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 3 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 3 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 3 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 0 (by change d < 6; change d + 2 < index 4 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 8 (by change d < 4; change d + 4 < index 4 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 14 (by change d < 2; change d + 6 < index 4 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 4 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 4 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 4 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 1 (by change d < 6; change d + 2 < index 5 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · change d + 8 < index 5 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 5 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 5 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 2 (by change d < 6; change d + 2 < index 6 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 4 < index 6 t at hd; norm_num [index,ht] at hd
      have h5 := h 5 (by change d < 4; omega)
      have h6 := h 6 (by change d < 4; omega)
      have h7 := h 7 (by change d < 4; omega)
      norm_num [row,raw,offPick] at h5 h6 h7 ⊢
      linarith only [h5,h6,h7]
    · simp [row]
    · exact h 15 (by change d < 2; change d + 6 < index 6 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 6 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 6 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 6 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 3 (by change d < 6; change d + 2 < index 7 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 4 < index 7 t at hd; norm_num [index,ht] at hd
      have h5 := h 5 (by change d < 4; omega)
      have h7 := h 7 (by change d < 4; omega)
      norm_num [row,raw,offPick] at h5 h7 ⊢
      linarith only [h5,h7]
    · simp [row]
    · exact h 16 (by change d < 2; change d + 6 < index 7 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 7 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 7 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 7 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 9 (by change d < 4; change d + 4 < index 8 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 17 (by change d < 2; change d + 6 < index 8 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 8 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 8 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 8 t at hd; norm_num [index,ht] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 10 (by change d < 4; change d + 4 < index 9 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · exact h 18 (by change d < 2; change d + 6 < index 9 t at hd; norm_num [index,ht] at hd; omega)
    · simp [row]
    · change d + 8 < index 9 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 9 < index 9 t at hd; norm_num [index,ht] at hd <;> omega
    · change d + 10 < index 9 t at hd; norm_num [index,ht] at hd <;> omega

theorem offCount (d : Fin 9) :
    Fintype.card {l // d.val < offLevel l} = (![19, 19, 11, 11, 4, 4, 0, 0, 0] : Fin 9 → ℕ) d := by
  fin_cases d <;> decide

theorem offRanks (t : ℝ) (ht : t ≠ 0) (ha : |t| ≤ 1) (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ CostAt f t d.val) ∧
      Module.finrank ℝ (Y ⧸ S) = (![19, 19, 11, 11, 4, 4, 0, 0, 0] : Fin 9 → ℕ) d := by
  have he : Function.Surjective ((offMeasure t).comp Moments.table) :=
    (offOnto t ht).comp Moments.table_onto
  obtain ⟨S,hS,hq⟩ := MomentTable.measured_codim _ he (fun i => d.val < offLevel i)
  refine ⟨S,fun f => ?_,hq.trans (offCount d)⟩
  rw [cost_iff _ ha d.val,offCriterion t ht]
  exact hS f

end Gromov.Physics.Fixed
