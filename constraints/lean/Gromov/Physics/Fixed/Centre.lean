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

def centreLevel : Fin 22 → ℕ := ![8, 8, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2]

def centrePick (f : Source) : Fin 22 → ℝ :=
  ![raw f 0,
    raw f 1,
    raw f 2,
    raw f 3,
    raw f 4,
    raw f 5,
    raw f 6 + 0*raw f 8,
    raw f 7 + 0*raw f 9,
    raw f 10,
    raw f 11,
    raw f 14 + 0*raw f 15,
    raw f 16,
    raw f 17 + 0*raw f 29,
    raw f 18 + 0*raw f 20,
    raw f 19 + 0*raw f 21,
    raw f 23,
    raw f 25,
    raw f 26 + 0*raw f 27,
    raw f 28,
    raw f 30,
    raw f 31 + 0*raw f 33,
    raw f 32 + 0*raw f 34]

def centreMeasure : Source →ₗ[ℝ] (Fin 22 → ℝ) where
  toFun := centrePick
  map_add' f g := by funext l; fin_cases l <;> simp [centrePick] <;> norm_num [raw] <;> ring
  map_smul' c f := by funext l; fin_cases l <;> simp [centrePick] <;> norm_num [raw] <;> ring

def centreAssign (z : Fin 22 → ℝ) (k : Fin 4) (m : Fin 35) : ℝ :=
  match k.val, m.val with
  | 0,0 => (1)*z 2
  | 0,1 => (1)*z 6
  | 0,2 => (-3)*z 9
  | 0,3 => (-6)*z 5 + (-6)*z 9
  | 0,5 => (-1)*z 12 + (-1)*z 15 + (1/2)*z 16
  | 0,6 => (-2/5)*z 14 + (6/25)*z 17
  | 0,7 => (3/2)*z 11 + (1)*z 12 + (-2)*z 15 + (1)*z 16
  | 0,8 => (-2/5)*z 14 + (-4/25)*z 17
  | 0,12 => (2/5)*z 20
  | 0,13 => (18/5)*z 19
  | 0,14 => (-3)*z 18 + (-6)*z 19
  | 1,0 => (1)*z 3
  | 1,2 => (-3)*z 4 + (-6)*z 5
  | 1,3 => (3)*z 8
  | 1,6 => (-1)*z 13
  | 2,0 => (1)*z 0
  | 2,2 => (-1/2)*z 7 + (1/2)*z 10
  | 2,3 => (-1)*z 7
  | 2,6 => (-3)*z 15
  | 2,8 => (-3/2)*z 16
  | 2,13 => (-3/2)*z 21
  | 3,0 => (1)*z 1
  | _,_ => 0

theorem centreOnto : Function.Surjective (centreMeasure) := by
  intro z
  refine ⟨centreAssign z, ?_⟩
  funext l
  fin_cases l <;> simp [centreMeasure,centrePick] <;> norm_num [centreAssign,raw] <;> ring

theorem centreCriterion (f : Source) (d : ℕ) :
    Allowed f 0 d ↔ ∀ l, d < centreLevel l → centreMeasure f l = 0 := by
  change _ ↔ ∀ l, d < centreLevel l → centrePick f l = 0
  constructor
  · intro h l hd
    fin_cases l
    · exact h 6 2 (by change d < 8 at hd; norm_num [index]; omega)
    · exact h 7 2 (by change d < 8 at hd; norm_num [index]; omega)
    · exact h 4 2 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 5 2 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 6 4 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 7 4 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 8 4 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 9 4 (by change d < 6 at hd; norm_num [index]; omega)
    · exact h 0 4 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 1 4 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 4 4 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 6 6 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 7 6 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 8 6 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 9 6 (by change d < 4 at hd; norm_num [index]; omega)
    · exact h 1 6 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 3 6 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 4 6 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 6 8 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 7 8 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 8 8 (by change d < 2 at hd; norm_num [index]; omega)
    · exact h 9 8 (by change d < 2 at hd; norm_num [index]; omega)
  · intro h i u hd
    fin_cases i <;> fin_cases u
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 8 (by change d < 4; change d + 4 < index 0 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 6 < index 0 0 at hd; norm_num [index] at hd
      have h11 := h 11 (by change d < 4; omega)
      have h12 := h 12 (by change d < 4; omega)
      norm_num [row,raw,centrePick] at h11 h12 ⊢
      linarith only [h11,h12]
    · simp [row]
    · change d + 8 < index 0 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 0 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 0 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 9 (by change d < 4; change d + 4 < index 1 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 15 (by change d < 2; change d + 6 < index 1 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 8 < index 1 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 1 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 1 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · change d + 4 < index 2 0 at hd; norm_num [index] at hd
      have h4 := h 4 (by change d < 6; omega)
      have h5 := h 5 (by change d < 6; omega)
      norm_num [row,raw,centrePick] at h4 h5 ⊢
      linarith only [h4,h5]
    · simp [row]
    · change d + 6 < index 2 0 at hd; norm_num [index] at hd
      have h11 := h 11 (by change d < 4; omega)
      have h12 := h 12 (by change d < 4; omega)
      norm_num [row,raw,centrePick] at h11 h12 ⊢
      linarith only [h11,h12]
    · simp [row]
    · change d + 8 < index 2 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 2 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 2 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · change d + 4 < index 3 0 at hd; norm_num [index] at hd
      have h5 := h 5 (by change d < 6; omega)
      have h9 := h 9 (by change d < 4; omega)
      norm_num [row,raw,centrePick] at h5 h9 ⊢
      linarith only [h5,h9]
    · simp [row]
    · exact h 16 (by change d < 2; change d + 6 < index 3 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 8 < index 3 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 3 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 3 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 2 (by change d < 6; change d + 2 < index 4 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 10 (by change d < 4; change d + 4 < index 4 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 17 (by change d < 2; change d + 6 < index 4 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 8 < index 4 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 4 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 4 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 3 (by change d < 6; change d + 2 < index 5 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · change d + 8 < index 5 0 at hd; norm_num [index] at hd <;> omega
    · change d + 9 < index 5 0 at hd; norm_num [index] at hd <;> omega
    · change d + 10 < index 5 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 0 (by change d < 8; change d + 2 < index 6 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 4 (by change d < 6; change d + 4 < index 6 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 11 (by change d < 4; change d + 6 < index 6 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 18 (by change d < 2; change d + 8 < index 6 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 10 < index 6 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · exact h 1 (by change d < 8; change d + 2 < index 7 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 5 (by change d < 6; change d + 4 < index 7 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 12 (by change d < 4; change d + 6 < index 7 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 19 (by change d < 2; change d + 8 < index 7 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 10 < index 7 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 6 (by change d < 6; change d + 4 < index 8 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 13 (by change d < 4; change d + 6 < index 8 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 20 (by change d < 2; change d + 8 < index 8 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 10 < index 8 0 at hd; norm_num [index] at hd <;> omega
    · simp [row]
    · simp [row]
    · simp [row]
    · simp [row]
    · exact h 7 (by change d < 6; change d + 4 < index 9 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 14 (by change d < 4; change d + 6 < index 9 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · exact h 21 (by change d < 2; change d + 8 < index 9 0 at hd; norm_num [index] at hd; omega)
    · simp [row]
    · change d + 10 < index 9 0 at hd; norm_num [index] at hd <;> omega

theorem centreCount (d : Fin 9) :
    Fintype.card {l // d.val < centreLevel l} = (![22, 22, 15, 15, 8, 8, 2, 2, 0] : Fin 9 → ℕ) d := by
  fin_cases d <;> decide

theorem centreRanks (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ CostAt f 0 d.val) ∧
      Module.finrank ℝ (Y ⧸ S) = (![22, 22, 15, 15, 8, 8, 2, 2, 0] : Fin 9 → ℕ) d := by
  have he : Function.Surjective ((centreMeasure).comp Moments.table) :=
    (centreOnto).comp Moments.table_onto
  obtain ⟨S,hS,hq⟩ := MomentTable.measured_codim _ he (fun i => d.val < centreLevel i)
  refine ⟨S,fun f => ?_,hq.trans (centreCount d)⟩
  rw [cost_iff _ (by norm_num) d.val,centreCriterion]
  exact hS f

end Gromov.Physics.Fixed
