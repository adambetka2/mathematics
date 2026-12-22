module

public import Gromov.Physics.Exponents.Classify

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Exponents
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def compactLoad (φ : Fin 4 → Sensors.Bump) : Y := ∑ k, Moments.load k (φ k)

theorem realize_table (v : Source) : ∃ φ, Moments.table (compactLoad φ) = v := by
  choose φ hφ using fun k => Moments.onto (v k)
  refine ⟨φ,?_⟩
  rw [compactLoad,map_sum]
  funext k m
  simp [Moments.table_load,hφ]

theorem realize_positive (i : Fin 26) : ∃ φ, compactLoad φ ≠ 0 ∧
    ∀ a : ℝ, Rate (compactLoad φ) a ↔ (level i : ℝ)/2 ≤ a := by
  obtain ⟨φ,hφ⟩ := realize_table (assign (Pi.single i 1))
  have hi : basis (Moments.table (compactLoad φ)) = Pi.single i 1 := by rw [hφ,assigned]
  have hn : compactLoad φ ≠ 0 := by
    intro he
    change Measurements.measure (Moments.table (compactLoad φ)) = _ at hi
    rw [he,map_zero,map_zero] at hi
    simpa using congrFun hi i
  refine ⟨φ,hn,fun a => ?_⟩
  by_cases ha : a < 0
  · rw [negative _ ha]
    exact iff_of_false hn (not_le_of_gt (ha.trans_le (by positivity)))
  rw [rate_iff _ (le_of_not_gt ha),hi]
  constructor
  · intro h
    by_contra! hbad
    have := h i (by linarith)
    simp at this
  · intro h k hk
    have hne : k ≠ i := by rintro rfl; linarith
    exact Pi.single_eq_of_ne hne _

def fourth (k : Fin 4) (m : Fin 35) : ℝ := if k = 0 ∧ m = 34 then 1 else 0

theorem realize_zero :
    ∃ φ, compactLoad φ ≠ 0 ∧ ∀ a : ℝ, Rate (compactLoad φ) a ↔ 0 ≤ a := by
  obtain ⟨φ,hφ⟩ := realize_table fourth
  have hn : compactLoad φ ≠ 0 := by
    intro he
    rw [he,map_zero] at hφ
    simpa [fourth] using congrFun (congrFun hφ 0) 34
  refine ⟨φ,hn,fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · rw [rate_iff _ ha,hφ,iff_true_intro ha,iff_true]
    intro i _
    fin_cases i <;> norm_num [basis,fourth]
  · rw [negative _ (lt_of_not_ge ha)]
    exact iff_of_false hn ha

theorem realized (d : ℕ) (hd : d ≤ 8) (hn : d ≠ 7) :
    ∃ φ, compactLoad φ ≠ 0 ∧ ∀ a : ℝ, Rate (compactLoad φ) a ↔ (d:ℝ)/2 ≤ a := by
  by_cases hz : d = 0
  · subst d; simpa using realize_zero
  have he : ∃ i, level i = d := by
    interval_cases d
    · contradiction
    · exact ⟨24,rfl⟩
    · exact ⟨16,rfl⟩
    · exact ⟨15,rfl⟩
    · exact ⟨10,rfl⟩
    · exact ⟨8,rfl⟩
    · exact ⟨2,rfl⟩
    · contradiction
    · exact ⟨0,rfl⟩
  obtain ⟨i,rfl⟩ := he
  exact realize_positive i

end Gromov.Physics.Exponents
