module

public import Gromov.Physics.Projected.Measurements

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Profile
open MomentTable Measurements Module

set_option maxHeartbeats 5000000 in
theorem sufficient (f : Source) (d : ℕ)
    (h : ∀ i, d < level i → basis f i = 0) :
    ∀ l, d < grade (addr l) → raw f l = 0 := by
  intro l hi
  fin_cases l
  · exact h 0 hi
  · exact h 1 hi
  · exact h 2 hi
  · exact h 3 hi
  · exact h 4 hi
  · exact h 5 hi
  · exact h 6 hi
  · exact h 7 hi
  · exact h 8 hi
  · exact h 9 hi
  · change d < 4 at hi
    calc
      _ = -basis f 9 := by
        change f 1 3/3 - f 3 1/3 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 9 (by change d < 5; omega)]; ring
  · change d < 4 at hi
    exact h 8 (by change d < 5; omega)
  · change d < 4 at hi
    calc
      _ = basis f 4 + 2*basis f 5 := by
        change -f 1 2/3 + f 2 1/3 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 4 (by change d < 6; omega), h 5 (by change d < 6; omega)]; ring
  · change d < 4 at hi
    calc
      _ = 2*basis f 5 + 2*basis f 8 := by
        change -f 0 3/3 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 5 (by change d < 6; omega), h 8 (by change d < 5; omega)]; ring
  · exact h 10 hi
  · change d < 4 at hi
    calc
      _ = -7*basis f 4/2 - 7*basis f 5 - 2*basis f 9 := by
        change 7*f 1 2/6 + 2*f 1 3/3 - 7*f 2 1/6 - 2*f 3 1/3 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 4 (by change d < 6; omega), h 5 (by change d < 6; omega), h 9 (by change d < 5; omega)]; ring
  · exact h 11 hi
  · exact h 12 hi
  · exact h 13 hi
  · exact h 14 hi
  · exact h 15 hi
  · change d < 3 at hi
    calc
      _ = basis f 11/4 + basis f 12/2 := by
        change -f 0 5/3 + f 0 7/6 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 11 (by change d < 4; omega), h 12 (by change d < 4; omega)]; ring
  · change d < 2 at hi
    calc
      _ = -basis f 11/4 - basis f 12/2 := by
        change f 0 5/3 - f 0 7/6 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 11 (by change d < 4; omega), h 12 (by change d < 4; omega)]; ring
  · change d < 2 at hi
    exact h 15 (by change d < 3; omega)
  · change d < 2 at hi
    calc
      _ = -basis f 11/2 - basis f 12 := by
        change 2*f 0 5/3 - f 0 7/3 = _
        simp [basis]
        ring
      _ = 0 := by rw [h 11 (by change d < 4; omega), h 12 (by change d < 4; omega)]; ring
  · exact h 16 hi
  · exact h 17 hi
  · exact h 18 hi
  · exact h 19 hi
  · exact h 20 hi
  · exact h 21 hi
  · exact h 22 hi
  · exact h 23 hi
  · exact h 24 hi
  · exact h 25 hi
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim
  · exact (Nat.not_lt_zero d hi).elim

theorem classified (f : Source) (d : ℕ) (hd : d ≤ 8) :
    Bounded addr (raw f) d ↔ ∀ i, d < level i → basis f i = 0 := by
  rw [bounded_iff addr_injective _ _ hd]
  refine ⟨fun h i hi => ?_, sufficient f d⟩
  rw [← selected_raw]
  exact h _ (by rw [selected_grade]; exact hi)

def ranks : Fin 9 → ℕ := ![26,24,16,15,10,8,2,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem count (d : Fin 9) : Fintype.card {i // d.val < level i} = ranks d := by
  fin_cases d <;> decide

theorem uniform_profile (d : Fin 9) :
    ∃ S : Submodule ℝ Source,
      (∀ f, f ∈ S ↔ Bounded addr (raw f) d.val) ∧ finrank ℝ (Source ⧸ S) = ranks d := by
  obtain ⟨S,hS,hc⟩ := measured_codim measure measure_onto (fun i => d.val < level i)
  refine ⟨S,fun f => ?_,hc.trans (count d)⟩
  rw [classified f d.val (by omega)]
  exact hS f

end Gromov.Physics.Projected.Profile
