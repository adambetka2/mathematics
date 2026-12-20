module

public import gromov.curved.reorder.exclude

@[expose] public section

/-! Generic inversion through the remaining nullity-two range when q − s ≥ 5. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Reorder

open Gromov.Jets Ambient
variable {n q : ℕ}

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
      n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)) : Case42 n q := by
  by_cases h2 : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5
  · exact Layer.range42 hn hq h2
  have ha : 10 ≤ n := by omega
  have hq' : slots n + 3 ≤ q := by omega
  have h3 := (h.resolve_left (by omega)).resolve_left (by omega)
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra h; exact ht (Conditions.tests (many h _))
  apply no_moving ha hq' h3.1 h3.2
  exact Slice.displaced (by omega) hq hu hp hI ht (fun h =>
    no_persistent ha hq' h3.1 h3.2 (Coisotropic.persistent hn hq hu hp hb h))

theorem fifteen_123 : Case42 15 123 := range42 (by decide) (by decide) (by decide)
theorem nineteen_194 : Case42 19 194 := range42 (by decide) (by decide) (by decide)
theorem twenty_three_281 : Case42 23 281 := range42 (by decide) (by decide) (by decide)

theorem through_two (hn : 0 < n) (hq : slots n + 5 ≤ q)
    (hu : n < 3 * (q - slots n + 3)) : Case42 n q :=
  range42 hn (by omega) (by omega)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
      (4 * (q - slots n) + 4 ≤ n ∨ 3 * (q - slots n + 3) ≤ n) → Case42 n q := by
  refine ⟨fun h n q hn hq _ _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h3 : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
      n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)
  · exact range42 hn hq h3
  exact h n q (by omega) hq (by omega) (by omega)

end Gromov.Curved.Conormal.Reorder
end
