module

public import gromov.curved.many.exclude

@[expose] public section

/-! Generic curved infinitesimal invertibility through dimension eight and in the range n ≤ 3(q − s) + 4. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Gromov.Jets Ambient
variable {n q : ℕ}

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h3 : n ≤ 8 ∨ n ≤ 3 * (q - slots n) + 4) : Case42 n q := by
  by_cases h2 : n + 2 * slots n ≤ 2 * (q+2) + 2
  · exact Mixed.range42 hn hq h2
  have ha : q - slots n + 8 ≤ n := by omega
  have hh : n ≤ 3 * (q - slots n) + 4 := by omega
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
  apply no_moving ha hq hh
  exact Slice.displaced (by omega) hq hu hp hI ht (fun h =>
    no_persistent ha hq hh (Coisotropic.persistent hn hq hu hp hb h))

theorem thirteen_ninety_four : Case42 13 94 := range42 (by decide) (by decide) (by decide)
theorem sixteen_one_forty : Case42 16 140 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 9 ≤ n → slots n < q → q - slots n ≤ (n-5)/3 → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h3 : n ≤ 8 ∨ n ≤ 3 * (q - slots n) + 4
  · exact range42 hn hq h3
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Many
end
