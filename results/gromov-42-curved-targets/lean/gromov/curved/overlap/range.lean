module

public import gromov.curved.overlap.exclude

@[expose] public section

/-! Generic curved infinitesimal invertibility when n ≤ 3(q − s) + 5. The first new case is 11 into 68. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Overlap

open Gromov.Jets Ambient
variable {n q : ℕ}

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h3 : n ≤ 3 * (q - slots n) + 5) : Case42 n q := by
  by_cases h2 : n ≤ 8 ∨ n ≤ 3 * (q - slots n) + 4
  · exact Many.range42 hn hq h2
  have ha : q - slots n + 1 + 8 ≤ n := by omega
  have hq' : slots n + 2 ≤ q := by omega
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
  apply no_moving ha hq' h3
  exact Slice.displaced (by omega) hq hu hp hI ht (fun h =>
    no_persistent ha hq' h3 (Coisotropic.persistent hn hq hu hp hb h))

theorem eleven_sixty_eight : Case42 11 68 := range42 (by decide) (by decide) (by decide)
theorem fourteen_one_oh_eight : Case42 14 108 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 9 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h3 : n ≤ 3 * (q - slots n) + 5
  · exact range42 hn hq h3
  exact h n q (by omega) hq (by omega)


end Gromov.Curved.Conormal.Overlap
end
