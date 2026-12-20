module

public import gromov.curved.quadratic.response

@[expose] public section

/-! Exclude the equality case of the displaced rank bound, including every remaining six-dimensional source. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic

open Gromov.Jets Ambient
variable {n q : ℕ}

theorem exclude (hn : 6 ≤ n) (h2 : n + 2 * slots n ≤ 2 * (q+2))
    (hd : Slice.Defect n q) : False := by
  obtain ⟨K,hK,_,p,ξ,ν,hν,A,b,c,t,hf,hξ,hbc,hc,Q,hQ,hl⟩ := hd
  have ht : Tight A.mat ξ b c t := by
    refine ⟨hbc,hc,hξ,?_,hf.fixed A⟩
    have := A.count
    have := hbc.fixed_double hξ hc (hf.fixed A)
    omega
  obtain ⟨d,⟨B⟩⟩ := ht.board hn
  apply B.impossible hn ht hf (Slice.prime _ hQ.1.1) hl
  · intro F hF G hG
    exact Vanishes.bracket hF hG hQ.1.1 commute
  · exact fun F hF => hF.vanishes system commute hQ

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2)) : Case42 n q := by
  by_cases hs : n ≤ 5
  · exact Slice.range42 hn hq (by omega)
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  exact exclude (by omega) h2 (Slice.displaced (by omega) hq hu hp hI ht
    (Graded.no_persistence (by omega) hq h2 hp hb))

theorem six_twenty_two : Case42 6 22 := range42 (by decide) (by decide) (by decide)
theorem eight_thirty_eight : Case42 8 38 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 7 ≤ n → slots n < q → 2*(q+2) < 2*slots n+n → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h2 : n + 2*slots n ≤ 2*(q+2)
  · exact range42 hn hq h2
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Quadratic
end
