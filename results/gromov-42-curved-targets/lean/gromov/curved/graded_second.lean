module

public import gromov.curved.graded_border
public import gromov.curved.conormal_square_cost

@[expose] public section

/-! An arbitrary target metric in all dimensions n ≥ 4, q ≥ s+n−2. The residual statement separates 3 into 7 from n ≥ 4. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

theorem second (hn : 4 ≤ n) (hq : n + slots n ≤ q+2) :
    Case42 n q := by
  by_cases hh : n + slots n ≤ q+1
  · exact Conormal.manifold (by omega) hh
  apply next_case (by omega) (by omega)
  rintro P _ _ ⟨K,hK,_,p,ξ,ν,hν,A,b,c,t,_,hξ,_,_,_,hm,h,_,_⟩
  have := A.count
  exact (h.excludes hn hξ hm (by omega)).elim

theorem four_twelve : Case42 4 12 := second (by decide) (by decide)

theorem five_eighteen : Case42 5 18 := second (by decide) (by decide)

theorem residual_iff : Conjecture42 ↔ Case42 3 7 ∧
    ∀ n q, 4 ≤ n → slots n < q → q+2 < slots n + n → Case42 n q := by
  refine ⟨fun h => ⟨h 3 7 (by decide) (by decide),fun n q hn hq _ => h n q (by omega) hq⟩,?_⟩
  rintro ⟨h₃,h⟩
  apply Conormal.remaining_iff.mpr
  intro n q hn hq hg
  by_cases hd : n = 3
  · subst n
    have hs : slots 3 = 6 := by decide
    obtain rfl : q = 7 := by omega
    exact h₃
  by_cases hh : n + slots n ≤ q+2
  · exact second (by omega) hh
  exact h n q (by omega) hq (by omega)

end Graded
end Ambient

end Gromov.Curved.Conormal
end
