module

public import gromov.curved.graded_second
public import gromov.curved.conormal_square_lift

@[expose] public section

/-! No. 42 for every three-dimensional source and q > 6, including q = 7. The remaining cases start at four into eleven. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Ambient
variable {n q : ℕ}

theorem three_seven : Case42 3 7 := by
  apply Graded.three_seven
  rintro P _ _ ⟨K,hK,_,p,ξ,ν,hν,A,b,c,t,rfl,hξ,hunit,hslow,ht,hm,h,hz,hu⟩
  by_contra hb
  have hc := A.count
  have hn : slots 3 = 6 := by decide
  have hd : slots 3 ≤ Fintype.card ν + 2 := by omega
  have hp := h.pencil hξ hm hd
  have hf := A.cubic hp hb hξ hunit (by omega)
  exact A.square_impossible hp (h.plane (h.rest_bound hξ hm hu hd)) hξ hslow hf ht hz (by decide)

theorem three (hq : 6 < q) : Case42 3 q := by
  by_cases h : q = 7
  · subst q; exact three_seven
  have : slots 3 = 6 := by decide
  exact manifold (by decide) (by omega)

theorem range42 (hn : 0 < n) (hq : slots n < q) (h : n ≤ 3 ∨ n + slots n ≤ q+2) :
    Case42 n q := by
  by_cases hs : n ≤ 2
  · exact proved_range hn hq (.inl hs)
  by_cases h3 : n = 3
  · subst n
    exact three hq
  exact Graded.second (by omega) (by omega)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 4 ≤ n → slots n < q → q+2 < slots n + n → Case42 n q :=
  Graded.residual_iff.trans (and_iff_right three_seven)

end Gromov.Curved.Conormal
end
