module

public import gromov.curved.degeneration.loss

@[expose] public section

/-! A dimension-independent exclusion at generic components. Every remaining failure would need a strict specialization of every underlying component. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

theorem generic_tests (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hQ : Q ∈ (I n q).minimalPrimes) : Ambient.Tests Q := by
  by_contra ht
  exact ht (Conditions.tests (many
    (minimal_unbounded hn hq hu hQ.1.1 ht hQ le_rfl) _))

def Collapse (P : Ideal (Pol n q)) : Prop :=
  P.IsPrime ∧ I n q ≤ P ∧ ¬Ambient.Tests P ∧ Bounded P ∧
    (∃ Q ∈ (I n q).minimalPrimes, Q ≤ P) ∧
    ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P →
      Q < P ∧ ¬Bounded Q ∧ (∀ k, Conditions Q k) ∧ Loss Q P

theorem collapse (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hI : I n q ≤ P) (ht : ¬Ambient.Tests P) : Collapse P := by
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  refine ⟨hp,hI,ht,hb,Ideal.exists_minimalPrimes_le hI,fun Q hQ hl => ?_⟩
  have hh := minimal_unbounded hn hq hu hp ht hQ hl
  exact ⟨lt_of_le_of_ne hl (fun he => hh (he.symm ▸ hb)),hh,many hh,loss hb hl hh⟩

theorem necessary (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    10 ≤ n ∧ q - slots n ≤ (n-6)/3 ∧ ∃ P : Ideal (Pol n q), Collapse P := by
  have hh : ¬(n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5) := fun he => h (Layer.range42 hn hq he)
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  refine ⟨by omega,by omega,?_⟩
  by_contra he
  apply h
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  exact he ⟨P,collapse hn hq hu hp hI ht⟩

theorem sufficient (h : ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
    ∀ P : Ideal (Pol n q), ¬ Collapse P) : Conjecture42 := by
  intro n q hn hq
  by_contra he
  obtain ⟨hn',hr,P,hP⟩ := necessary hn hq he
  exact h n q hn' hq hr P hP

end Gromov.Curved.Conormal.Degeneration
end
