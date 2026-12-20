module

public import gromov.curved.degeneration.series

@[expose] public section

/-! Any exceptional prime without the required map tests forces infinitely many independent new target equations over each underlying minimal prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def InfiniteLoss (Q P : Ideal (Pol n q)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
    RingHom.ker p = Q ∧ ∀ E, Sequence E p P

theorem infinite_loss (h : Collapse P) (hQ : Q ∈ (I n q).minimalPrimes)
    (hl : Q ≤ P) : InfiniteLoss Q P := by
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at Q hQ.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  exact ⟨K,hK,this,p,rfl,fun E => sequence E h.1 h.2.2.2.1 hl (h.2.2.2.2.2 _ hQ hl).2.1⟩

theorem obstruction (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    10 ≤ n ∧ q - slots n ≤ (n-6)/3 ∧ ∃ P : Ideal (Pol n q), Collapse P ∧
      ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P → InfiniteLoss Q P := by
  obtain ⟨hn',hr,P,hP⟩ := necessary hn hq h
  exact ⟨hn',hr,P,hP,fun _ => infinite_loss hP⟩

theorem finish (h : ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
    ∀ P : Ideal (Pol n q), P.IsPrime → I n q ≤ P → ¬Ambient.Tests P →
      ∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧ ¬InfiniteLoss Q P) : Conjecture42 := by
  apply sufficient
  intro n q hn hq hr P hP
  obtain ⟨Q,hQ,hl,he⟩ := h n q hn hq hr P hP.1 hP.2.1 hP.2.2.1
  exact he (infinite_loss hP hQ hl)

theorem ten_fifty_six (h : ¬Case42 10 56) :
    (Persistent 10 56 ∨ Moving 10 56) ∧
    ∃ P : Ideal (Pol 10 56), Collapse P ∧
      ∀ Q ∈ (I 10 56).minimalPrimes, Q ≤ P → InfiniteLoss Q P := by
  exact ⟨(Coisotropic.alternative (by decide) (by decide) h).2.2,
    (obstruction (by decide) (by decide) h).2.2⟩

end Gromov.Curved.Conormal.Degeneration
end
