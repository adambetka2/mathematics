module

public import gromov.curved.degeneration.moving

@[expose] public section

/-! At a bad specialization every underlying minimal prime must lose triangular systems of arbitrarily many independent high-order derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

theorem minimal_unbounded (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hQ : Q ∈ (I n q).minimalPrimes)
    (hl : Q ≤ P) : ¬Bounded Q := by
  by_cases hs : Stable (horizontal q) Q
  · exact stable_unbounded hn hq hQ hs
  exact moving_unbounded hn hq hu hp ht hQ hl hs

def Loss (Q P : Ideal (Pol n q)) :=
  ∀ b k : ℕ, ∃ (f : Fin k → Pol n q) (t : Fin k → Universal.Index n q),
    (∀ i, b ≤ deg (t i).2 ∧ f i ∈ Q ∧ Ambient.diff (t i) (f i) ∉ Q) ∧
    (∀ i j, i < j → Ambient.diff (t j) (f i) = 0) ∧
      ∀ i j, Ambient.diff (t j) (f i) ∈ P

theorem loss (hb : Bounded P) (hl : Q ≤ P) (h : ¬Bounded Q) : Loss Q P := by
  classical
  obtain ⟨c,hc⟩ := hb
  intro b k
  suffices ∃ (f : Fin k → Pol n q) (t : Fin k → Universal.Index n q),
      (∀ i, b+c ≤ deg (t i).2 ∧ f i ∈ Q ∧ Ambient.diff (t i) (f i) ∉ Q) ∧
      ∀ i j, i < j → Ambient.diff (t j) (f i) = 0 by
    obtain ⟨f,t,hf,ht⟩ := this
    exact ⟨f,t,fun i => ⟨le_trans (Nat.le_add_right _ _) (hf i).1,(hf i).2⟩,ht,
      fun i j => hc _ (le_trans (Nat.le_add_left _ _) (hf j).1) _ (hl (hf i).2.1)⟩
  induction k with
  | zero => exact ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  | succ k ih =>
    obtain ⟨f,t,hf,ht⟩ := ih
    let s := Finset.univ.biUnion (fun i => (f i).vars)
    unfold Bounded at h
    push Not at h
    obtain ⟨v,hv,g,hg,hd⟩ := h (s.sup Ambient.height + b + c + 1)
    have hz (i) : Ambient.diff v (f i) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hi
      have hh : Sum.inl v ∈ s := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      have hx : deg v.2 ≤ s.sup Ambient.height := Finset.le_sup (f := Ambient.height) hh
      omega
    refine ⟨Fin.snoc f g,Fin.snoc t v,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using
          (show b+c ≤ deg v.2 ∧ g ∈ Q ∧ Ambient.diff v g ∉ Q from ⟨by omega,hg,hd⟩)
      | cast j => simpa only [Fin.snoc_castSucc] using hf j
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last,Fin.snoc_castSucc,hz]
      | cast j => rw [Fin.snoc_castSucc,Fin.snoc_castSucc]; exact ht i j (by simpa using hij)

end Gromov.Curved.Conormal.Degeneration
end
