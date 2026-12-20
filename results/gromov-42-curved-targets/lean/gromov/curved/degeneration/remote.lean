module

public import gromov.curved.degeneration.extract

@[expose] public section

/-! A drop from unbounded to bounded map order requires a strict specialization of pure target coefficients outside every finite set of letters. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

def initial (n q b : ℕ) : Finset (Address n q) :=
  Finset.univ.image (fun z : Fin q × Box n (b+1) => Sum.inl (z.1,Gromov.Jets.coord z.2))

lemma in_initial {b : ℕ} (t : Universal.Index n q) (ha : deg t.2 ≤ b) :
    Sum.inl t ∈ initial n q b := by
  have hb (i : Fin n) : t.2 i ≤ b :=
    (Finset.single_le_sum (f := t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha
  exact Finset.mem_image.mpr
    ⟨(t.1,fun i => ⟨t.2 i,Nat.lt_succ_of_le (hb i)⟩),Finset.mem_univ _,rfl⟩

def Distant (Q P : Ideal (Pol n q)) : Prop :=
  ∀ E : Finset (Address n q), ∃ f ∈ P, f ∉ Q ∧
    ∀ a ∈ f.vars, a ∉ E ∧ ∃ j, a = Sum.inr j

theorem distant (hP : P.IsPrime) (hQ : Q.IsPrime) (hb : Bounded P) (hl : Q ≤ P)
    (hn : ¬Bounded Q) : Distant Q P := by
  intro E
  obtain ⟨b,hb⟩ := hb
  let S := E ∪ initial n q b
  let A := {f | f ∈ tail S ∧ f ∈ P}
  have low (f) (hf : f ∈ A) (t : Universal.Index n q) (ha : deg t.2 ≤ b) :
      Ambient.diff t f = 0 := hf.1 _ (Finset.mem_union.mpr (Or.inr (in_initial t ha)))
  have hz (f) (hf : f ∈ A) (l : Fin q) : Ambient.diff (l,0) f = 0 :=
    low f hf _ (by simp [deg])
  have hd : ∀ f ∈ A, ∀ t, Ambient.diff t f ∈ A := by
    intro f hf t
    refine ⟨tail_diff S hf.1 t,?_⟩
    rcases le_total b (deg t.2) with h|h
    · exact hb _ h f hf.2
    rw [low f hf t h]
    exact P.zero_mem
  have hp := (prime_iff hP hd hz).mp fun _ hf => hf.2
  obtain ⟨f,hf,hP',hne⟩ := after_forgetting S hQ ⟨b,hb⟩ hl hn
  have hh : ¬∀ g ∈ A, discardMap g ∈ Q :=
    fun h => hne ((prime_iff hQ hd hz).mpr h f ⟨hf,hP'⟩)
  push Not at hh
  obtain ⟨g,hg,hne'⟩ := hh
  refine ⟨discardMap g,hp g hg,hne',fun a ha => ⟨fun he => used ha ?_,?_⟩⟩
  · exact discard_tail S hg.1 _ (Finset.mem_union.mpr (Or.inl he))
  cases a with
  | inl t => exact (used ha (discard_diff g t)).elim
  | inr j => exact ⟨j,rfl⟩

theorem remote (h : Collapse P) (hQ : Q ∈ (I n q).minimalPrimes)
    (hl : Q ≤ P) : Distant Q P :=
  distant h.1 hQ.1.1 h.2.2.2.1 hl (h.2.2.2.2.2 Q hQ hl).2.1

theorem remote_necessary (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    10 ≤ n ∧ q - slots n ≤ (n-6)/3 ∧ ∃ P : Ideal (Pol n q), Collapse P ∧
      ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P → Distant Q P := by
  obtain ⟨hn',hr,P,hP⟩ := necessary hn hq h
  exact ⟨hn',hr,P,hP,fun _ => remote hP⟩

theorem remote_sufficient (h : ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
    ∀ P : Ideal (Pol n q), Collapse P → ∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧ ¬Distant Q P) :
    Conjecture42 := by
  apply sufficient
  intro n q hn hq hr P hP
  obtain ⟨Q,hQ,hl,he⟩ := h n q hn hq hr P hP
  exact he (remote hP hQ hl)

end Gromov.Curved.Conormal.Degeneration
end
