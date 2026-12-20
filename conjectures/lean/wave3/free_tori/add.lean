module
public import wave3.free_tori.pull
@[expose] public section
noncomputable section
namespace Wave3.FreeTori

theorem cross_add {a b d : ℕ} (h : ExistsCross a b) (k : ExistsCross a d) :
    ExistsCross a (b+d) := by
  obtain ⟨I,J,A,_,_,_,_,_,hi,hj,ha,F,hf⟩ := h
  obtain ⟨I',K,B,_,_,_,_,_,hi',hk,hb,G,hg⟩ := k
  let l := Fintype.equivOfCardEq (hi'.trans hi.symm)
  let ρ : I ⊕ J → I ⊕ J ⊕ K := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let σ : I' ⊕ K → I ⊕ J ⊕ K := Sum.elim (Sum.inl ∘ l) (Sum.inr ∘ Sum.inr)
  have hr : Function.Injective ρ := by rintro (i|i) (j|j) <;> simp [ρ]
  have hs : Function.Injective σ := by rintro (i|i) (j|j) <;> simp [σ]
  refine ⟨I,J ⊕ K,A ⊕ B,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hi,by simp [hj,hk],by simp [ha,hb,Nat.mul_add],
    Sum.elim (fun a => F a ∘ proj ρ) (fun b => G b ∘ proj σ),?_,?_⟩
  · rintro (i|j)
    · exact (hf.regular i).pull _ hr
    · exact (hg.regular j).pull _ hs
  intro x g
  obtain ⟨u,hu⟩ := hf.onto (proj ρ x) (fun i j => g i (.inl j))
  obtain ⟨v,hv⟩ := hg.onto (proj σ x) (fun i j => g (l i) (.inr j))
  refine ⟨Sum.elim u v,?_⟩
  rintro i (j|j)
  · have off : ∀ a, σ a ≠ .inr (.inl j) := by rintro (a|a) <;> simp [σ]
    have on (a) : H (F a ∘ proj ρ) (.inl i) (.inr (.inl j)) =
        H (F a) (.inl i) (.inr j) ∘ proj ρ :=
      H_pull (hf.regular a).smooth ρ hr (.inl i) (.inr j)
    simp [Fintype.sum_sum_type,on,H_off (hg.regular _).smooth σ _ _ off,hu]
  · obtain ⟨i,rfl⟩ := l.surjective i
    have off : ∀ a, ρ a ≠ .inr (.inr j) := by rintro (a|a) <;> simp [ρ]
    have on (a) : H (G a ∘ proj σ) (.inl (l i)) (.inr (.inr j)) =
        H (G a) (.inl i) (.inr j) ∘ proj σ :=
      H_pull (hg.regular a).smooth σ hs (.inl i) (.inr j)
    simp [Fintype.sum_sum_type,on,H_off (hf.regular _).smooth ρ _ _ off,hv]

theorem cross_generate {a : ℕ} (two : ExistsCross a 2) (three : ExistsCross a 3)
    (n : ℕ) (h : 2 ≤ n) : ExistsCross a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n = 2
    · exact h2 ▸ two
    by_cases h3 : n = 3
    · exact h3 ▸ three
    have H := cross_add two (ih (n-2) (by omega) (by omega))
    rwa [show 2 + (n-2) = n by omega] at H
end Wave3.FreeTori
