module
public import wave3.homotopy_classes.add
public import wave3.homotopy_classes.small
public import wave3.homotopy_classes.product
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori
variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [DecidableEq A]

def Ready (I : Type) [Fintype I] [DecidableEq I] :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (σ : A → Slot I) (F : A → Space I → ℝ),
    Fintype.card A = Fintype.card I * (Fintype.card I + 3) / 2 ∧ Covers σ ∧
    (∀ i, Periodic (F i)) ∧ Null (frame σ F)

lemma Ready.transfer (h : Ready I) (r : I ≃ J) : Ready J := by
  obtain ⟨B,_,_,σ,F,hc,hs,hf,hd⟩ := h
  refine ⟨B,inferInstance,inferInstance,liftSlot r ∘ σ,fun i => F i ∘ proj r,?_,?_,
    fun i => (hf i).pull _ r.injective,?_⟩
  · rwa [← Fintype.card_congr r]
  · constructor
    · intro i
      obtain ⟨k,rfl⟩ := r.surjective i
      obtain ⟨l,e⟩ := hs.1 k
      exact ⟨l,by simp [e,liftSlot]⟩
    · intro i j
      obtain ⟨k,rfl⟩ := r.surjective i
      obtain ⟨m,rfl⟩ := r.surjective j
      obtain ⟨l,e|e⟩ := hs.2 k m <;> exact ⟨l,by simp [e,liftSlot]⟩
  · convert hd.pull r r.injective using 1
    funext x
    ext i j
    exact entry_pull (hf i) r r.injective x (σ j)

lemma cover_two : Covers order2 := by unfold Covers; decide
lemma cover_three : Covers order3 := by unfold Covers; decide

theorem three : DeLeoThree :=
  realize cover_three Tri.regular null_three

lemma Ready.step (h : Ready I) (hi : 2 ≤ Fintype.card I) : Ready (Fin 2 ⊕ I) := by
  obtain ⟨B,_,_,σ,F,hb,hs,hf,hd⟩ := h
  obtain ⟨W,hw,dw⟩ := cross_null _ hi I rfl
  obtain ⟨hp,d⟩ := combine FreeTori.Two.two_free.regular hf null_two hd hw dw
  refine ⟨(Fin 5 ⊕ B) ⊕ (Fin 2 × I),inferInstance,inferInstance,join order2 σ,
    stack FreeTori.Two.F F W,?_,cover_two.joined hs,hp,d⟩
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hb]
  generalize Fintype.card I = n
  rw [show (2+n)*(2+n+3) = n*(n+3)+2*(5+2*n) by ring]
  omega

theorem ready (n : ℕ) (hn : 2 ≤ n) : Ready (Fin n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 2
    · subst n
      exact ⟨Fin 5,inferInstance,inferInstance,order2,FreeTori.Two.F,by simp,
        cover_two,FreeTori.Two.two_free.regular,null_two⟩
    by_cases h' : n = 3
    · subst n
      exact ⟨Fin 9,inferInstance,inferInstance,order3,Tri.F,by simp,
        cover_three,Tri.regular,null_three⟩
    have d := (ih (n-2) (by omega) (by omega)).step (by simp;omega)
    exact d.transfer (Fintype.equivOfCardEq (by simp;omega))
end Wave3.Classes
