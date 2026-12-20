module
public import wave3.higher_freeness.layout
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness

theorem even_card (m : ℕ) (_hm : 3 ≤ m) :
    Fintype.card (Row (m*(m+1)) (Fin m)) = dimension (2*m) := by
  simp only [Row,Fintype.card_sum,Fintype.card_fin,dimension,Nat.choose_two_right]
  rw [show 2*m+2-1=2*m+1 by omega,show (2*m+2)*(2*m+1) =
    2*(m*(m+1)+(m*(m+1)+m)+1) by ring]
  omega

theorem odd_card (m : ℕ) (hm : 4 ≤ m) :
    Fintype.card (Row (m*(m+2)) (Fin 3 ⊕ Fin (m-1))) = dimension (2*m+1) := by
  simp only [Row,Fintype.card_sum,Fintype.card_fin,dimension,Nat.choose_two_right]
  rw [show 2*m+1+2-1=2*m+2 by omega,show (2*m+1+2)*(2*m+2) =
    2*(m*(m+2)+(m*(m+2)+(m+2))+1) by ring]
  omega

theorem even_layout (m : ℕ) (_hm : 3 ≤ m) :
    ∃ L : Layout (2*m) 0 (m*(m+1)) (Fin m),
      ∀ j, (L.ix (.inr (.inr j))).val = (0,2*j.val+2) := by
  let a : Fin m → Orders (2*m) := fun j => ⟨(0,2*j.val+2),by simp only; omega⟩
  have ha : Function.Injective a := by
    intro i j h
    have e := congrArg (fun z => z.val.2) h
    simp only [a] at e
    exact Fin.ext (by omega)
  have he (j) : degree (a j) % 2 = 0 := by simp only [degree,a]; omega
  have hs : Nat.card (Parity (2*m) (1-0)) = m*(m+1) := by
    rw [parity_card _ _ (by decide),show (2*m+(1-0))/2=m by omega]
  have hb : Nat.card (Parity (2*m) 0) = m*(m+1) + Fintype.card (Fin m) := by
    rw [parity_card _ _ (by decide),show (2*m+0)/2=m by omega,Fintype.card_fin]
    simp
    ring
  obtain ⟨L,hL⟩ := layout (by decide : 0 ≤ 1) a ha he hs hb
  exact ⟨L,fun j => congrArg Subtype.val (hL j)⟩

theorem odd_layout (m : ℕ) (hm : 4 ≤ m) :
    ∃ L : Layout (2*m+1) 1 (m*(m+2)) (Fin 3 ⊕ Fin (m-1)),
      (∀ j : Fin 3, (L.ix (.inr (.inr (.inl j)))).val = (2*m-3+2*j.val,0)) ∧
      (∀ j : Fin (m-1), (L.ix (.inr (.inr (.inr j)))).val = (0,5+2*j.val)) := by
  let a : Fin 3 ⊕ Fin (m-1) → Orders (2*m+1) :=
    Sum.elim (fun j => ⟨(2*m-3+2*j.val,0),by simp only; omega⟩)
      (fun j => ⟨(0,5+2*j.val),by simp only; omega⟩)
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) h <;> simp [a,Subtype.ext_iff] at h ⊢ <;> omega
  have he (j) : degree (a j) % 2 = 1 := by cases j <;> simp [degree,a]; omega
  have hs : Nat.card (Parity (2*m+1) (1-1)) = m*(m+2) := by
    rw [parity_card _ _ (by decide),show (2*m+1+(1-1))/2=m by omega]
  have hb : Nat.card (Parity (2*m+1) 1) = m*(m+2) + Fintype.card (Fin 3 ⊕ Fin (m-1)) := by
    rw [parity_card _ _ (by decide),show (2*m+1+1)/2=m+1 by omega,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,show 3+(m-1)=m+2 by omega]
    norm_num
    ring
  obtain ⟨L,hL⟩ := layout (by decide : 1 ≤ 1) a ha he hs hb
  exact ⟨L,fun j => congrArg Subtype.val (hL (.inl j)),
    fun j => congrArg Subtype.val (hL (.inr j))⟩
end Wave3.HigherFreeness
