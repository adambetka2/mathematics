module
public import wave3.homotopy_classes.reindex
public import wave3.homotopy_classes.blocks
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


theorem CrossNull.sum (h : CrossNull I) (k : CrossNull J) : CrossNull (I ⊕ J) := by
  obtain ⟨F,hF,u⟩ := h
  obtain ⟨G,hG,v⟩ := k
  let ρ : Fin 2 ⊕ I → Fin 2 ⊕ I ⊕ J := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let σ : Fin 2 ⊕ J → Fin 2 ⊕ I ⊕ J := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  have hr : Function.Injective ρ := by rintro (i|i) (j|j) <;> simp [ρ]
  have hs : Function.Injective σ := by rintro (i|i) (j|j) <;> simp [σ]
  let τ := Equiv.prodSumDistrib (Fin 2) I J
  let W := Sum.elim (fun a => F a ∘ proj ρ) (fun b => G b ∘ proj σ)
  refine ⟨W ∘ τ,?_,?_⟩
  · rintro ⟨i,j|j⟩
    · exact (hF (i,j)).pull _ hr
    · exact (hG (i,j)).pull _ hs
  convert ((u.pull ρ hr).block (v.pull σ hs)).reindex τ τ using 1
  funext x
  ext ⟨i,j|j⟩ ⟨a,b|b⟩
  · exact congrFun (H_pull (hF (i,j)).smooth ρ hr (.inl a) (.inr b)) x
  · have off : ∀ t, ρ t ≠ .inr (.inr b) := by rintro (t|t) <;> simp [ρ]
    exact congrFun (H_off (hF (i,j)).smooth ρ (.inl a) _ off) x
  · have off : ∀ t, σ t ≠ .inr (.inl b) := by rintro (t|t) <;> simp [σ]
    exact congrFun (H_off (hG (i,j)).smooth σ (.inl a) _ off) x
  · exact congrFun (H_pull (hG (i,j)).smooth σ hs (.inl a) (.inr b)) x

open FreeTori.Mixed

def indexCross (n : ℕ) : Fin 2 × Fin n ≃ Block n where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem CrossNull.of_seed {n : ℕ} {U V : Fin n → ℝ → ℝ} {N : ℝ}
    (hw : ∀ i, Periodic (Mixed.W U V N i)) (hn : Null (Mixed.A U V N)) :
    CrossNull (Fin n) := by
  refine ⟨Mixed.W U V N ∘ indexCross n,fun _ => hw _,?_⟩
  convert hn.reindex (indexCross n) (indexCross n) using 1
  funext x
  ext i ⟨j,l⟩
  fin_cases j <;> rfl

end Wave3.Classes
