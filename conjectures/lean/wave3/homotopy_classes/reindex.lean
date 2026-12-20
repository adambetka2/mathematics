module
public import wave3.homotopy_classes.base
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype I] in
lemma Null.reindex {M : Space I → Mat A} (h : Null M) (r c : B ≃ A) :
    Null (fun x => (M x).submatrix r c) := by
  obtain ⟨C,f,hf,hd,hp,h₀,h₁⟩ := h
  refine ⟨C.submatrix r c,fun t x => (f t x).submatrix r c,
    continuous_matrix fun i j => hf.matrix_elem (r i) (c j),?_,?_,?_,?_⟩
  · intro t x
    exact abs_ne_zero.mp ((abs_det_submatrix_equiv_equiv r c (f t x)).trans_ne
      (abs_ne_zero.mpr (hd t x)))
  · intro t i x
    simp only [hp]
  · simp [h₀]
  · simp [h₁]

def CrossNull (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∃ W : (Fin 2 × I) → Space (Fin 2 ⊕ I) → ℝ, (∀ j, Periodic (W j)) ∧
    Null (fun x => Matrix.of fun i j : Fin 2 × I => H (W i) (.inl j.1) (.inr j.2) x)

theorem CrossNull.transport (h : CrossNull I) (e : I ≃ J) : CrossNull J := by
  obtain ⟨W,hw,hn⟩ := h
  let ρ := Equiv.sumCongr (Equiv.refl (Fin 2)) e
  let τ := Equiv.prodCongr (Equiv.refl (Fin 2)) e.symm
  refine ⟨fun i => W (τ i) ∘ proj ρ,fun i => (hw _).pull ρ ρ.injective,?_⟩
  convert (hn.pull ρ ρ.injective).reindex τ τ using 1
  funext x
  ext i j
  have he := H_pull (hw (τ i)).smooth ρ ρ.injective (.inl j.1) (.inr (e.symm j.2))
  simpa [ρ,τ] using congrFun he x

end Wave3.Classes
