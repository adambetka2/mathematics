module
public import wave3.homotopy_classes.base
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix
variable {I A B : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {M : Space I → Mat A} {N : Space I → Mat B}

omit [Fintype I] in
lemma Null.lower (h : Null M) (k : Null N) (P : Space I → Matrix B A ℝ)
    (hc : Continuous P) (hp : ∀ i x, P (x + (2*Real.pi) • e i) = P x) :
    Null (fun x => fromBlocks (M x) 0 (P x) (N x)) := by
  obtain ⟨C,f,hf,df,pf,f₀,f₁⟩ := h
  obtain ⟨D,g,hg,dg,pg,g₀,g₁⟩ := k
  let R (t : Time) (x : Space I) := (1-t.val) • P ((2:ℝ) • x)
  have hr : Continuous (Function.uncurry R) := by
    unfold Function.uncurry R
    fun_prop
  refine ⟨fromBlocks C 0 0 D,fun t x => fromBlocks (f t x) 0 (R t x) (g t x),
    hf.matrix_fromBlocks continuous_const hr hg,?_,?_,?_,?_⟩
  · intro t x
    rw [det_fromBlocks_zero₁₂]
    exact mul_ne_zero (df _ _) (dg _ _)
  · intro t i x
    simp only [pf,pg,R,smul_add]
    simp only [two_smul,← add_assoc,hp]
  · simp [R,f₀,g₀]
  · simp [R,f₁,g₁]

omit [Fintype I] in
lemma Null.block (h : Null M) (k : Null N) :
    Null (fun x => fromBlocks (M x) 0 0 (N x)) :=
  h.lower k (fun _ => 0) continuous_const (fun _ _ => rfl)
end Wave3.Classes
