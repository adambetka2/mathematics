module
public import wave3.homotopy_classes.deform
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix
variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Null (M : Space I → Mat A) : Prop :=
  ∃ C, Deforms (fun x => M ((2:ℝ) • x)) (fun _ => C)

omit [Fintype I] in
lemma Null.det {M : Space I → Mat A} (h : Null M) (x : Space I) : (M x).det ≠ 0 := by
  obtain ⟨_,d⟩ := h
  simpa only [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using d.symm.end_det ((2:ℝ)⁻¹ • x)

lemma Null.pull {M : Space I → Mat A} (h : Null M) (ρ : I → J)
    (hi : Function.Injective ρ) : Null (M ∘ proj ρ) := by
  obtain ⟨C,f,hf,hd,hp,h₀,h₁⟩ := h
  refine ⟨C,fun t x => f t (proj ρ x),hf.comp (show Continuous
    (fun p : Time × Space J => (p.1,proj ρ p.2)) by fun_prop),fun _ _ => hd _ _,?_,?_,?_⟩
  · intro t j x
    simp only [map_add,map_smul]
    by_cases hj : ∃ i, ρ i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [proj_e ρ hi,hp]
    · rw [proj_off ρ j (not_exists.mp hj),smul_zero,add_zero]
  · simp [h₀]
  · simp [h₁]
end Wave3.Classes
