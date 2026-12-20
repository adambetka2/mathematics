module
public import wave3.homotopy_classes.pivot
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real
variable {I J : Type} [DecidableEq I] [Fintype J] [LinearOrder J]
  {a : Space I → ℝ} {L : ℝ → Mat J}

lemma Deforms.at_zero {A B : Space I → Mat J} (h : Deforms A B) :
    Deforms (fun _ : Space I => A 0) (fun _ => B 0) := by
  obtain ⟨f,hf,hd,_,rfl,rfl⟩ := h
  exact ⟨fun t _ => f t 0,hf.comp (show Continuous (fun p : Time × Space I => (p.1,(0 : Space I)))
    by fun_prop),fun t _ => hd t 0,fun _ _ _ => rfl,rfl,rfl⟩

lemma interpolate {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0)
    (x y : ℝ) (t : Time) : (1-t.val)*f x + t.val*f y ≠ 0 := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  rcases lt_or_gt_of_ne (hn x) with h|h
  · have g : f y < 0 := by
      by_contra! e
      obtain ⟨z,hz⟩ := intermediate_value_univ x y hc ⟨h.le,e⟩
      exact hn z hz
    rcases h₀.eq_or_lt with e|ht
    · simp [← e,hn]
    exact ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h₁) h.le) (mul_neg_of_pos_of_neg ht g))
  · have g : 0 < f y := by
      by_contra! e
      obtain ⟨z,hz⟩ := intermediate_value_univ y x hc ⟨e,h.le⟩
      exact hn z hz
    rcases h₀.eq_or_lt with e|ht
    · simp [← e,hn]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁)
      h.le) (mul_pos ht g))

lemma triangular (h : Circuit L) (ha : Phase a) (hu : ∀ t, (L t).IsUpperTriangular) :
    Deforms (fun x => L (2*a x)) (fun _ => L 0) := by
  have hc := ha.cont
  let m := fun (t : Time) (x : Space I) => (1-t.val) • L (2*a x) + t.val • L 0
  refine ⟨m,?_,?_,?_,?_,?_⟩
  · have hl := h.cont
    unfold Function.uncurry m
    fun_prop
  · intro t x
    have hh : (m t x).IsUpperTriangular := by
      intro i j hij
      simp only [m,Matrix.add_apply,Matrix.smul_apply,hu _ hij,smul_zero,add_zero]
    rw [det_of_isUpperTriangular hh]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply interpolate (h.smooth i i).continuous _ (2*a x) 0 t
    intro r
    have hd := h.det r
    rw [det_of_isUpperTriangular (hu r),Finset.prod_ne_zero_iff] at hd
    exact hd i (Finset.mem_univ _)
  · intro t i x
    simp only [m,ha.period h.period]
  · simp [m]
  · simp [m]
end Wave3.Classes
