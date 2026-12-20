module
public import wave3.homotopy_classes.compact
public import wave3.homotopy_classes.deform
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Space I → Mat J} {F : J → Space I → ℝ} (σ : J → Slot I)

def dilation (n : ℕ) (t : Time) := 1 + t.val * ((n:ℝ)-1)

lemma deform_twist (ha : Formal A) (hf : ∀ i, Periodic (F i))
    (hd : ∀ x, (frame σ F x).det ≠ 0) :
    ∀ᶠ n : ℕ in atTop, Deforms (fun x => A x * frame σ F ((n:ℝ) • x))
      (frame σ (twist A F n)) := by
  filter_upwards [uniform σ ha hf hd,eventually_gt_atTop 0] with n h hn
  let L (t : Time) := diagonal (fun j => weight (dilation n t) (σ j))
  have hl (t) : (L t).det ≠ 0 := by
    have hu : 0 < dilation n t :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg t.property.1
        (sub_nonneg.mpr (by exact_mod_cast hn)))
    rw [show L t = _ from rfl,Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases σ i <;> simp only [weight] <;> positivity
  have hc : Continuous L := by
    apply continuous_matrix
    intro i j
    by_cases e : i = j
    · subst j
      simp only [L,diagonal_apply_eq]
      cases σ i <;> simp only [weight,dilation] <;> fun_prop
    · simp [L,diagonal_apply_ne _ e,continuous_const]
  refine ⟨fun t x => model σ A F (t.val*(n:ℝ)⁻¹) x ((n:ℝ) • x) * L t,
    ?_,?_,?_,?_,?_⟩
  · exact (model_cont σ ha hf (r := fun p : Time × Space I => p.1.val*(n:ℝ)⁻¹)
      (x := Prod.snd) (y := fun p => (n:ℝ) • p.2)
      (by fun_prop) continuous_snd (by fun_prop)).mul (hc.comp continuous_fst)
  · intro t x
    rw [det_mul]
    exact mul_ne_zero (h _ _ _) (hl t)
  · intro t i x
    dsimp only
    rw [smul_add]
    congr 1
    simpa using model_period σ ha hf (t.val*(n:ℝ)⁻¹) x ((n:ℝ) • x) i 1 n
  · have l : L 0 = 1 := by
      have hw : (fun j => weight (dilation n 0) (σ j)) = fun _ => 1 := by
        funext j
        cases σ j <;> simp [weight,dilation]
      unfold L
      rw [hw,diagonal_one]
    funext x
    simp [l,zero_model]
  · funext x
    rw [twist_frame σ ha hf hn]
    simp [L,dilation]
end Wave3.Classes
