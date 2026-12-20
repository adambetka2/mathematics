module
public import wave3.homotopy_classes.model
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Space I → Mat J} {F : J → Space I → ℝ} (σ : J → Slot I)

omit [Fintype I] in
theorem reduce {Y : Type} {f : Space I → Y} (hf : ∀ i x, f (x + (2*π) • e i) = f x) (s : Finset I) (x : Space I) :
    ∃ y, f x = f y ∧ ∀ i ∈ s, y i ∈ Set.Icc (0:ℝ) (2*π) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hs⟩ := ih
    let a := y - (y i) • e i
    have hp : Function.Periodic (fun t : ℝ => f (a + t • e i)) (2*π) := by
      intro t
      simp only [add_smul,← add_assoc,hf]
    obtain ⟨t,ht,he⟩ := hp.exists_mem_Ico₀ two_pi_pos (y i)
    refine ⟨a + t • e i,hy.trans (by simpa [a] using he),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simpa [a,e] using (show t ∈ Set.Icc (0:ℝ) (2*π) from ⟨ht.1,ht.2.le⟩)
    · have hki : k ≠ i := by rintro rfl; contradiction
      simpa [a,e,hki] using hs k hk

lemma uniform (ha : Formal A) (hf : ∀ i, Periodic (F i)) (hd : ∀ x, (frame σ F x).det ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : Time) (x y : Space I),
      (model σ A F (t.val*(n:ℝ)⁻¹) x y).det ≠ 0 := by
  let K := Set.Icc (0 : Space I) (fun _ => 2*π)
  let m := fun p : ℝ × Time × K × K =>
    model σ A F (p.2.1.val*p.1) p.2.2.1 p.2.2.2
  have hc : Continuous m :=
    model_cont σ ha hf (r := fun p : ℝ × Time × K × K => p.2.1.val*p.1)
      (x := fun p => p.2.2.1.val) (y := fun p => p.2.2.2.val)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hz (q : Time × K × K) : (m (0,q)).det ≠ 0 := by
    simp only [m,mul_zero,zero_model,det_mul]
    exact mul_ne_zero (ha.2 _) (hd _)
  filter_upwards [HigherFreeness.Scaling.tube m hc hz] with n hn
  intro t x y
  let r := t.val*(n:ℝ)⁻¹
  obtain ⟨a,ea,ha'⟩ := reduce (f := fun z => model σ A F r z y)
    (fun l z => by simpa using model_period σ ha hf r z y l 1 0) Finset.univ x
  obtain ⟨b,eb,hb'⟩ := reduce (f := model σ A F r a)
    (fun l z => by simpa using model_period σ ha hf r a z l 0 1) Finset.univ y
  have k {z : Space I} (h : ∀ i ∈ Finset.univ, z i ∈ Set.Icc 0 (2*π)) : z ∈ K :=
    ⟨fun i => (h i (Finset.mem_univ _)).1,fun i => (h i (Finset.mem_univ _)).2⟩
  change (model σ A F r x y).det ≠ 0
  rw [ea,eb]
  exact hn (t,⟨a,k ha'⟩,⟨b,k hb'⟩)
end Wave3.Classes
