module
public import wave3.free_tori.statement
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open scoped ContDiff
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {f : Space I → ℝ}

theorem smoothD (hf : ContDiff ℝ ∞ f) (i : I) : ContDiff ℝ ∞ (D f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem H_sym (hf : ContDiff ℝ ∞ f) (i j : I) (x : Space I) :
    H f i j x = H f j i x := by
  have hh (a b : I) : H f a b x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    have hg := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hd := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (e b) x)
    unfold H D
    rw [hd.fderiv]
    simp
  rw [hh,hh]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

def proj (ρ : I → J) : Space J →L[ℝ] Space I :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ρ i)

omit [Fintype I] [Fintype J] in
theorem proj_e (ρ : I → J) (hρ : Function.Injective ρ) (i : I) :
    proj ρ (e (ρ i)) = e i := by
  funext j
  change e (ρ i) (ρ j) = e i j
  simp [e,Pi.single_apply,hρ.eq_iff]

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem proj_off (ρ : I → J) (j : J) (h : ∀ i, ρ i ≠ j) : proj ρ (e j) = 0 := by
  funext i
  change e j (ρ i) = 0
  simp [e,h]

theorem Periodic.pull (hf : Periodic f) (ρ : I → J) (hρ : Function.Injective ρ) :
    Periodic (f ∘ proj ρ) := by
  refine ⟨hf.smooth.comp (proj ρ).contDiff,fun j x => ?_⟩
  simp only [Function.comp_apply,map_add,map_smul]
  by_cases hj : ∃ i, ρ i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [proj_e ρ hρ,hf.period]
  · rw [proj_off ρ j (not_exists.mp hj),smul_zero,add_zero]

omit [Fintype J] in
theorem D_pull (hf : ContDiff ℝ ∞ f) (ρ : I → J) (hρ : Function.Injective ρ) (i : I) :
    D (f ∘ proj ρ) (ρ i) = D f i ∘ proj ρ := by
  funext x
  simp only [D,Function.comp_apply,fderiv_comp _ (hf.differentiable (by simp) _)
    ((proj ρ).differentiable x),ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,proj_e ρ hρ]

omit [Fintype J] [DecidableEq I] in
theorem D_off (hf : ContDiff ℝ ∞ f) (ρ : I → J) (j : J) (h : ∀ i, ρ i ≠ j) :
    D (f ∘ proj ρ) j = 0 := by
  funext x
  simp only [D,fderiv_comp _ (hf.differentiable (by simp) _) ((proj ρ).differentiable x),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,proj_off ρ j h,map_zero,Pi.zero_apply]

omit [Fintype J] in
theorem H_pull (hf : ContDiff ℝ ∞ f) (ρ : I → J) (hρ : Function.Injective ρ) (i j : I) :
    H (f ∘ proj ρ) (ρ i) (ρ j) = H f i j ∘ proj ρ := by
  unfold H
  rw [D_pull hf ρ hρ,D_pull (smoothD hf j) ρ hρ]

omit [Fintype J] [DecidableEq I] in
theorem H_off (hf : ContDiff ℝ ∞ f) (ρ : I → J) (a b : J) (h : ∀ i, ρ i ≠ b) :
    H (f ∘ proj ρ) a b = 0 := by
  unfold H
  rw [D_off hf ρ b h]
  funext x
  simp [D]

omit [DecidableEq I] in
theorem H_off_left (hf : ContDiff ℝ ∞ f) (ρ : I → J) (a b : J) (h : ∀ i, ρ i ≠ a) :
    H (f ∘ proj ρ) a b = 0 := by
  funext x
  rw [H_sym (hf.comp (proj ρ).contDiff),H_off hf ρ b a h]
end Wave3.FreeTori
