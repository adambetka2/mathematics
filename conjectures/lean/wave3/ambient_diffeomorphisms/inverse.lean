module
public import wave3.ambient_diffeomorphisms.statement
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

lemma iso {g : R q → R q} {x : R q} (hg : DifferentiableAt ℝ g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ e : R q ≃L[ℝ] R q, HasFDerivAt g (e : R q →L[ℝ] R q) x := by
  let L := (fderiv ℝ g x).toLinearMap
  have hb : Function.Bijective L := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective L hb).toContinuousLinearEquiv,hg.hasFDerivAt⟩

lemma shift {u : R q → R q} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2) :
    ∃ F : R q ≃ₜ R q, (∀ x, F x = x + u x) ∧ ContDiff ℝ ∞ (F : R q → R q) ∧
      ContDiff ℝ ∞ (F.symm : R q → R q) := by
  let f := fun x => x + u x
  let e := ContinuousLinearEquiv.refl ℝ (R q)
  have hl : LipschitzWith (1/2 : ℝ≥0) u :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp))
      (fun x => by exact_mod_cast hb x)
  have ha : ApproximatesLinearOn f (e : R q →L[ℝ] R q) univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    have he : f - ⇑(e : R q →L[ℝ] R q) = u := by funext x; simp [f,e]
    rw [he]; exact hl.lipschitzOnWith
  have hc : Subsingleton (R q) ∨ (1/2 : ℝ≥0) < ‖(e.symm : R q →L[ℝ] R q)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (R q) with
    | inl h => exact Or.inl h
    | inr h =>
      right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (R q)‖₊⁻¹
      rw [ContinuousLinearMap.nnNorm_id]; norm_num
  let F := ha.toHomeomorph f hc
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hu
  have hi (x) : Function.Injective (fderiv ℝ f x) := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have H := (hasFDerivAt_id (𝕜 := ℝ) x).add ((hu.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (id + u) x v = 0 at hv
    rw [H.fderiv] at hv
    change v + fderiv ℝ u x v = 0 at hv
    have he := eq_neg_of_add_eq_zero_left hv
    have hn : ‖v‖ = ‖fderiv ℝ u x v‖ := (congrArg norm he).trans (norm_neg _)
    apply norm_eq_zero.mp
    linarith [(fderiv ℝ u x).le_of_opNorm_le (hb x) v,norm_nonneg v]
  choose D hD using fun x => iso (hf.differentiable (by simp) x) (hi x)
  exact ⟨F,fun _ => rfl,hf,F.contDiff_symm (f₀' := D) hD hf⟩
end Wave3.Ambient
