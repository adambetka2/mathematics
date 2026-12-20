module

public import gromov.curved.background.functions

@[expose] public section

/-! Adjoining the inverse metric preserves finite generation and closure under differentiation in arbitrary signature. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open scoped ContDiff Manifold
open Gromov.Jets Ambient Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {q : ℕ} {m : R q → Mat q} {A : Subalgebra ℝ (R q → ℝ)}

lemma inverse_rule (hm : Metric m) (i a b : Fin q) :
    partialF i (inverseEntry m (a,b)) =
      ∑ j, (-(∑ k, partialF i (entry m j k) * inverseEntry m (k,b))) * inverseEntry m (a,j) := by
  funext y
  let v : R q := fun c => partialF i (inverseEntry m (c,b)) y
  have he (j : Fin q) : lower (m y) v j =
      -(∑ k, partialF i (entry m j k) y * inverseEntry m (k,b) y) := by
    have hh := derived_dual hm i j b y
    rw [Finset.sum_add_distrib,add_comm] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hv := expand_sharp m y (lower (m y) v) a
  rw [sharp_left hm] at hv
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.neg_apply]
  simp_rw [he] at hv
  exact hv

lemma inverse_mem (hm : Metric m) (ha : Closed A) (he : ∀ a b, entry m a b ∈ A)
    (i : Fin q) (j : Fin q × Fin q) : partialF i (inverseEntry m j) ∈ enlargement m A := by
  obtain ⟨a,b⟩ := j
  rw [inverse_rule hm]
  exact (enlargement m A).sum_mem fun j _ => mul_mem
    (neg_mem ((enlargement m A).sum_mem fun k _ =>
      mul_mem (larger m (ha.rate i _ (he j k))) (has_inverse _ _))) (has_inverse _ _)

theorem closed_larger (hm : Metric m) (ha : Closed A) (he : ∀ a b, entry m a b ∈ A) :
    Closed (enlargement m A) := by
  have h : Algebra.adjoin ℝ ((A : Set _) ∪ Set.range (inverseEntry m)) = enlargement m A :=
    by rw [Algebra.adjoin_union,Algebra.adjoin_eq]; rfl
  rw [← h]
  apply closed_adjoin
  · rintro f (hf|⟨j,rfl⟩)
    · exact ha.smooth f hf
    exact inverse_smooth hm _
  intro i f hf
  rw [h]
  rcases hf with hf|⟨j,rfl⟩
  · exact larger m (ha.rate _ _ hf)
  exact inverse_mem hm ha he _ _

end Gromov.Curved.Conormal.Background
end
