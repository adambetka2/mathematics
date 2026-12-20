import wave3.reverse_burnett.interactions
open Wave3.Burnett

example {I J E : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [AddCommGroup E] [Module ℝ E] {δ d : ℝ} (p : 0 < δ) (m : 1 ≤ d) (h : 4 < d * δ)
    (F : J → (I → ℝ) → ℝ) (hf : ∀ j, Interaction (E := E) δ (F j)) :
    ∃ x : I → ℝ, (∀ i, d ≤ x i ∧ x i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ j, 1 < |F j x| := finite_interactions p m h F hf

#print axioms Wave3.Burnett.selection
#print axioms Wave3.Burnett.finite_interactions
