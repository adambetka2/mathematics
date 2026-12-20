import wave3.free_tori.proof
import wave3.free_tori.classification
open Wave3.FreeTori
open scoped ContDiff

example (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Fin (n*(n+3)/2) → (Fin n → ℝ) → ℝ,
      (∀ a, ContDiff ℝ ∞ (F a)) ∧
      (∀ a i x, F a (x + (2*Real.pi) • Pi.single i (1:ℝ)) = F a x) ∧
      ∀ x : Fin n → ℝ, ∀ g : Fin n → ℝ, ∀ h : Fin n → Fin n → ℝ,
        (∀ i j, h i j = h j i) →
        ∃ c : Fin (n*(n+3)/2) → ℝ,
        (∀ i, ∑ a, c a * fderiv ℝ (F a) x (Pi.single i 1) = g i) ∧
        ∀ i j, ∑ a, c a * fderiv ℝ (fun y => fderiv ℝ (F a) y (Pi.single j 1)) x
          (Pi.single i 1) = h i j := by
  obtain ⟨F,hF⟩ := standard_torus n hn
  exact ⟨F,fun a => (hF.regular a).smooth,fun a => (hF.regular a).period,hF.onto⟩

#print axioms Wave3.FreeTori.gromov22
#print axioms Wave3.FreeTori.standard_torus
#print axioms Wave3.FreeTori.cross23
#print axioms Wave3.FreeTori.cross_iff
