import wave3.analyticity.proof
open Wave3.Analyticity Filter Topology
open scoped ContDiff

example (m k : ℕ) (_hm : 1 ≤ m) :
    ∃ (F : Source m → Target m k) (c : ℝ → Source m),
      ContDiff ℝ ∞ F ∧ (∀ x v, sqOut (fderiv ℝ F x v) = Wave3.Analyticity.sq v) ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧ AnalyticAt ℝ c 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Wave3.Analyticity.sq (c t) = 1) ∧ ¬ AnalyticAt ℝ (F ∘ c) 0 := by
  by_contra h
  apply counterexample m k
  intro F hs his hi c hc hu
  by_contra hn
  exact h ⟨F,c,hs,his,hi,hc,hu,hn⟩

#print axioms Wave3.Analyticity.counterexample
