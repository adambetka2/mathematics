import analyticity.proof
import analyticity.rigidity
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

#check @euclidean_isometry_is_affine
#check @automatic_codim_zero
#check @sphere_codim1_rigidity_and_analyticity
#check @curve_analytic_of_analytic_curvature

#print axioms Wave3.Analyticity.counterexample
#print axioms Wave3.Analyticity.euclidean_isometry_is_affine
#print axioms Wave3.Analyticity.automatic_codim_zero
#print axioms Wave3.Analyticity.sphere_codim1_rigidity_and_analyticity
#print axioms Wave3.Analyticity.curve_analytic_of_analytic_curvature
