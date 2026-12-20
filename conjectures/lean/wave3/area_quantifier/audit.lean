import wave3.area_quantifier.proof
open Wave3.Wilson YMMassGap.PlaquetteDecay MeasureTheory YMMassGap
example (β : ℝ) : ∃ μ : ProbabilityMeasure ConfigZ4,
    IsWilson4DPeriodicLimit (2*β) μ ∧ ∀ c C : ℝ, 0 < c → 0 < C →
      ∃ R T : ℕ, 1 ≤ R ∧ 1 ≤ T ∧ C * Real.exp (-c * (R:ℝ) * (T:ℝ)) < |loop μ R T| := by
  obtain ⟨μ,h⟩ := exists_wilson4D_periodic_subseq_limit (2*β)
  exact ⟨μ,h,fun c C hc _ => no_area μ c C hc⟩
#print axioms Wave3.Wilson.faithful
#print axioms Wave3.Wilson.unitary
#print axioms Wave3.Wilson.multiply
#print axioms Wave3.Wilson.noncommuting
#print axioms Wave3.Wilson.compact_image
#print axioms Wave3.Wilson.full_trace
#print axioms Wave3.Wilson.same_law
#print axioms Wave3.Wilson.chatterjee41_false
