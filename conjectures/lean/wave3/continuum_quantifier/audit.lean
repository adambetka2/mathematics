import wave3.continuum_quantifier.proof
open Wave3.Wilson YMMassGap MeasureTheory Filter Topology
example (μ : ℕ → ProbabilityMeasure ConfigZ4) (side : ℕ → ℕ)
    (c : ℕ → ℝ) (hc : Tendsto c atTop atTop) (d : ℝ) :
    Tendsto (fun i => Real.log (loop (μ i) (side i) (side i)) +
      c i * (1+1) + d*1*1) atTop atTop :=
  residual_diverges μ side side hc d zero_lt_one zero_lt_one
#print axioms Wave3.Wilson.log_bounds
#print axioms Wave3.Wilson.residual_diverges
#print axioms Wave3.Wilson.chatterjee52_false
