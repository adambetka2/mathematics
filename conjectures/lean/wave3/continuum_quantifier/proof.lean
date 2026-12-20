module
public import wave3.continuum_quantifier.statement

@[expose] public section
noncomputable section
namespace Wave3.Wilson
open YMMassGap YMMassGap.PlaquetteDecay MeasureTheory Filter Topology

theorem log_bounds (μ : ProbabilityMeasure ConfigZ4) (r t : ℕ) :
    0 ≤ Real.log (loop μ r t) ∧ Real.log (loop μ r t) ≤ Real.log 5 := by
  obtain ⟨hl,hu⟩ := bounds μ r t
  exact ⟨Real.log_nonneg hl,Real.log_le_log (lt_of_lt_of_le zero_lt_one hl) hu⟩

/-- Even allowing subsequences and arbitrary integer side lengths, the
renormalized residual tends to positive infinity at every fixed rectangle. -/
theorem residual_diverges {ι : Type} {l : Filter ι}
    (μ : ι → ProbabilityMeasure ConfigZ4) (r t : ι → ℕ)
    {c : ι → ℝ} (hc : Tendsto c l atTop) (d : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun i => Real.log (loop (μ i) (r i) (t i)) +
      c i * (R+T) + d*R*T) l atTop := by
  apply tendsto_atTop.2
  intro b
  have hp := add_pos hR hT
  filter_upwards [hc.eventually (eventually_ge_atTop ((b-d*R*T)/(R+T)))] with i hi
  have h : (b-d*R*T)/(R+T) ≤ c i := hi
  linarith [(div_le_iff₀ hp).mp h,(log_bounds (μ i) (r i) (t i)).1]

theorem chatterjee52_false : ¬ PaddedContinuum := by
  intro h
  choose μ hμ using fun β : ℝ => exists_wilson4D_periodic_subseq_limit (2*β)
  obtain ⟨ε,c,d,round,_,_,hc,_,he⟩ := h μ (fun β _ => hμ β)
  have hv := residual_diverges μ (fun β => round (1 / ε β)) (fun β => round (1 / ε β))
    hc d zero_lt_one zero_lt_one
  have hx := (hv.eventually (eventually_ge_atTop 1)).and
    ((he 1 1 zero_lt_one zero_lt_one).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨_,h₁,h₂⟩ := hx.exists
  exact (not_lt_of_ge h₁) h₂
end Wave3.Wilson
