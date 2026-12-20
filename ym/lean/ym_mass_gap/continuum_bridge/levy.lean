module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A continuous pointwise limit of characteristic functions is itself
a characteristic function. Compactness supplies the missing measure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace YMMassGap.ContinuumBridge

theorem limit_law {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) {f : E → ℂ} (hc : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure E) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure E, ∀ t, charFun (ν : Measure E) t = f t := by
  have tight := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (μ n : Measure E)) hc h
  have hK : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [range] using tight)
  obtain ⟨ν, _, φ, hs, hv⟩ := hK.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, fun t => tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hv t) ((h t).comp hs.tendsto_atTop)⟩

end YMMassGap.ContinuumBridge
