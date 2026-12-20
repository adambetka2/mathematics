import ShiftRealizes
import WordDrops

/-! Apply the three-time test to the run's own continuum limit.
The trace test supplies nontriviality on that same refinement. -/
set_option autoImplicit false
open YangMills YangMills.Wilson Real
open YMMassGap.OpenAIContinuumAdapter YMMassGap.Opposite.Moments

namespace YMMassGap.Shift.OpenAI

theorem edge_iff_word_halving {g : GaugeGroup} {B : Maxwell.Reference g}
    {run : Construction g} (r : run.Realizes B) (p : ℕ → ℕ) (h : StrictMono p)
    {a : ℝ} (ha : 0 < a) :
    let T := (run.refine p h).hierarchy
    Edge T (log 2 / a) ↔
      ∀ w : List (T.labels.carrier × TestFunction),
        let μ := (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1).map time
        ∀ N : ℕ, ∃ n ≥ N, drop μ a (n+2) ≤ (1/2 : ℝ) * drop μ a (n+1) := by
  obtain ⟨_, _, _, _, limit⟩ := r
  have l := limit p h
  have recn := l.reconstruction
  intro T
  rw [← projection_zero_iff_word_halving T.theory recn.axioms.w0 recn.axioms.w1 ha]
  exact ⟨And.left, fun gap => ⟨gap, sharp T.theory recn.axioms.w0 recn.axioms.w1
    recn.faithful _ (trace_label recn l.trace) l.trace.centered
    (div_pos (log_pos (by norm_num)) ha) gap⟩⟩

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.edge_iff_word_halving
