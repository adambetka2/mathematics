import PhysicalDecay
import ShiftRealizes

/-! Statement audit only. Compare the rate on the very same refinement in
both directions, including possible spectral weight exactly at the rate. -/

set_option autoImplicit false
open YangMills YangMills.Wilson MeasureTheory Set
open YMMassGap.OpenAIContinuumAdapter YMMassGap.Shift.OpenAI

namespace YMMassGap

private theorem laplace_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {m t : ℝ}
    (hμ : μ (Ioo 0 m) = 0) (ht : 0 < t) :
    (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂μ) ≤ μ.real (Ioi 0) * Real.exp (-m * t) := by
  have outside : ∀ᵐ E ∂μ, E ∉ Ioo 0 m := ae_iff.mpr (by simp only [not_not]; exact hμ)
  have bound : ∀ᵐ E ∂μ.restrict (Ioi 0), Real.exp (-E * t) ≤ Real.exp (-m * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae outside] with E hE he
    have le : m ≤ E := le_of_not_gt fun lt => he ⟨hE, lt⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) ht.le)
  have hi : IntegrableOn (fun E : ℝ => Real.exp (-E * t)) (Ioi 0) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (-m * t)))
      (show Continuous (fun E : ℝ => Real.exp (-E * t)) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [bound] with E he
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ ∫ _ in Ioi (0 : ℝ), Real.exp (-m * t) ∂μ :=
      integral_mono_ae hi (integrable_const _) bound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- In the selected theory the exponent equals a valid lower bound, even if
the sharp threshold is continuous. The trace test supplies nontriviality. -/
theorem physicalDecayAt_iff_edge {g : GaugeGroup} {B : Maxwell.Reference g}
    {run : Construction g} (r : run.Realizes B) (p : ℕ → ℕ) (h : StrictMono p)
    {m : ℝ} (hm : 0 < m) :
    let T := (run.refine p h).hierarchy
    PhysicalDecayAt T m ↔ Edge T m := by
  obtain ⟨_, _, _, _, limits⟩ := r
  have lim := limits p h
  have recn := lim.reconstruction
  intro T
  let S := openai_wightman_to_stripped_spectral_core T.theory recn.axioms.w0 recn.axioms.w1
  constructor
  · intro decay
    have gap : S.proj (Ioo 0 m) = 0 := by
      apply QuantumRigidity.ContinuumSpectrumBridge.spectral_proj_zero_of_cyclic_null S
        measurableSet_Ioo
      rintro _ ⟨w, rfl⟩
      obtain ⟨A, _, bound⟩ := decay w
      have := S.diag_finite (T.theory.fields.vector w).1
      exact QuantumRigidity.ContinuumSpectrumBridge.laplace_tail_kills_strip bound
    exact ⟨gap, sharp T.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
      (trace_label recn lim.trace) lim.trace.centered hm gap⟩
  · intro edge w μ
    let v : S.H := (T.theory.fields.vector w).1
    have := S.diag_finite v
    have hz := S.diag_identity (measurableSet_Ioo (a := 0) (b := m)) v
    have gap : S.proj (Ioo 0 m) = 0 := edge.1
    rw [gap] at hz
    have hμ : S.diagMeasure v (Ioo 0 m) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      simpa using hz
    exact ⟨μ.real (Ioi 0), measureReal_nonneg, fun _ ht => laplace_bound hμ ht⟩

/-- Audit the order of the group, realization, refinement and rate quantifiers. -/
theorem positivePhysicalDecay_check :
    PositivePhysicalDecay ↔
      ∀ g : GaugeGroup, g.IsSimple →
        ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
          ∃ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ),
            0 < m ∧ Edge (run.refine p h).hierarchy m := by
  constructor
  · intro d g hg
    obtain ⟨B, run, r, p, h, m, hm, hd⟩ := d g hg
    exact ⟨B, run, r, p, h, m, hm, (physicalDecayAt_iff_edge r p h hm).mp hd⟩
  · intro e g hg
    obtain ⟨B, run, r, p, h, m, hm, he⟩ := e g hg
    exact ⟨B, run, r, p, h, m, hm, (physicalDecayAt_iff_edge r p h hm).mpr he⟩

end YMMassGap

#print axioms YMMassGap.physicalDecayAt_iff_edge
#print axioms YMMassGap.positivePhysicalDecay_check
