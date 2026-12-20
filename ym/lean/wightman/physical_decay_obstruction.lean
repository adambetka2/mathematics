import PhysicalDecayCheck

/-! Exact negation on realized refinements and a scalar spectral control.
The control is not asserted to arise from Wilson data. -/
set_option autoImplicit false
open YangMills YangMills.Wilson MeasureTheory Set
open YMMassGap.OpenAIContinuumAdapter YMMassGap.Shift.OpenAI

namespace YMMassGap

theorem failure_iff_occupied :
    ¬ PositivePhysicalDecay ↔
      ∃ g : GaugeGroup, g.IsSimple ∧
        ∀ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B →
          ∀ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ), 0 < m →
            (run.refine p h).hierarchy.theory.energyMomentum.projection
              (time ⁻¹' Ioo 0 m) ≠ 0 := by
  rw [positivePhysicalDecay_check]
  constructor
  · intro fail
    push Not at fail
    obtain ⟨g, hg, bad⟩ := fail
    refine ⟨g, hg, fun B run r p h m hm gap => bad B run r p h m hm ?_⟩
    obtain ⟨_, _, _, _, limits⟩ := r
    have lim := limits p h
    have recn := lim.reconstruction
    let T := (run.refine p h).hierarchy
    exact ⟨gap, sharp T.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
      (trace_label recn lim.trace) lim.trace.centered hm gap⟩
  · rintro ⟨g, hg, bad⟩ good
    obtain ⟨B, run, r, p, h, m, hm, edge⟩ := good g hg
    exact bad B run r p h m hm edge.1

/-- Adding Lebesgue mass of total size ε at the bottom destroys every
positive exponential bound, even for an originally gapped measure. -/
theorem soft_tail (μ : Measure ℝ) [IsFiniteMeasure μ] {ε m : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (A : ℝ) :
    let ν := μ + volume.restrict (Ioo 0 ε)
    ∃ t : ℝ, 0 < t ∧ A * Real.exp (-m * t) <
      ∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂ν := by
  intro ν
  by_contra! h
  have : IsFiniteMeasure (volume.restrict (Ioo 0 ε)) :=
    ⟨by simp [Measure.restrict_apply]⟩
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hz := QuantumRigidity.ContinuumSpectrumBridge.laplace_tail_kills_strip h
  unfold ν at hz
  rw [add_apply, Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo,
    max_self, Real.volume_Ioo, sub_zero] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (lt_min hm hε))) (add_eq_zero.mp hz).2

end YMMassGap

#print axioms YMMassGap.failure_iff_occupied
#print axioms YMMassGap.soft_tail
