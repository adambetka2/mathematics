import OpenAIContinuumAdapter
import ym_mass_gap.sparse_pressure

/-! A direct three-time test on the Wightman theory. Subtraction removes
all zero-energy weight. Only the time step must be common to all words. -/

open MeasureTheory Real Set
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge
open YMMassGap.Opposite.Moments

namespace YMMassGap.OpenAIContinuumAdapter

private theorem drop_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {a δ : ℝ}
    (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ha : 0 < a) (gap : μ (Ioo 0 δ) = 0) (n : ℕ) :
    drop μ a (n+1) ≤ exp (-a*δ) * drop μ a n := by
  rw [diff_eq hn ha, diff_eq hn ha, ← integral_const_mul]
  have hi := YMMassGap.Opposite.Moments.integrable hn ha
  apply integral_mono_ae ((hi _).sub (hi _)) (((hi _).sub (hi _)).const_mul _)
  have out : ∀ᵐ E ∂μ, E ∉ Ioo 0 δ := ae_iff.mpr (by simp only [not_not]; exact gap)
  filter_upwards [hn, out] with E hE he
  rcases hE.eq_or_lt with h|h
  · subst E
    simp
  have high : δ ≤ E := le_of_not_gt fun lt => he ⟨h,lt⟩
  have le : exp (-a*E) ≤ exp (-a*δ) := exp_le_exp.mpr (by nlinarith)
  have nn : 0 ≤ exp (-a*E)^n * (1-exp (-a*E)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
  simp only [Pi.sub_apply, pow_succ]
  linarith only [mul_le_mul_of_nonneg_right le nn]

/-- Successful times may depend on the word. Each test uses three successive
Laplace values. No matching between different continuum phases is required. -/
theorem projection_zero_iff_word_halving
    {H : YangMills.HilbertSpace} {L : YangMills.FieldLabels}
    (T : YangMills.WightmanTheory H L) (hW0 : T.W0) (hW1 : T.W1)
    {a : ℝ} (ha : 0 < a) :
    T.energyMomentum.projection (YangMills.time ⁻¹' Ioo 0 (log 2 / a)) = 0 ↔
      ∀ w : List (L.carrier × YangMills.TestFunction),
        let μ := (T.energyMomentum.diagonal (T.fields.vector w).1).map YangMills.time
        ∀ N : ℕ, ∃ n ≥ N, drop μ a (n+2) ≤ (1/2 : ℝ) * drop μ a (n+1) := by
  let S := openai_wightman_to_stripped_spectral_core T hW0 hW1
  have cut : exp (-a * (log 2 / a)) = 1/2 := by
    rw [neg_mul, mul_div_cancel₀ _ ha.ne', exp_neg, exp_log (by norm_num), one_div]
  constructor
  · intro gap w μ N
    let u : S.H := (T.fields.vector w).1
    let fin := S.diag_finite u
    change S.proj (Ioo 0 (log 2 / a)) = 0 at gap
    have hz := S.diag_identity (measurableSet_Ioo (a := 0) (b := log 2 / a)) u
    rw [gap] at hz
    have null : S.diagMeasure u (Ioo 0 (log 2 / a)) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      simpa using hz
    refine ⟨N, le_rfl, ?_⟩
    have hb := drop_bound (S.diag_nonneg u) ha null (N+1)
    rw [cut] at hb
    exact hb
  · intro test
    refine spectral_proj_zero_of_cyclic_null S measurableSet_Ioo ?_
    rintro u ⟨w,rfl⟩
    let v : S.H := (T.fields.vector w).1
    let fin := S.diag_finite v
    exact exclusion (S.diag_nonneg v) ha cut
      (sparse_bounds (S.diag_nonneg v) ha cut (fun N => by
        obtain ⟨n, hn, h⟩ := test w N
        exact ⟨n, hn, sub_nonpos.mpr h⟩))

end YMMassGap.OpenAIContinuumAdapter

#print axioms YMMassGap.OpenAIContinuumAdapter.projection_zero_iff_word_halving
