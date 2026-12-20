module

public import ym_mass_gap.continuum_bridge.time_filter
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Support

/-! Infinitesimal lower bounds force support on a half-line. Only compact
spectral windows are differentiated, so no moment condition is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : ℝ → H ≃ₗᵢ[ℂ] H) (m : ℝ)

/-- Test the infinitesimal energy only where the scalar derivative exists. -/
def Semibounded : Prop :=
  ∀ (x : H) (v : ℂ), HasDerivAt (fun t => inner ℂ x (U t x)) v 0 → m * ‖x‖^2 ≤ v.im

private theorem window_derivative (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hw : Integrable w μ) (hi : Integrable (fun E => E * w E) μ) :
    HasDerivAt (fun t : ℝ => ∫ E, Complex.exp (↑(t * E) * Complex.I) * (w E : ℂ) ∂μ)
      (↑(∫ E, E * w E ∂μ) * Complex.I) 0 := by
  let F (t E : ℝ) := Complex.exp (↑(t * E) * Complex.I) * (w E : ℂ)
  let d (t E : ℝ) := Complex.exp (↑(t * E) * Complex.I) * (↑(E * w E) * Complex.I)
  have diff (E t : ℝ) : HasDerivAt (fun s => F s E) (d t E) t := by
    have h := ((((hasDerivAt_id' t).mul_const E).ofReal_comp.mul_const Complex.I).cexp).mul_const
      (w E : ℂ)
    unfold F d
    convert h using 1
    push_cast
    ring
  have int : Integrable (d 0) μ := by simpa [d] using hi.ofReal.mul_const Complex.I
  have val : (∫ E, d 0 E ∂μ) = ↑(∫ E, E * w E ∂μ) * Complex.I := by
    simp only [d, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [integral_mul_const, integral_complex_ofReal]
  rw [← val]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := d)
    (s := univ) univ_mem ?_ ?_ int.aestronglyMeasurable ?_ hi.norm
    (Eventually.of_forall fun E t _ => diff E t)).2
  · exact Eventually.of_forall fun t =>
      (show Continuous (fun E : ℝ => Complex.exp (↑(t * E) * Complex.I)) by
        fun_prop).aestronglyMeasurable.mul hw.ofReal.aestronglyMeasurable
  · simpa [F] using! hw.ofReal
  · exact Eventually.of_forall fun E t _ => by
      simp only [d, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one,
        one_mul, Complex.norm_real, le_refl]

variable [CompleteSpace H]

/-- A point of support below the bound would give a filtered vector whose
entire energy window violates the derivative inequality. -/
theorem energy_lower (add : ∀ a b x, U (a+b) x = U a (U b x)) (h : Semibounded U m)
    (x : H) (hc : Continuous (fun t => U t x)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : ∀ a, inner ℂ x (U a x) = charFun μ a) : ∀ᵐ E ∂μ, m ≤ E := by
  filter_upwards [Measure.support_mem_ae] with e he
  by_contra! hlt
  let b : ContDiffBump e := ⟨(m-e)/2, m-e, by linarith, by linarith⟩
  let g : SchwartzMap ℝ ℂ := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let w (E : ℝ) := ‖g E‖ ^ 2
  have hw (E : ℝ) : w E = b E ^ 2 := by
    change ‖(b E : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : HasCompactSupport w := by
    rw [show w = (fun r : ℝ => r ^ 2) ∘ b from funext hw]
    exact b.hasCompactSupport.comp_left (by simp)
  have cw : Continuous w := g.continuous.norm.pow 2
  have iw := cw.integrable_of_hasCompactSupport (μ := μ) hs
  have ie : Integrable (fun E => E * w E) μ :=
    (continuous_id.mul cw).integrable_of_hasCompactSupport hs.mul_left
  obtain ⟨y,hy⟩ := filter_law U add x hc μ hf g
  have zero : U 0 y = y := (U 0).injective (by rw [← add, zero_add])
  have mass : ‖y‖^2 = ∫ E, w E ∂μ := by
    have eq := hy 0
    rw [zero, inner_self_eq_norm_sq_to_K] at eq
    simpa [w, ← Complex.ofReal_pow, integral_complex_ofReal] using eq
  have hd := window_derivative μ w iw ie
  rw [← show (fun t => inner ℂ y (U t y)) = _ from funext hy] at hd
  have low := h y _ hd
  rw [mass, Complex.mul_I_im, Complex.ofReal_re, ← integral_const_mul] at low
  have hpos : 0 < ∫ E, m * w E - E * w E ∂μ := by
    refine (integral_pos_iff_support_of_nonneg ?_ ((iw.const_mul m).sub ie)).mpr ?_
    · intro E
      simp only [Pi.zero_apply, hw]
      by_cases hz : b E = 0
      · simp [hz]
      have hball : E ∈ Function.support b := hz
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hball
      have hEm : E < m := by
        change |E - e| < m-e at hball
        linarith [(abs_lt.mp hball).2]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hEm.le (sq_nonneg _))
    · apply (Measure.mem_support_iff_forall e).mp he
      apply (isOpen_ne_fun ((continuous_const.mul cw).sub (continuous_id.mul cw)) continuous_const).mem_nhds
      have be := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      simpa [hw, be] using sub_ne_zero.mpr hlt.ne'
  rw [integral_sub (iw.const_mul m) ie] at hpos
  exact (sub_nonpos.mpr low).not_gt hpos

end YMMassGap.ContinuumBridge
