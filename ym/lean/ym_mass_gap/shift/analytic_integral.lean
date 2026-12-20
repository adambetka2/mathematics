module

public import ym_mass_gap.shift.jet
public import ym_mass_gap.shift.phases
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smearing a bounded holomorphic wave and reading a spectral measure
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Set Filter MeasureTheory Metric
open scoped Topology

namespace YMMassGap.Shift.Wave

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {B : X → ℝ} {a : ℂ} {r : ℝ}

theorem differentiable_integral (hr : 0 < r)
    (d : ∀ x, DifferentiableOn ℂ (fun z => F z x) (ball a (2*r)))
    (meas : ∀ z ∈ ball a (2*r), AEStronglyMeasurable (F z) μ)
    (bound : ∀ x, ∀ z ∈ ball a (2*r), ‖F z x‖ ≤ B x)
    (int : Integrable B μ) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) a := by
  let W := ball a (2*r)
  let D := fun z x => deriv (fun w => F w x) z
  have ha : a ∈ W := mem_ball_self (by positivity)
  have sub : ball a r ⊆ W := ball_subset_ball (by linarith : r ≤ 2*r)
  have hd (x) (z) (hz : z ∈ W) :
      HasDerivAt (fun w => F w x) (D z x) z :=
    ((d x).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have dm : AEStronglyMeasurable (D a) μ := by
    classical
    let J := fun t : ℂ => if a+t ∈ W then t⁻¹ • (F (a+t) - F a) else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f:=J)
    · intro t
      unfold J
      split
      · exact ((meas _ (by assumption)).sub (meas _ ha)).const_smul _
      · exact aestronglyMeasurable_zero
    filter_upwards with x
    apply (hd x a ha).tendsto_slope_zero.congr'
    have h : Tendsto (fun t => a+t) (𝓝[≠] 0) (𝓝 a) := by
      simpa using! (continuous_const.add continuous_id' :
        Continuous (fun t : ℂ => a+t)).continuousWithinAt (x:=0) (s:={0}ᶜ) |>.tendsto
    filter_upwards [h.eventually (isOpen_ball.mem_nhds ha)] with t ht
    simp [J,show a+t ∈ W from ht]
  have db (x) (z) (hz : z ∈ ball a r) : ‖D z x‖ ≤ 2 * B x / r := by
    have inb : ball z r ⊆ W :=
      ball_subset_ball' (by linarith only [mem_ball.mp hz] : r + dist z a ≤ 2*r)
    apply Complex.norm_deriv_le_div_of_mapsTo_ball ((d x).mono inb) _ hr
    intro w hw
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound x w (inb hw)) (bound x z (sub hz)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (ball_mem_nhds a hr) ((isOpen_ball.eventually_mem ha).mono meas)
    (int.mono' (meas a ha) (Eventually.of_forall fun x => bound x a ha)) dm
    (Eventually.of_forall db) ((int.const_mul 2).div_const r)
    (Eventually.of_forall fun x z hz => hd x z (sub hz))).2.differentiableAt

theorem half_open : IsOpen half := isOpen_lt continuous_const continuous_re

theorem sub_closed : half ⊆ closed := fun z h => (show 0 < z.re from h).le

theorem fast_integral {γ : ℝ} (hγ : 0 ≤ γ)
    (d : ∀ x, Fast γ (fun z => F z x))
    (meas : ∀ z ∈ closed, AEStronglyMeasurable (F z) μ)
    (bound : ∀ x, ∀ z ∈ closed, ‖F z x‖ ≤ B x)
    (int : Integrable B μ) :
    Fast γ (fun z => ∫ x, F z x ∂μ) := by
  have c : ContinuousOn (fun z => ∫ x, F z x ∂μ) closed :=
    continuousOn_of_dominated meas (fun z hz => Eventually.of_forall fun x => bound x z hz)
      int (Eventually.of_forall fun x => by rw [← close_half]; exact (d x).1.continuousOn)
  refine ⟨⟨fun z hz => ?_,by rw [close_half]; exact c⟩, ∫ x, B x ∂μ,fun z hz => ?_⟩
  · obtain ⟨r,hr,inb⟩ := Metric.mem_nhds_iff.mp (half_open.mem_nhds hz)
    have sub : ball z (2*(r/2)) ⊆ half := by rwa [show 2*(r/2) = r by ring]
    have s := sub.trans sub_closed
    exact (differentiable_integral (by positivity : 0 < r/2)
      (fun x => (d x).1.differentiableOn.mono sub)
      (fun w hw => meas _ (s hw)) (fun x w hw => bound _ _ (s hw)) int).differentiableWithinAt
  · dsimp only
    rw [← Real.norm_of_nonneg (Real.exp_pos (γ*z.re)).le,← Complex.norm_real,← norm_mul,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le int (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, Real.abs_exp]
    exact (d x).strong hγ (fun y => bound x (y*I) (by simp [closed])) z hz

end Integral


section Spectrum

/-- On the right half-plane, the nonnegative energy extension of
a real-time characteristic function. Clipping is null on the law. -/
def transform (ρ : Measure ℝ) (z : ℂ) :=
  ∫ u, Complex.exp (-(z * ↑(max u 0))) ∂ρ

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

theorem transform_bounded (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Fast 0 (transform ρ) := by
  let F := fun (z : ℂ) (u : ℝ) => Complex.exp (-(z * ↑(max u 0)))
  have b (x) (z) (hz : z ∈ closed) : ‖F z x‖ ≤ 1 := by
    rw [show F z x = Complex.exp (-(z * ↑(max x 0))) from rfl,Complex.norm_exp,
      Real.exp_le_one_iff,Complex.neg_re,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,
      sub_zero,neg_nonpos]
    exact mul_nonneg hz (le_max_right _ _)
  have f (x) : Fast 0 (fun z => F z x) := by
    refine ⟨(show Differentiable ℂ (fun z => F z x) by unfold F; fun_prop).diffContOnCl,1,?_⟩
    simpa using b x
  exact fast_integral (μ:=ρ) (F:=F) le_rfl f (fun _ _ => by unfold F; fun_prop)
    b (integrable_const _)

omit [IsFiniteMeasure ρ] in
theorem transform_eq (h : ∀ᵐ u ∂ρ, 0 ≤ u) (z : ℂ) :
    transform ρ z = ∫ u, Complex.exp (-(z * ↑u)) ∂ρ := by
  refine integral_congr_ae (h.mono fun u hu => ?_)
  simp [max_eq_left hu]

theorem transform_excludes (h : ∀ᵐ u ∂ρ, 0 ≤ u) {γ : ℝ} (f : Fast γ (transform ρ)) :
    ρ (Iio γ) = 0 := by
  obtain ⟨K,hK⟩ := f.2
  apply no_low h (M:=K)
  intro n
  have hr : ((n:ℝ):ℂ) ∈ closed := by simp [closed]
  have eq : transform ρ ((n:ℝ):ℂ) = ↑(laplace ρ n) := by
    rw [transform_eq h,laplace,← integral_complex_ofReal]
    congr 1
    ext x
    simp [Complex.ofReal_exp,neg_mul]
  have hh := hK _ hr
  rw [eq, Complex.norm_real,Real.norm_eq_abs,ofReal_re] at hh
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans hh

end Spectrum

end YMMassGap.Shift.Wave
