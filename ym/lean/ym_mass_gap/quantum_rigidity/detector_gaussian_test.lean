module

public import ym_mass_gap.quantum_rigidity.detector_noise
public import ym_mass_gap.quantum_rigidity.detector_gaussian
public import ym_mass_gap.quantum_rigidity.detector_cubic
public import Mathlib.Analysis.PSeries

/-!
# The Gaussian control in detector-coupling.md, Retests

Independent standard Gaussians X,Y give predictions X and r X + σ Y.
We integrate the fraction of detector energy on the contraction event
directly in the two coordinates. For every fixed threshold in (0,1)
the fraction is asymptotic to a positive constant times n⁻³, and the
sum is finite. Thus this control cannot supply divergent signal mass.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
open scoped Topology
namespace YMMassGap.DetectorGaussianTest
open DetectorTail DetectorCubic

def fraction (q r σ : ℝ) :=
  (∫⁻ x : ℝ, ∫⁻ y : ℝ, {z : ℝ | |r*x + σ*z| ≤ q*|x|}.indicator
    (fun _ => ENNReal.ofReal (x^2 * (exp (-(x^2)/2) * exp (-(y^2)/2) / (2*π)))) y).toReal

theorem reduction {q σ : ℝ} (hq : 0 ≤ q) (hs : 0 < σ) (r : ℝ) :
    fraction q r σ = mass q r σ := by
  let S := {z : ℝ | |r+σ*z| ≤ q}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  rw [← density_mass hq hs,show (∫⁻ z in S, ENNReal.ofReal (density z)) = _ from
    (DetectorGaussian.ratio_law S hm).symm]
  unfold fraction
  congr 1
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  by_cases hx : x = 0
  · simp [hx]
  have e : y/x ∈ S ↔ |r*x+σ*y| ≤ q*|x| := by
    change |r+σ*(y/x)| ≤ q ↔ _
    rw [show r+σ*(y/x) = (r*x+σ*y)/x by field_simp,abs_div,div_le_iff₀ (abs_pos.mpr hx)]
  by_cases h : |r*x+σ*y| ≤ q*|x|
  · rw [indicator_of_mem (show y ∈ {z : ℝ | |r*x+σ*z| ≤ q*|x|} from h),
      indicator_of_mem (e.mpr h)]
  · rw [indicator_of_notMem (show y ∉ {z : ℝ | |r*x+σ*z| ≤ q*|x|} from h),
      indicator_of_notMem (mt e.mp h)]

def successful (ε q : ℝ) (n : ℕ) := fraction q (ratio ε n) (noise ε n)

theorem asymptotic {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) (hl : q < 1) :
    0 < coefficient q ∧
    Tendsto (fun n : ℕ => (n:ℝ)^3 * successful ε q n) atTop (𝓝 (coefficient q)) := by
  refine ⟨coefficient_pos hq hl, (cubic hq hl (ratio_limit he) (noise_limit he)).congr' ?_⟩
  filter_upwards [(noise_limit he).eventually_const_lt zero_lt_one] with n hn
  rw [successful,reduction hq.le (pos_of_mul_pos_right hn (Nat.cast_nonneg n))]

theorem summable {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) (hl : q < 1) :
    Summable (successful ε q) := by
  have t := (asymptotic he hq hl).2
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3:ℕ))).mul_left
    (coefficient q + 1)
  apply Summable.of_norm_bounded_eventually_nat s
  filter_upwards [eventually_gt_atTop 0,t.eventually_lt_const
    (show coefficient q < coefficient q + 1 by linarith)] with n hn h
  have p : 0 ≤ successful ε q n := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs,abs_of_nonneg p,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans h.le

end YMMassGap.DetectorGaussianTest
