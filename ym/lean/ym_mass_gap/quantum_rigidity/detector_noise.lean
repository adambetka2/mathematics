module

public import ym_mass_gap.quantum_rigidity.detector_tail
public import Mathlib.Analysis.Real.Sqrt

/-!
# Noise in the Gaussian spectral retest of detector-coupling.md

The exponential correction to n Dₙ is negligible even after multiplication
by n². This precision survives differencing the consecutive ratios.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace YMMassGap.DetectorTail

def ratio (ε : ℝ) (n : ℕ) := signal ε (n+1) / signal ε n

def noise (ε : ℝ) (n : ℕ) := √(ratio ε n * (ratio ε (n+1) - ratio ε n))

theorem ratio_limit {ε : ℝ} (he : 0 < ε) : Tendsto (ratio ε) atTop (𝓝 1) := by
  have a := ((scaled ε).comp (tendsto_add_atTop_nat 1)).sub
    ((vanishes ε).comp (tendsto_add_atTop_nat 1))
  have b := a.div (scaled ε) he.ne'
  rw [sub_zero, div_self he.ne'] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, ratio, add_mul, one_mul,
    add_sub_cancel_right]
  exact mul_div_mul_left _ _ (by positivity)

theorem scaled_error (ε : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (n * signal ε n - ε)) atTop (𝓝 0) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp nat).sub
    (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp nat).const_mul ε)
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, formula ε hn]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem ratio_error {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (ratio ε n - n / ((n:ℝ)+1))) atTop (𝓝 0) := by
  have a := tendsto_natCast_div_add_atTop (1:ℝ)
  have b := ((a.pow 2).mul ((scaled_error ε).comp (tendsto_add_atTop_nat 1))).sub
    (scaled_error ε)
  have h := (a.mul b).div (scaled ε) he.ne'
  simp only [mul_zero, sub_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := positive he.le n
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_one, ratio]
  field_simp
  ring

theorem variance_limit {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (ratio ε n * (ratio ε (n+1) - ratio ε n)))
      atTop (𝓝 1) := by
  have a := tendsto_natCast_div_add_atTop (1:ℝ)
  have b := ((a.pow 2).mul ((ratio_error he).comp (tendsto_add_atTop_nat 1))).sub
    (ratio_error he)
  have h := (ratio_limit he).mul (b.add (a.mul (tendsto_natCast_div_add_atTop (2:ℝ))))
  simp only [mul_zero, sub_zero, zero_add, one_mul] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
    show (n:ℝ)+1+1 = n+2 by ring]
  field_simp
  ring

theorem noise_limit {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => (n:ℝ) * noise ε n) atTop (𝓝 1) := by
  have h := (variance_limit he).sqrt
  simpa only [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _), noise] using h

end YMMassGap.DetectorTail
