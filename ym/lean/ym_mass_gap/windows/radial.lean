module

public import ym_mass_gap.windows.spectra
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! A scalar control with a t⁻⁸ short-distance singularity. Multiplication
by the same positive profile preserves all the exact equalities at positive
times. These laws do not purport to furnish the Yang–Mills stress tensor. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory

def line (E t : ℝ) : ℝ := exp (-E*t) / t^8

theorem continuum (E : ℝ) (ht : 0 < t) :
    line E t = ∫ y : ℝ in Set.Ioi 0, (y^7 / 5040) * exp (-(E+y)*t) := by
  have g : Gamma 8 = 5040 := by
    simp [Nat.factorial]
  have a := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 8) ht
  rw [g,show (8:ℝ)-1 = (7:ℕ) by norm_num] at a
  norm_cast at a
  have eq (y : ℝ) : (y^7 / 5040) * exp (-(E+y)*t) =
      (exp (-E*t)/5040) * (y^7 * exp (-(t*y))) := by
    rw [show -(E+y)*t = -E*t + -(t*y) by ring,exp_add]
    ring
  simp_rw [eq,integral_const_mul]
  rw [a,line]
  field_simp

def heavy (n : ℕ) (h t : ℝ) : ℝ := upper n h t / t^8
def light (n : ℕ) (h t : ℝ) : ℝ := lower n h t / t^8

theorem weighted (n : ℕ) (h t : ℝ) :
    heavy n h t = (∑ i ∈ range (n+1), pos n (point h) i * line (energy n h i) t) /
      (1+cost n h) ∧
    light n h t = (line 0 t + ∑ i ∈ range (n+1), neg n (point h) i * line (energy n h i) t) /
      (1+cost n h) := by
  simp only [heavy,light,line,upper,lower,neg_zero,zero_mul,exp_zero,← mul_div_assoc,← sum_div]
  constructor <;> ring

/-- An entire interval of exact samples, including adjacent equalities. -/
theorem radial_match (hh : 0 < h) (hj : j ≤ n) :
    heavy n h (j*h) = light n h (j*h) := by
  rw [heavy,light,identical hh hj]

theorem uv (n : ℕ) (hh : 0 < h) :
    Tendsto (fun t => t^8 * heavy n h t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => t^8 * light n h t) (𝓝[>] 0) (𝓝 1) := by
  have u : Continuous (upper n h) := by unfold upper; fun_prop
  have l : Continuous (lower n h) := by unfold lower; fun_prop
  have a := u.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
  have b := l.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
  unfold ContinuousWithinAt at a b
  rw [(normalized n hh).1] at a
  rw [(normalized n hh).2] at b
  constructor
  · apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := (Set.mem_Ioi.mp ht).ne'
    rw [heavy,mul_div_cancel₀ _ (pow_ne_zero _ this)]
  · apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := (Set.mem_Ioi.mp ht).ne'
    rw [light,mul_div_cancel₀ _ (pow_ne_zero _ this)]

theorem radial (n : ℕ) (hh : 0 < h) {s : ℝ} (ht : 0 < t) (hsub : t ≤ s) :
    s^8 * heavy n h s ≤ t^8 * heavy n h t ∧
    s^8 * light n h s ≤ t^8 * light n h t := by
  have hp := pow_ne_zero 8 (ht.trans_le hsub).ne'
  have hq := pow_ne_zero 8 ht.ne'
  have cp : 0 ≤ 1 + cost n h := by linarith only [cost_nn n h]
  have dec (i : ℕ) : exp (-energy n h i * s) ≤ exp (-energy n h i * t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsub
      (neg_nonpos.mpr (zero_le_one.trans (energy_ge n hh i))))
  rw [heavy,heavy,light,light,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hq,
    mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hq]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dec i) (pos_nn _ _ _)) cp,
    div_le_div_of_nonneg_right (add_le_add_right (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (dec i) (neg_nn _ _ _)) _) cp⟩

theorem radial_bounds (n : ℕ) (hh : 0 < h) (ht : 0 < t) :
    line 1 t / (1 + cost n h) ≤ heavy n h t ∧ heavy n h t ≤ line 1 t ∧
    line 0 t / (1 + cost n h) ≤ light n h t ∧ light n h t ≤ line 0 t := by
  simp only [heavy,light,line,neg_one_mul,neg_zero,zero_mul,exp_zero]
  rw [div_right_comm (exp (-t)),div_right_comm (1:ℝ)]
  obtain ⟨a,b⟩ := upper_bounds n hh ht.le
  obtain ⟨c,d⟩ := lower_bounds n hh ht.le
  exact ⟨div_le_div_of_nonneg_right a (by positivity),div_le_div_of_nonneg_right b (by positivity),
    div_le_div_of_nonneg_right c (by positivity),div_le_div_of_nonneg_right d (by positivity)⟩

theorem light_no_gap (n : ℕ) (hh : 0 < h) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-b*t) < light n h t := by
  have p := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8:ℝ) b hb).const_mul C
  rw [mul_zero] at p
  have a : 0 < 1 / (1 + cost n h) := one_div_pos.mpr (by linarith [cost_nn n h])
  filter_upwards [p.eventually (gt_mem_nhds a),eventually_gt_atTop (0:ℝ)] with x he hx
  apply lt_of_lt_of_le _ (radial_bounds n hh hx).2.2.1
  simp only [line,neg_zero,zero_mul,exp_zero]
  rw [div_right_comm,lt_div_iff₀ (by positivity)]
  have l : x ^ (8:ℝ) = x ^ (8:ℕ) := by norm_cast
  rw [l] at he
  linarith only [he]

end YMMassGap.Windows
