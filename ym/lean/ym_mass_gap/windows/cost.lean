module

public import ym_mass_gap.windows.matching

/-! The exact price of the positive interpolation goes to zero whenever
the square of the number of matched lags times the spacing goes to zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

theorem price_estimate (n : ℕ) (hh : 0 < h) (small : h ≤ 1/2) :
    (n * arcosh (point h))^2 ≤ 16 * ((n:ℝ)^2 * h) := by
  let v := arcosh (point h)
  have p := arcosh_nonneg (outside hh).le
  have v0 : 0 ≤ v/2 := by unfold v; positivity
  have low := pow_le_pow_left₀ v0 (self_le_sinh_iff.mpr v0) 2
  have e : point h = 2 * sinh (v/2)^2 + 1 := by
    calc
      _ = cosh v := (cosh_arcosh (outside hh).le).symm
      _ = cosh (2*(v/2)) := by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      _ = _ := by rw [cosh_two_mul,sinh_sq]; ring
  have ub : exp h ≤ 1 + 2*h := by
    refine (exp_bound_div_one_sub_of_interval hh.le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have b : v^2 ≤ 16*h := by
    unfold point at e
    linarith only [ub,low,e]
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg (n:ℝ))).trans (by ring_nf; exact le_rfl)

theorem cost_limit {N : ℕ → ℕ} {a : ℕ → ℝ} (ha : ∀ᶠ l in atTop, 0 < a l ∧ a l ≤ 1/2)
    (thin : Tendsto (fun l => (N l:ℝ)^2 * a l) atTop (𝓝 0)) :
    Tendsto (fun l => cost (N l) (a l)) atTop (𝓝 0) := by
  have small : Tendsto (fun l => (N l * arcosh (point (a l)))^2) atTop (𝓝 0) := by
    have ub := thin.const_mul (16:ℝ)
    rw [mul_zero] at ub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
      (Eventually.of_forall fun _ => sq_nonneg _) (ha.mono fun _ h => price_estimate _ h.1 h.2)
  have r : Tendsto (fun l => N l * arcosh (point (a l))) atTop (𝓝 0) := by
    have q := small.sqrt
    rw [sqrt_zero] at q
    apply q.congr'
    filter_upwards [ha] with l hl
    exact sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (arcosh_nonneg (outside hl.1).le))
  have t := ((continuous_cosh.continuousAt.tendsto.comp r).sub_const 1).div_const 2
  simpa only [cost,excess,cosh_zero,sub_self,zero_div,Function.comp_def] using t

theorem upper_bounds (n : ℕ) (hh : 0 < h) (ht : 0 ≤ t) :
    exp (-t) / (1 + cost n h) ≤ upper n h t ∧ upper n h t ≤ exp (-t) := by
  have pc : 0 < 1 + cost n h := by linarith [cost_nn n h]
  have w : 1 ≤ pos n (point h) 0 := by
    unfold pos
    linarith only [first_weight n (outside hh),le_abs_self (weight n (point h) 0)]
  constructor
  · apply div_le_div_of_nonneg_right _ pc.le
    have low := single_le_sum (s:=range (n+1)) (f:=fun i =>
      pos n (point h) i * exp (-energy n h i * t))
      (fun i _ => mul_nonneg (pos_nn _ _ _) (exp_pos _).le) (mem_range.mpr (Nat.zero_lt_succ n))
    rw [energy_first n hh,neg_one_mul] at low
    exact (le_mul_of_one_le_left (exp_pos _).le w).trans low
  · unfold upper
    rw [div_le_iff₀ pc,mul_comm (exp (-t)),cost,← pos_total n (outside hh),sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (energy_ge n hh i) ht]))
      (pos_nn _ _ _)

theorem lower_bounds (n : ℕ) (hh : 0 < h) (ht : 0 ≤ t) :
    1 / (1 + cost n h) ≤ lower n h t ∧ lower n h t ≤ 1 := by
  have pc : 0 < 1 + cost n h := by linarith [cost_nn n h]
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (sum_nonneg fun i _ => mul_nonneg (neg_nn _ _ _) (exp_pos _).le)) pc.le
  · unfold lower
    rw [div_le_iff₀ pc,one_mul,cost,← neg_total n (outside hh)]
    refine add_le_add_right (sum_le_sum fun i _ => mul_le_of_le_one_right
      (neg_nn _ _ _) (exp_le_one_iff.mpr ?_)) _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_trans zero_le_one
      (energy_ge n hh i))) ht

end YMMassGap.Windows
