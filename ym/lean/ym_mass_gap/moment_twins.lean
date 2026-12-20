module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Positive energy laws with identical moments of all nonnegative integer
orders and different exponential thresholds. No Wilson origin is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Filter Real

namespace YMMassGap.MomentTwins

def x (j : ℕ) : ℝ := 2 ^ j

def a : ℕ → ℝ
  | 0 => 1
  | j+1 => -2 * a j / (x (j+1) - 1)

private theorem x_one (j : ℕ) : 1 ≤ x j := one_le_pow₀ (by norm_num)
private theorem x_succ (j : ℕ) : x (j+1) = 2*x j := by unfold x; rw [pow_succ, mul_comm]

private theorem den (j : ℕ) : 0 < x (j+1) - 1 := by
  rw [x_succ]; linarith [x_one j]

private theorem rec_a (j : ℕ) : a (j+1) * (x (j+1) - 1) = -2 * a j := by
  rw [a, div_mul_cancel₀ _ (den j).ne']

theorem absolute (k : ℕ) : Summable (fun j => |a j| * x j ^ k) := by
  apply summable_of_ratio_norm_eventually_le (r:=(1:ℝ)/2) (by norm_num)
  have lim : Tendsto x atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [lim.eventually (eventually_ge_atTop (4*2^k+1))] with j hj
  have ha : 0 ≤ x j := (show (0:ℝ) ≤ 1 by norm_num).trans (x_one j)
  have hb : 0 ≤ x (j+1) := by linarith [den j]
  have bd : 4*2^k ≤ x (j+1)-1 := by rw [x_succ]; linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_iff_left₀ (den j)).mp
  calc
    _ = |a (j+1) * (x (j+1)-1)| * (2^k * x j ^ k) := by
      rw [abs_mul, abs_of_pos (den j), x_succ, mul_pow]
      ring
    _ = (1/2 * (|a j| * x j ^ k)) * (4*2^k) := by
      rw [rec_a, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bd (by positivity)

private theorem abs_a : Summable (fun j => |a j|) := by simpa using absolute 0

private theorem zero_sum : (∑' j, a j) = 0 := by
  let u := fun j => a j / x j
  have hu : Summable u := by
    refine Summable.of_norm_bounded abs_a ?_
    intro j
    rw [Real.norm_eq_abs, show u j = _ from rfl, abs_div,
      abs_of_pos (by linarith [x_one j] : 0 < x j)]
    exact div_le_self (abs_nonneg _) (x_one j)
  have hs : Summable a := by
    refine Summable.of_norm_bounded abs_a fun i => ?_
    rw [Real.norm_eq_abs]
  have e (j) : a (j+1) = u (j+1) - u j := by
    have d := rec_a j
    unfold u
    rw [x_succ] at d ⊢
    have hx : 0 < x j := by linarith [x_one j]
    field_simp
    linarith
  have ht := hu.tsum_eq_zero_add
  rw [hs.tsum_eq_zero_add]
  simp_rw [e]
  rw [((summable_nat_add_iff 1).mpr hu).tsum_sub hu]
  have h0 : u 0 = 1 := by simp [u,x,a]
  linarith [show a 0 = 1 from rfl]

private theorem shifted_sum (k : ℕ) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 0) :
    Summable (fun j => a j * (x j + z)^k) := by
  refine Summable.of_norm_bounded (absolute k) fun j => ?_
  have h : 0 ≤ x j + z := by linarith [x_one j]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg h k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (by linarith) k) (abs_nonneg _)

/-- The signed measure kills every polynomial, even after any shift in [-1,0]. -/
theorem cancellation (k : ℕ) (z : ℝ) (hl : -1 ≤ z) (hu : z ≤ 0) :
    (∑' j, a j * (x j + z)^k) = 0 := by
  induction k generalizing z with
  | zero => simpa using zero_sum
  | succ k ih =>
    let g := fun j => a j * (x j + z)^(k+1) - (1+z) * (a j * (x j + z)^k)
    have hg : Summable g := (shifted_sum (k+1) hl hu).sub ((shifted_sum k hl hu).mul_left (1+z))
    have step (j) : g (j+1) = (-2*2^k) * (a j * (x j + z/2)^k) := by
      unfold g
      rw [pow_succ]
      calc
        _ = a (j+1) * (x (j+1) - 1) * (x (j+1) + z)^k := by ring
        _ = _ := by
          rw [rec_a,x_succ,show 2*x j + z = 2*(x j + z/2) by ring,mul_pow]
          ring
    have h0 : g 0 = 0 := by simp [g,a,x,pow_succ]; ring
    have t := hg.tsum_eq_zero_add
    rw [h0] at t
    simp_rw [step] at t
    rw [tsum_mul_left,ih (z/2) (by linarith) (by linarith)] at t
    unfold g at t
    rw [(shifted_sum (k+1) hl hu).tsum_sub ((shifted_sum k hl hu).mul_left (1+z)),
      tsum_mul_left, ih z hl hu] at t
    linarith


/-- True selects the positive coefficients, false their negative parts. -/
def weight (side : Bool) (j : ℕ) : ℝ := max (if side then a j else -a j) 0

def offset (l : ℕ) : ℝ := 1/((l:ℝ)+1) - 1
def energy (j l : ℕ) := x j + offset l
def mix (l : ℕ) : ℝ := (1/2)^l

theorem positive (j l : ℕ) : 0 < energy j l := by
  unfold energy offset
  linarith [x_one j, show (0:ℝ)<1/((l:ℝ)+1) by positivity]

private theorem upper (l : ℕ) : offset l ≤ 0 := by
  unfold offset
  exact sub_nonpos.mpr (div_le_self (by norm_num) (by simp))

theorem nonnegative (s : Bool) (j : ℕ) : 0 ≤ weight s j := le_max_right _ _

private theorem abs_le (s : Bool) (j : ℕ) : weight s j ≤ |a j| := by
  apply max_le _ (abs_nonneg _)
  cases s
  · exact neg_le_abs _
  · exact le_abs_self _

private theorem diff (j : ℕ) : weight true j - weight false j = a j := by
  simp only [weight, ite_true, Bool.false_eq_true, ite_false]
  rcases le_total 0 (a j) with l | l
  · rw [max_eq_left l, max_eq_right (by linarith : -a j ≤ 0)]; ring
  · rw [max_eq_right l, max_eq_left (by linarith : 0 ≤ -a j)]; ring

private theorem bound (s : Bool) (k l j : ℕ) :
    weight s j * energy j l ^ k ≤ |a j| * x j ^ k :=
  mul_le_mul (abs_le s j) (pow_le_pow_left₀ (positive j l).le (by
    unfold energy; linarith [upper l]) k)
    (pow_nonneg (positive j l).le _) (abs_nonneg _)

theorem layer (s : Bool) (k l : ℕ) :
    Summable (fun j => weight s j * energy j l ^ k) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (nonnegative s j)
    (pow_nonneg (positive j l).le k)) (bound s k l) (absolute k)

def moment (s : Bool) (k : ℕ) :=
  ∑' l, mix l * ∑' j, weight s j * energy j l ^ k

private theorem mixing : Summable mix :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem mix_pos (l : ℕ) : 0 < mix l := by unfold mix; positivity

theorem finite_moment (s : Bool) (k : ℕ) :
    Summable (fun l => mix l * ∑' j, weight s j * energy j l ^ k) := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (mix_pos _).le
    (tsum_nonneg fun j => mul_nonneg (nonnegative s j) (pow_nonneg (positive j l).le _)))
    ?_ (mixing.mul_right (∑' j, |a j| * x j ^ k))
  intro l
  exact mul_le_mul_of_nonneg_left ((layer s k l).tsum_le_tsum (bound s k l) (absolute k))
    (mix_pos _).le

theorem same_moments (k : ℕ) : moment true k = moment false k := by
  unfold moment
  apply tsum_congr
  intro l
  congr 1
  apply sub_eq_zero.mp
  rw [← (layer true k l).tsum_sub (layer false k l)]
  simp_rw [← sub_mul, diff]
  exact cancellation k (offset l) (by unfold offset; linarith [show (0:ℝ) ≤ 1/((l:ℝ)+1) by positivity])
    (upper l)

/-- The Laplace transform restricted to strictly positive energies.
All atoms above have strictly positive energy on both sides. -/
def corr (s : Bool) (t : ℝ) :=
  ∑' l, mix l * ∑' j, weight s j * exp (-(energy j l) * t)

private theorem damp (s : Bool) (l : ℕ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    weight s j * exp (-(energy j l) * t) ≤ weight s j * energy j l ^ 0 := by
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by nlinarith [positive j l]))
    (nonnegative s _)

private theorem line (s : Bool) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun j => weight s j * exp (-(energy j l) * t)) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (nonnegative s j) (exp_pos _).le)
    (damp s l ht) (layer s 0 l)

theorem finite_corr (s : Bool) {t : ℝ} (ht : 0 < t) :
    Summable (fun l => mix l * ∑' j, weight s j * exp (-(energy j l) * t)) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (mix_pos _).le (tsum_nonneg fun _ =>
      mul_nonneg (nonnegative s _) (exp_pos _).le))
    (fun l => mul_le_mul_of_nonneg_left
      ((line s l ht).tsum_le_tsum (damp s l ht) (layer s 0 l)) (mix_pos _).le)
    (finite_moment s 0)

theorem gapped (t : ℝ) (ht : 0 < t) : corr false t ≤ moment false 0 * exp (-t) := by
  unfold moment
  rw [← tsum_mul_right]
  apply (finite_corr false ht).tsum_le_tsum _ ((finite_moment false 0).mul_right _)
  intro l
  rw [mul_assoc, ← tsum_mul_right]
  apply mul_le_mul_of_nonneg_left _ (mix_pos _).le
  apply (line false l ht).tsum_le_tsum _ ((layer false 0 l).mul_right _)
  intro j
  rw [pow_zero, mul_one]
  cases j with
  | zero => norm_num [weight,a]
  | succ i =>
    have h : 1 ≤ energy (i+1) l := by
      unfold energy offset
      linarith [den i, x_one i, x_succ i, show (0:ℝ) ≤ 1/((l:ℝ)+1) by positivity]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (nonnegative _ _)

theorem gapless {m : ℝ} (hm : 0 < m) (A : ℝ) :
    ∃ t : ℝ, 0 < t ∧ A * exp (-m*t) < corr true t := by
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt hm
  let e := energy 0 l
  have he : e < m := by
    unfold e energy x offset
    simpa using hl
  have hd : 0 < m-e := by linarith
  have hp := mix_pos l
  let t := (|A| / mix l + 1) / (m-e)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  have h : A < mix l * exp ((m-e)*t) := by
    have eq : (m-e)*t = |A| / mix l + 1 := mul_div_cancel₀ _ hd.ne'
    rw [eq]
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp (|A| / mix l + 1)) hp.le
    have c := mul_div_cancel₀ |A| hp.ne'
    nlinarith [le_abs_self A]
  have low := (finite_corr true ht).le_tsum l (fun _ _ =>
    mul_nonneg (mix_pos _).le (tsum_nonneg fun _ => mul_nonneg (nonnegative _ _) (exp_pos _).le))
  apply lt_of_lt_of_le _ low
  have one := (line true l ht).le_tsum 0 (fun _ _ => mul_nonneg (nonnegative _ _) (exp_pos _).le)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left one hp.le)
  rw [show weight true 0 = 1 by norm_num [weight,a], one_mul]
  have u := mul_lt_mul_of_pos_right h (exp_pos (-m*t))
  rw [mul_assoc, ← exp_add, show (m-e)*t + -m*t = -e*t by ring] at u
  exact u

theorem mass_pos : 0 < moment true 0 := by
  have t := (finite_moment true 0).le_tsum 0 fun l _ =>
    mul_nonneg (mix_pos _).le (tsum_nonneg fun j =>
      mul_nonneg (nonnegative _ _) (pow_nonneg (positive j l).le _))
  have u := (layer true 0 0).le_tsum 0 fun j _ =>
    mul_nonneg (nonnegative _ _) (pow_nonneg (positive j 0).le _)
  apply lt_of_lt_of_le _ t
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left u (mix_pos _).le)
  norm_num [weight, mix, a]

/-- Every energy is strictly positive. Both sides have countably
many atoms with finite total weight and equal raw
moments. Exactly one Laplace transform admits a positive common rate. -/
theorem separation :
    (∀ j l, 0 < energy j l) ∧ (∀ s j, 0 ≤ weight s j) ∧ (∀ l, 0 < mix l) ∧
    0 < moment false 0 ∧
    (∀ k, moment true k = moment false k) ∧
    (∀ t, 0 < t → corr false t ≤ moment false 0 * exp (-t)) ∧
    (∀ m : ℝ, 0 < m → ∀ A : ℝ, ∃ t : ℝ, 0 < t ∧ A * exp (-m*t) < corr true t) := by
  exact ⟨positive, nonnegative, mix_pos, (same_moments 0) ▸ mass_pos, same_moments,
    gapped, fun _ hm => gapless hm⟩

end YMMassGap.MomentTwins

