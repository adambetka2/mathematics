module

public import ym_mass_gap.windows

/-! A periodic trace can involve arbitrarily large positive eigenvalue
ratios. Shift the damping polynomial so it resolves a two-sided interval,
then square before integrating. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

def gain (n : ℕ) (h : ℝ) := (1 + cosh (n * √h))^2

lemma gain_pos (n : ℕ) (h : ℝ) : 0 < gain n h := by
  unfold gain
  exact pow_pos (by linarith only [one_le_cosh (n * √h)]) _

lemma majorant_small (hh : 0 < h) (scale : h*D = 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    majorant D h z ≤ 1 := by
  have cmp (i : ℕ) (hi : i ∈ range D) : ((i:ℝ)+1)^8 * z^i ≤ (D:ℝ)^8 := by
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.1 hz.2)).trans ?_
    have e : i+1 ≤ D := mem_range.mp hi
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast e) _
  unfold majorant
  refine (mul_le_mul_of_nonneg_left (sum_le_sum cmp) (pow_nonneg hh.le _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← pow_succ',← mul_pow,scale,one_pow]

/-- Every z≥0 is allowed. Only the comparison on z≤exp(-h) uses a gap. -/
theorem square_test (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (strong : 2 ≤ cosh (n * √h)) :
    ∃ R : ℝ[X], R.natDegree ≤ 10*n ∧
      (∀ z ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), gain n h ≤ (R.eval z)^2) ∧
      (∀ z ∈ Set.Icc (0:ℝ) (exp (-h)),
        (R.eval z)^2 ≤ (4 * 48^9)^2 * majorant D h z) := by
  obtain ⟨Q,deg,core⟩ := detector hh hs scale strong
  let c := exp (-(h/4))
  have p : 0 < c := exp_pos _
  have small : c ≤ 1 := exp_le_one_iff.mpr (by linarith)
  refine ⟨Q.comp (C c * X),?_,?_,?_⟩
  · rw [natDegree_comp]
    have a : (C c * X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X,zero_add])
    exact (Nat.mul_le_mul deg a).trans (by simp)
  · intro x hx
    have low : exp (-(h/2)) ≤ c*x := by
      have t := mul_le_mul_of_nonneg_left hx.1 p.le
      unfold c at t
      rwa [← exp_add,show -(h/4) + -(h/4) = -(h/2) by ring] at t
    have high : c*x ≤ 1 := by
      have t := mul_le_mul_of_nonneg_left hx.2 p.le
      unfold c at t
      rwa [← exp_add,neg_add_cancel,exp_zero] at t
    rw [eval_comp,eval_mul,eval_C,eval_X,gain]
    exact pow_le_pow_left₀ (by linarith only [one_le_cosh (n * √h)])
      ((core _ ⟨(exp_pos _).le.trans low,high⟩).2.1 low) _
  · intro x hx
    have le : c*x ≤ x := mul_le_of_le_one_left hx.1 small
    have domain : c*x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg p.le hx.1, le.trans (hx.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)))⟩
    have m : majorant D h (c*x) ≤ majorant D h x := by
      unfold majorant
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ domain.1 le i) (by positivity)) (by positivity)
    have b := core (c*x) domain
    have l := b.2.2 (le.trans hx.2)
    rw [eval_comp,eval_mul,eval_C,eval_X]
    refine (pow_le_pow_left₀ b.1 l 2).trans ?_
    rw [mul_pow]
    have mn : 0 ≤ majorant D h (c*x) := by
      unfold majorant
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ =>
        mul_nonneg (by positivity) (pow_nonneg domain.1 i))
    have v := majorant_small hh scale domain
    exact mul_le_mul_of_nonneg_left ((show (majorant D h (c*x))^2 ≤ majorant D h (c*x) by nlinarith only [mul_le_mul_of_nonneg_left v mn]).trans m) (by positivity)

end YMMassGap.TwoWay
