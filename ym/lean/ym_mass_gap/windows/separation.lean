module

public import ym_mass_gap.windows.resolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Converse at larger degrees, for arbitrary positive probability measures
of the one-step eigenvalue z. The signed sum is determined by moments
through n. A bound on this sum requires actual dynamical information. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory

def probe (n : ℕ) (h : ℝ) : ℝ[X] :=
  (T ℝ n).comp (C (2 * exp h) * X - 1)

lemma degree (n : ℕ) (h : ℝ) : (probe n h).natDegree ≤ n := by
  have v : (C (2 * exp h) * X - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X,zero_add])) (by simp))
  unfold probe
  rw [natDegree_comp,natDegree_T,Int.natAbs_natCast]
  simpa using Nat.mul_le_mul_left n v

lemma inside (n : ℕ) (h : ℝ) (hx : 0 ≤ x) (hb : x ≤ exp (-h)) :
    |(probe n h).eval x| ≤ 1 := by
  have small : 2*exp h*x - 1 ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left hb (exp_pos h).le
    rw [← exp_add,add_neg_cancel,exp_zero] at a
    linarith
  have low : -1 ≤ 2*exp h*x - 1 := by
    linarith only [mul_nonneg (exp_pos h).le hx]
  simp only [probe,eval_comp,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  rw [← cos_arccos low small,T_real_cos]
  exact abs_cos_le_one _

private lemma beyond (n : ℕ) (h : ℝ) (hx : 1 ≤ 2*exp h*x - 1) :
    (probe n h).eval x = cosh (n * arcosh (2*exp h*x - 1)) := by
  simp only [probe,eval_comp,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  rw [← cosh_arcosh hx,T_real_cosh,Int.cast_natCast,cosh_arcosh hx]

lemma floor (n : ℕ) (h : ℝ) (hx : 0 ≤ x) : -1 ≤ (probe n h).eval x := by
  by_cases b : x ≤ exp (-h)
  · exact (abs_le.mp (inside n h hx b)).1
  have a := mul_le_mul_of_nonneg_left (le_of_not_ge b) (exp_pos h).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  rw [beyond n h (x:=x) (by linarith)]
  linarith only [one_le_cosh ((n:ℝ) * arcosh (2*exp h*x - 1))]

lemma strong (n : ℕ) (hh : 0 < h) (hx : exp (-(h/2)) ≤ x) :
    cosh (n * √h) ≤ (probe n h).eval x := by
  have a := mul_le_mul_of_nonneg_left hx (exp_pos h).le
  rw [← exp_add,show h + -(h/2) = h/2 by ring] at a
  have c := cosh_le_exp_half_sq (√h)
  rw [sq_sqrt hh.le] at c
  have p := one_le_exp (show 0 ≤ h/2 by positivity)
  have he : 1 ≤ 2*exp h*x-1 := by linarith
  have u : √h ≤ arcosh (2*exp h*x-1) := by
    have v := cosh_le_cosh.mp (show cosh (√h) ≤ cosh (arcosh (2*exp h*x-1)) by
      rw [cosh_arcosh he]; linarith)
    rwa [abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (arcosh_nonneg he)] at v
  rw [beyond n h he,cosh_le_cosh,abs_of_nonneg (by positivity : 0 ≤ n * √h),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (arcosh_nonneg he))]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

def reading (n : ℕ) (h : ℝ) (μ : Measure ℝ) :=
  ∑ j ∈ range (n+1), (probe n h).coeff j * ∫ z : ℝ, z^j ∂μ

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma polynomial_mean (n : ℕ) (h : ℝ) (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun z => (probe n h).eval z) μ ∧
    (∫ z, (probe n h).eval z ∂μ) = reading n h μ := by
  let f := fun (j : ℕ) (z : ℝ) => (probe n h).coeff j * z^j
  have int (j : ℕ) (_ : j ∈ range (n+1)) : Integrable (f j) μ := by
    apply Integrable.const_mul
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [supp] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree n h))]
  refine ⟨integrable_finsetSum _ int,?_⟩
  rw [integral_finsetSum _ int]
  simp only [f,integral_const_mul,reading]

theorem low_weight (n : ℕ) (hh : 0 < h) (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) :
    μ.real (Set.Ici (exp (-(h/2)))) * (1 + cosh (n * √h)) ≤ 1 + reading n h μ := by
  let A := Set.Ici (exp (-(h/2)))
  let c := 1 + cosh (n * √h)
  have ha : MeasurableSet A := measurableSet_Ici
  obtain ⟨int,eq⟩ := polynomial_mean n h supp
  have w : ∀ᵐ z ∂μ, A.indicator (fun _ => c) z ≤ 1 + (probe n h).eval z := by
    filter_upwards [supp] with z hz
    by_cases hz' : z ∈ A
    · rw [Set.indicator_of_mem hz']
      exact add_le_add_right (strong n hh hz') _
    · rw [Set.indicator_of_notMem hz']
      linarith only [floor n h hz.1]
  have z := integral_mono_ae ((integrable_const c).indicator ha) ((integrable_const 1).add int) w
  simp only [Pi.add_apply] at z
  rw [integral_indicator_const _ ha,smul_eq_mul,integral_add (integrable_const (1:ℝ)) int,
    eq,integral_const,probReal_univ,one_smul] at z
  exact z

theorem separation (hh : 0 < h) (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1)
    (gap : ∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-h)))
    (data : ∀ j : ℕ, j ≤ n → (∫ z : ℝ, z^j ∂μ) = ∫ z : ℝ, z^j ∂ν) :
    μ.real (Set.Ici (exp (-(h/2)))) * (1 + cosh (n * √h)) ≤ 2 := by
  have equal : reading n h μ = reading n h ν :=
    sum_congr rfl fun j hj => by rw [data j (mem_range_succ_iff.mp hj)]
  have supp' : ∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) 1 :=
    gap.mono fun _ hz => ⟨hz.1,hz.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le))⟩
  obtain ⟨int,eq⟩ := polynomial_mean n h supp'
  have bound := integral_mono_ae int (integrable_const (1:ℝ)) (gap.mono fun _ hz =>
    (le_abs_self _).trans (inside n h hz.1 hz.2))
  rw [integral_const,probReal_univ,one_smul,eq] at bound
  have w := low_weight n hh supp
  rw [equal] at w
  linarith only [w,bound]

end YMMassGap.Windows
