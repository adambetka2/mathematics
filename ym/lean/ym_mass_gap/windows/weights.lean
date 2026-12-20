module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact extrapolation outside the Chebyshev nodes. The alternating
weights will be split into two positive spectral measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

def weight (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (∏ j ∈ (range (n+1)).erase i, (x - node n j)) /
  (∏ j ∈ (range (n+1)).erase i, (node n i - node n j))

theorem extrapolate (x : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∑ i ∈ range (n+1), weight n x i * p.eval (node n i) = p.eval x := by
  have hd : p.degree < ((range (n+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have E := congrArg (fun q : ℝ[X] => q.eval x)
    (Lagrange.eq_interpolate (strictAntiOn_node n).injOn hd)
  rw [Lagrange.interpolate_eq_sum] at E
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X] at E
  refine Eq.trans ?_ E.symm
  refine sum_congr rfl fun i _ => ?_
  unfold weight
  ring

theorem unit_sum (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n+1), weight n x i = 1 := by
  simpa using extrapolate (n:=n) x (p:=1) (by simp)

theorem signs (hx : 1 < x) (hj : j ≤ n) :
    0 < (-1)^j * weight n x j := by
  have p := zero_lt_prod_node_sub_node hj
  have u : 0 < ∏ l ∈ (range (n+1)).erase j, (x - node n l) :=
    prod_pos fun l _ => sub_pos.mpr (lt_of_le_of_lt node_mem_Icc.2 hx)
  have t := div_pos u p
  convert t using 1
  unfold weight
  rw [div_mul_eq_div_div,div_eq_mul_inv _ ((-1:ℝ)^j),← inv_pow,inv_neg,inv_one]
  ring

theorem first_weight (n : ℕ) (hx : 1 < x) : 1 ≤ weight n x 0 := by
  have p := zero_lt_prod_node_sub_node (Nat.zero_le n)
  simp only [pow_zero,one_mul,node_eq_one] at p
  unfold weight
  rw [node_eq_one,le_div_iff₀ p,one_mul]
  exact prod_le_prod₀ (fun l _ => sub_nonneg.mpr node_mem_Icc.2)
    fun l _ => by linarith only [hx]

theorem absolute_sum (n : ℕ) (hx : 1 < x) :
    ∑ i ∈ range (n+1), |weight n x i| = cosh (n * arcosh x) := by
  have t := extrapolate (n:=n) (p:=T ℝ n) x (by simp [natDegree_T])
  have val : (T ℝ n).eval x = cosh (n * arcosh x) := by
    have e := T_real_cosh (arcosh x) (n:ℤ)
    rw [cosh_arcosh hx.le,Int.cast_natCast] at e
    exact e
  rw [← val,← t]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range_succ_iff.mp hi
  rw [eval_T_real_node (mem_Iic.mpr h),mul_comm]
  exact (show |(-1:ℝ)^i * weight n x i| = |weight n x i| by
    simp [abs_mul]).symm.trans (abs_of_pos (signs hx h))

def pos (n : ℕ) (x : ℝ) (i : ℕ) : ℝ := (|weight n x i| + weight n x i) / 2
def neg (n : ℕ) (x : ℝ) (i : ℕ) : ℝ := (|weight n x i| - weight n x i) / 2
def excess (n : ℕ) (x : ℝ) : ℝ := (cosh (n * arcosh x) - 1) / 2

lemma pos_nn (n : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ pos n x i := by
  unfold pos
  linarith [neg_le_abs (weight n x i)]

lemma neg_nn (n : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ neg n x i := by
  unfold neg
  linarith [le_abs_self (weight n x i)]

lemma excess_nn (n : ℕ) (x : ℝ) : 0 ≤ excess n x :=
  div_nonneg (sub_nonneg.mpr (one_le_cosh _)) (by norm_num)

lemma neg_total (n : ℕ) (hx : 1 < x) :
    ∑ i ∈ range (n+1), neg n x i = excess n x := by
  unfold neg excess
  rw [← sum_div,sum_sub_distrib,absolute_sum n hx,unit_sum]

lemma pos_total (n : ℕ) (hx : 1 < x) :
    ∑ i ∈ range (n+1), pos n x i = 1 + excess n x := by
  unfold pos excess
  rw [← sum_div,sum_add_distrib,absolute_sum n hx,unit_sum]
  ring

end YMMassGap.Windows
