module

public import ym_mass_gap.twoway.trace

/-! A sum of squares in the transfer eigenbasis. The formula uses only
nonnegative powers and is valid even if the transfer has a null space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

variable {ι : Type*} {m : ℕ → ℝ} {u v B : ι → ℝ} {L : ℕ}

def homogeneous (k : ℕ) (P : ℝ[X]) (u v : ℝ) :=
  ∑ l ∈ range (k+1), P.coeff l * (u^(k-l) * v^l)

lemma homogenize (deg : P.natDegree ≤ n) {x y : ℝ} (hx : x ≠ 0) :
    homogeneous n P x y = x^n * P.eval (y/x) := by
  rw [homogeneous,eval_eq_sum_range' (Nat.lt_succ_of_le deg),mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have e : x^n = x^(n-l) * x^l := by
    rw [← pow_add,Nat.sub_add_cancel (mem_range_succ_iff.mp hl)]
  rw [e,div_pow]
  field_simp

theorem positive_sum (deg : P.natDegree ≤ n) (fit : 2*n < L)
    (data : ∀ l ≤ 2*n, HasSum (fun i => B i * u i ^ (L-l) * v i ^ l) (m l)) :
    HasSum (fun i => B i * u i^(L-2*n) * (homogeneous n P (u i) (v i))^2)
      (scan (2*n) (P^2) m) := by
  have p := scan_sum (P:=P^2) (n:=2*n) (m:=m)
    (w:=fun i => B i * u i^L) (x:=fun i => v i/u i) (by rw [natDegree_pow]; omega)
    (fun l hl => ratio_sum (m:=m) (lt_of_le_of_lt hl fit) (data l hl))
  apply p.congr_fun
  intro i
  by_cases a : u i = 0
  · have l1 : L ≠ 0 := by omega
    have l2 : L-2*n ≠ 0 := by omega
    simp [a,zero_pow l1,zero_pow l2]
  · have e : u i ^ L = u i ^ (L-2*n) * (u i ^ n)^2 := by
      rw [← pow_mul,mul_comm n 2,← pow_add,Nat.sub_add_cancel fit.le]
    rw [homogenize deg a,eval_pow,e]
    ring

/-- At fixed period a persistent diagonal channel alone can spoil the
smallness test, even when the off-diagonal energies are well separated. -/
theorem diagonal_cost (hh : 0 < h) (deg : P.natDegree ≤ 10*n)
    (band : ∀ z ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), gain n h ≤ (P.eval z)^2)
    {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (data : ∀ l ≤ 20*n, HasSum (fun i => w i * x i ^ l) (m l))
    (i : ι) (flat : x i = 1) :
    w i ≤ scan (20*n) (P^2) m / gain n h := by
  have sum := scan_sum (P:=P^2) (n:=20*n) (by rw [natDegree_pow]; omega) data
  simp only [eval_pow] at sum
  have nn (j : ι) : 0 ≤ w j * (P.eval (x j))^2 := mul_nonneg (hw j) (sq_nonneg _)
  have a := sum.summable.le_tsum i (fun j _ => nn j)
  rw [sum.tsum_eq,flat] at a
  exact (le_div_iff₀ (gain_pos n h)).mpr ((mul_le_mul_of_nonneg_left
    (band 1 ⟨exp_le_one_iff.mpr (by linarith),one_le_exp (by linarith)⟩) (hw i)).trans a)

end YMMassGap.TwoWay
