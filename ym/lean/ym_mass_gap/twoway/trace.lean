module

public import ym_mass_gap.twoway.tail

/-! A trace in an eigenbasis of a positive transfer operator. The set of
eigenvalue pairs can be infinite. Powers of a zero eigenvalue are handled
without assuming a strictly positive transfer matrix. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Polynomial Finset Filter Topology
namespace YMMassGap.TwoWay
open Windows
variable {n D j : ℕ} {h z : ℝ} {P : ℝ[X]}

variable {ι : Type*} {m : ℕ → ℝ} {w x : ι → ℝ}

theorem scan_sum (deg : P.natDegree ≤ n)
    (data : ∀ l ≤ n, HasSum (fun i => w i * x i ^ l) (m l)) :
    HasSum (fun i => w i * P.eval (x i)) (scan n P m) := by
  have a : HasSum (fun i => ∑ l ∈ range (n+1), P.coeff l * (w i * x i^l))
      (scan n P m) :=
    hasSum_sum (s:=range (n+1)) (f:=fun l i => P.coeff l * (w i * x i^l))
      (a:=fun l => P.coeff l * m l) fun l hl =>
        (data l (mem_range_succ_iff.mp hl)).mul_left _
  apply a.congr_fun
  intro i
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The measured half-width is 10n. Squaring consumes moments through 20n. -/
theorem sum_tail (hh : 0 < h) (scale : h*D = 1) (deg : P.natDegree ≤ 10*n)
    (band : ∀ z ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), gain n h ≤ (P.eval z)^2)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (data : ∀ l ≤ max (20*n) (atTime D (2*j+1)), HasSum (fun i => w i * x i ^ l) (m l)) :
    0 ≤ scan (20*n) (P^2) m ∧
    m (atTime D j) ≤ exp (-(j:ℝ)/4) * m (atTime D 0) +
      (exp (((j:ℝ)+1)/4) / gain n h) * scan (20*n) (P^2) m +
      exp (-((j:ℝ)+1)/4) * m (atTime D (2*j+1)) := by
  have square := scan_sum (w:=w) (x:=x) (P:=P^2) (n:=20*n) (m:=m)
    (by rw [natDegree_pow]; omega) (fun l hl => data l (le_max_of_le_left hl))
  simp only [eval_pow] at square
  refine ⟨square.nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _)),?_⟩
  have sum (u : ℕ) (hu : u ≤ 2*j+1) :=
    data (atTime D u) (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hu) _))
  have a := (sum 0 (Nat.zero_le _)).mul_left (exp (-(j:ℝ)/4))
  have b := square.mul_left (exp (((j:ℝ)+1)/4) / gain n h)
  have c := (sum (2*j+1) le_rfl).mul_left (exp (-((j:ℝ)+1)/4))
  apply sub_nonneg.mp
  apply (((a.add b).add c).sub (sum j (by omega))).nonneg
  intro i
  linarith only [mul_le_mul_of_nonneg_left (pointwise hh scale band (hx i) j) (hw i)]

variable {L : ℕ} {u v B : ι → ℝ}

/-- u and v are the two transfer eigenvalues. B contains the nonnegative
squared matrix element and any common normalization. Only the time range
actually used by the experiment needs an expansion. -/
theorem ratio_sum {l : ℕ} (hl : l < L)
    (sum : HasSum (fun i => B i * u i ^ (L-l) * v i ^ l) (m l)) :
    HasSum (fun i => B i * u i^L * (v i / u i)^l) (m l) := by
  apply sum.congr_fun
  intro i
  by_cases a : u i = 0
  · have l1 : L ≠ 0 := by omega
    have l2 : L-l ≠ 0 := by omega
    simp [a,zero_pow l1,zero_pow l2]
  · have e : u i ^ L = u i ^ (L-l) * u i ^ l := by
      rw [← pow_add,Nat.sub_add_cancel hl.le]
    rw [e,div_pow]
    field_simp

theorem trace_bound (hh : 0 < h) (scale : h*D = 1) (deg : P.natDegree ≤ 10*n)
    (band : ∀ z ∈ Set.Icc (exp (-(h/4))) (exp (h/4)), gain n h ≤ (P.eval z)^2)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i, 0 ≤ B i)
    (fit : max (20*n) (atTime D (2*j+1)) < L)
    (data : ∀ l ≤ max (20*n) (atTime D (2*j+1)),
      HasSum (fun i => B i * u i ^ (L-l) * v i ^ l) (m l)) :
    0 ≤ scan (20*n) (P^2) m ∧
    m (atTime D j) ≤ exp (-(j:ℝ)/4) * m (atTime D 0) +
      (exp (((j:ℝ)+1)/4) / gain n h) * scan (20*n) (P^2) m +
      exp (-((j:ℝ)+1)/4) * m (atTime D (2*j+1)) :=
  sum_tail hh scale deg band (w:=fun i => B i * u i ^ L) (x:=fun i => v i / u i)
    (fun i => mul_nonneg (hB i) (pow_nonneg (hu i) _)) (fun i => div_nonneg (hv i) (hu i))
    (fun l hl => ratio_sum (m:=m) (lt_of_le_of_lt hl fit) (data l hl))

end YMMassGap.TwoWay
