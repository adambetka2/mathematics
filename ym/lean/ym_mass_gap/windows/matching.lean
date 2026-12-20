module

public import ym_mass_gap.windows.weights

/-! Spectra with identical short-time data. Positive and negative refer
only to the interpolation weights. Both spectral laws are positive. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

def point (h : ℝ) : ℝ := 4 * exp h - 3

def z (n : ℕ) (h : ℝ) (i : ℕ) : ℝ := (3 + node n i) / (3 + point h)

def energy (n : ℕ) (h : ℝ) (i : ℕ) : ℝ := -log (z n h i) / h

def cost (n : ℕ) (h : ℝ) : ℝ := excess n (point h)

lemma cost_nn (n : ℕ) (h : ℝ) : 0 ≤ cost n h := excess_nn _ _

lemma outside (hh : 0 < h) : 1 < point h := by
  unfold point
  linarith only [add_one_le_exp h,hh]

lemma z_pos (n : ℕ) (h : ℝ) (i : ℕ) : 0 < z n h i := by
  unfold z point
  exact div_pos (by linarith only [(node_mem_Icc (n:=n) (i:=i)).1])
    (by linarith only [exp_pos h])

lemma z_first (n : ℕ) (h : ℝ) : z n h 0 = exp (-h) := by
  rw [z,node_eq_one,point,exp_neg]
  field_simp
  ring

lemma energy_first (n : ℕ) (hh : 0 < h) : energy n h 0 = 1 := by
  rw [energy,z_first,log_exp,neg_neg,div_self hh.ne']

lemma energy_ge (n : ℕ) (hh : 0 < h) (i : ℕ) : 1 ≤ energy n h i := by
  have bound : z n h i ≤ z n h 0 := by
    unfold z
    rw [node_eq_one]
    exact div_le_div_of_nonneg_right (by linarith only [(node_mem_Icc (n:=n) (i:=i)).2])
      (by linarith only [outside hh])
  rw [← energy_first n hh,energy,energy]
  exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log (z_pos _ _ _) bound)) hh.le

lemma sampled (n : ℕ) (hh : 0 < h) (i j : ℕ) :
    exp (-energy n h i * (j*h)) = (z n h i)^j := by
  rw [energy,show -(-log (z n h i)/h)*(j*h) = j * log (z n h i) by field_simp,
    exp_natCast_mul,exp_log (z_pos _ _ _)]

lemma moments (hh : 0 < h) (hj : j ≤ n) :
    ∑ i ∈ range (n+1), weight n (point h) i * (z n h i)^j = 1 := by
  let p : ℝ[X] := ((C 3 + X) * C ((3 + point h)⁻¹))^j
  have hd : p.natDegree ≤ n := by
    unfold p
    rw [natDegree_pow]
    have w : natDegree ((C 3 + X) * C ((3 + point h)⁻¹)) ≤ 1 :=
      natDegree_mul_le.trans (by
        rw [natDegree_C,add_zero]
        exact (natDegree_add_le _ _).trans (by simp))
    exact (Nat.mul_le_mul hj w).trans (by simp)
  have f (x : ℝ) : p.eval x = ((3+x)/(3+point h))^j := by
    simp [p,div_eq_mul_inv]
  have e := extrapolate (point h) hd
  simp_rw [f] at e
  rw [div_self (by linarith only [outside hh] : 3 + point h ≠ 0),one_pow] at e
  exact e

def upper (n : ℕ) (h t : ℝ) : ℝ :=
  (∑ i ∈ range (n+1), pos n (point h) i * exp (-energy n h i * t)) / (1 + cost n h)

def lower (n : ℕ) (h t : ℝ) : ℝ :=
  (1 + ∑ i ∈ range (n+1), neg n (point h) i * exp (-energy n h i * t)) / (1 + cost n h)

theorem normalized (n : ℕ) (hh : 0 < h) : upper n h 0 = 1 ∧ lower n h 0 = 1 := by
  have non : 1 + cost n h ≠ 0 := by linarith [cost_nn n h]
  simp only [upper,lower,mul_zero,exp_zero,mul_one,pos_total n (outside hh),
    neg_total n (outside hh)]
  exact ⟨div_self non,div_self non⟩

theorem identical (hh : 0 < h) (hj : j ≤ n) :
    upper n h (j*h) = lower n h (j*h) := by
  unfold upper lower
  congr 1
  simp_rw [sampled n hh]
  have eq (i : ℕ) : weight n (point h) i = pos n (point h) i - neg n (point h) i := by
    unfold pos neg
    ring
  have f := moments hh hj
  simp_rw [eq,sub_mul,sum_sub_distrib] at f
  exact sub_eq_iff_eq_add.mp f

end YMMassGap.Windows
