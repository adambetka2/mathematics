module

public import ym_mass_gap.windows.damping

/-! A polynomial that measures low spectral weight without paying for the
eighth-power growth of the total mass near zero time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory
variable {D : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The factor 4·48⁹ is deliberately loose and independent of h. -/
theorem detector (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (gain : 2 ≤ cosh (n * √h)) :
    ∃ P : ℝ[X], P.natDegree ≤ 10*n ∧ ∀ z ∈ Set.Icc (0:ℝ) 1,
      0 ≤ P.eval z ∧ (exp (-(h/2)) ≤ z → 1+cosh (n*√h) ≤ P.eval z) ∧
      (z ≤ exp (-h) → P.eval z ≤ 4 * 48^9 * majorant D h z) := by
  obtain ⟨Q,hq,q⟩ := damp hh hs gain
  let R := C 6 * Q
  refine ⟨R^9 * (1 + probe n h),?_,?_⟩
  · have a : R.natDegree ≤ n :=
      natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hq)
    have b : (1+probe n h).natDegree ≤ n :=
      (natDegree_add_le _ _).trans (max_le (by simp) (degree _ _))
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    omega
  intro z hz
  obtain ⟨l,u,v⟩ := q z hz
  have p : 0 ≤ 1 + (probe n h).eval z := by linarith only [floor n h hz.1]
  simp only [R,eval_pow,eval_mul,eval_C,eval_add,eval_one]
  refine ⟨by positivity,fun a => ?_,fun b => ?_⟩
  · exact (add_le_add_right (strong n hh a) _).trans (le_mul_of_one_le_left p
      (one_le_pow₀ (by linarith only [v a])))
  · have high : (Q.eval z)^9 ≤ 2 * 8^9 * majorant D h z :=
      (pow_le_pow_left₀ l u 9).trans (dominate hh scale hz)
    have small : 1 + (probe n h).eval z ≤ 2 := by linarith only [(abs_le.mp (inside n h hz.1 b)).2]
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (6 * Q.eval z)^9)).trans ?_
    rw [mul_pow]
    linarith only [high]

def moment (μ : Measure ℝ) (j : ℕ) := ∫ z : ℝ, z^j ∂μ
def scan (n : ℕ) (P : ℝ[X]) (f : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), P.coeff j * f j

lemma power_int (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    Integrable (fun z => z^j) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [supp] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1 _)]
  exact pow_le_one₀ hz.1 hz.2

lemma scan_eq (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1)
    {P : ℝ[X]} (deg : P.natDegree ≤ n) :
    Integrable (fun z => P.eval z) μ ∧ (∫ z, P.eval z ∂μ) = scan n P (moment μ) := by
  have a (j : ℕ) (_ : j ∈ range (n+1)) :
      Integrable (fun z => P.coeff j * z^j) μ := (power_int supp j).const_mul _
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg)]
  refine ⟨integrable_finsetSum _ a,?_⟩
  rw [integral_finsetSum _ a]
  simp only [integral_const_mul,scan,moment]

/-- The majorant sums to a bounded integral using ordinary unsigned
eighth-power data at times h,2h,...,1. -/
theorem majorant_bound (hh : 0 < h) (scale : h*D = 1)
    (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (growth : ∀ j < D, ((j:ℝ)+1)^8 * h^8 * moment μ j ≤ B) :
    Integrable (majorant D h) μ ∧ (∫ z, majorant D h z ∂μ) ≤ B := by
  have a (j : ℕ) (_ : j ∈ range D) :
      Integrable (fun z => ((j:ℝ)+1)^8 * z^j) μ := (power_int supp j).const_mul _
  refine ⟨(integrable_finsetSum _ a).const_mul _,?_⟩
  unfold majorant
  rw [integral_const_mul,integral_finsetSum _ a]
  simp only [integral_const_mul,mul_sum]
  have term (j : ℕ) (hj : j ∈ range D) :
      h^9 * (((j:ℝ)+1)^8 * ∫ z : ℝ, z^j ∂μ) ≤ h*B := by
    have p := mul_le_mul_of_nonneg_left (growth j (mem_range.mp hj)) hh.le
    unfold moment at p
    linarith only [p]
  refine (sum_le_sum term).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_comm (D:ℝ),scale,one_mul]

end YMMassGap.Windows
