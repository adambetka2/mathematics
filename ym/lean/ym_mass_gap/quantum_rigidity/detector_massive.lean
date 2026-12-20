module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Massive radial moments for the two-particle trial in detector-coupling.md

The substitution z = √s x separates the power of the age from the limiting
Gaussian integral. Rationalizing the energy gives a common exponential
majorant on the positive half-line, including either endpoint a = 0 or b = 0.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
open scoped Topology
namespace YMMassGap.DetectorMassive

def moment (j : ℕ) (m s a b t : ℝ) :=
  ∫ x : ℝ in Ioi 0, x^j * exp (-(x^2) - (a*s+t)*(√(m^2+x^2)-m) - b*s*x^2/(2*m))

def constant (j : ℕ) (m : ℝ) :=
  ∫ z : ℝ in Ioi 0, z^j * exp (-(1/m)*z^2)

theorem constant_pos (j : ℕ) {m : ℝ} (hm : 0 < m) : 0 < constant j m := by
  have hi : IntegrableOn (fun z : ℝ => z^j * exp (-(1/m)*z^2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1/m)
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j:ℝ))
  have hp (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) : 0 < z^j * exp (-(1/m)*z^2) := by
    change 0 < z at hz
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (0:ℝ)).Nonempty))
    exact measure_mono fun z hz => ⟨(hp z hz).ne', hz⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hp z hz).le

private def kernel (j : ℕ) (m s a b t z : ℝ) :=
  z^j * exp (-(z^2/s) - (a+t/s)*(z^2/(√(m^2+z^2/s)+m)) - b*(z^2/(2*m)))

private theorem rescale (j : ℕ) {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (a b t : ℝ) :
    (∫ z in Ioi 0, kernel j m s a b t z) = (√s)^(j+1) * moment j m s a b t := by
  let f (x : ℝ) := x^j * exp (-(x^2) - (a*s+t)*(√(m^2+x^2)-m) - b*s*x^2/(2*m))
  have eq (z : ℝ) : kernel j m s a b t z = (√s)^j * f ((√s)⁻¹*z) := by
    have e : (√s)⁻¹*z = z/√s := (div_eq_inv_mul z _).symm
    have E : √(m^2+z^2/s)-m = (z^2/s)/(√(m^2+z^2/s)+m) := by
      apply (eq_div_iff (by positivity)).mpr
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
      ring
    simp only [kernel, f, e, div_pow, Real.sq_sqrt hs.le, E]
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (√s)^j ≠ 0)]
    congr 2
    field_simp
  simp_rw [eq]
  rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 (by positivity : 0 < (√s)⁻¹),
    inv_inv, mul_zero, smul_eq_mul, pow_succ, mul_assoc]
  rfl

private theorem pointwise (j : ℕ) {m a b : ℝ} (hm : 0 < m) (hab : a+b = 2) (t z : ℝ) :
    Tendsto (fun s => kernel j m s a b t z) atTop (𝓝 (z^j * exp (-(1/m)*z^2))) := by
  have h (x : ℝ) : Tendsto (fun s : ℝ => x/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have d := (((h (z^2)).const_add (m^2)).sqrt).add_const m
  rw [add_zero, Real.sqrt_sq hm.le] at d
  have u := tendsto_const_nhds (x := z^2) |>.div d (by positivity)
  have v := ((h (z^2)).neg.sub (((h t).const_add a).mul u)).sub_const (b*(z^2/(2*m)))
  rw [show -(0:ℝ) - (a+0)*(z^2/(m+m)) - b*(z^2/(2*m)) = -(1/m)*z^2 by
    rw [show b = 2-a by linarith]; field_simp; ring] at v
  exact (Real.continuous_exp.continuousAt.tendsto.comp v).const_mul (z^j)

private theorem bound (j : ℕ) {m s a b t z : ℝ} (hm : 0 < m) (hs : 1 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hab : a+b = 2) (hz : 0 < z) :
    ‖kernel j m s a b t z‖ ≤ exp (2*m) * (z^j * exp (-2*z)) := by
  have hs' : 0 < s := by linarith
  have lower : z-m ≤ z^2/(√(m^2+z^2/s)+m) := by
    have u : z ≤ √(m^2+z^2) := by
      simpa only [Real.sqrt_sq hz.le] using Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (sq_nonneg m) : z^2 ≤ m^2+z^2)
    apply le_trans (sub_le_sub u (le_refl m))
    rw [show √(m^2+z^2)-m = z^2/(√(m^2+z^2)+m) by
      apply (eq_div_iff (by positivity)).mpr
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
      ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right
        (div_le_self (sq_nonneg _) hs) _)) _)
  have L := (mul_le_mul_of_nonneg_left lower ha).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg ht hs'.le))
      (by positivity))
  have W : z-m ≤ z^2/(2*m) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (z-m)]
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm (exp (2*m)), ← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  linarith only [L, mul_le_mul_of_nonneg_left W hb, congrArg (· * (z-m)) hab,
    div_nonneg (sq_nonneg z) hs'.le]

theorem moment_limit (j : ℕ) {m a b t : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hab : a+b = 2) :
    Tendsto (fun s : ℝ => (√s)^(j+1) * moment j m s a b t) atTop (𝓝 (constant j m)) := by
  have h : Tendsto (fun s => ∫ z in Ioi 0, kernel j m s a b t z) atTop
      (𝓝 (constant j m)) := by
    unfold constant
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ => exp (2*m) * (z^j * exp (-2*z)))
    · exact Eventually.of_forall fun s =>
        (show Measurable (kernel j m s a b t) by unfold kernel; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact bound j hm hs ha hb ht hab hz
    · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j:ℝ)) one_pos two_pos
      simpa only [Real.rpow_natCast, Real.rpow_one] using hi.const_mul (exp (2*m))
    · exact Eventually.of_forall (pointwise j hm hab t)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs using rescale j hm hs a b t

end YMMassGap.DetectorMassive
