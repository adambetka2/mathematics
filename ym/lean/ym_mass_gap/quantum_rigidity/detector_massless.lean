module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Massless radial moments for the Gaussian trial

See the Candidate section of ym/notes/wightman/detector-coupling.md.
Scaling the radius by s gives a fixed gamma majorant. For the difference
we bound the increment of the exponential by its two endpoint tangents.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter
open scoped Topology
namespace YMMassGap.DetectorMassless

def moment (j : ℕ) (s t : ℝ) :=
  ∫ x : ℝ in Ioi 0, x^j * exp (-(x^2) - 2*(s+t)*x)

private def base (j : ℕ) (x : ℝ) := x^j * exp (-2*x)

private theorem gamma (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), base j x) = (j.factorial : ℝ) / 2^(j+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := j) (b := 2)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) j)]) (by norm_num)
  simp only [rpow_one, rpow_natCast, div_one,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_add_one,
    mul_one] at h
  unfold base
  rw [h, Nat.cast_add_one, Gamma_nat_eq_factorial]
  ring

private def profile (j : ℕ) (s t x : ℝ) :=
  base j x * exp (-((x/s)^2) - 2*t*(x/s))

private theorem scale (j : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s^(j+1) * moment j s t = ∫ x in Ioi (0:ℝ), profile j s t x := by
  have h := integral_comp_mul_left_Ioi' (profile j s t) 0 hs
  rw [mul_zero, smul_eq_mul] at h
  have e (x : ℝ) : profile j s t (s*x) =
      s^j * (x^j * exp (-(x^2) - 2*(s+t)*x)) := by
    unfold profile base
    rw [mul_div_cancel_left₀ _ hs.ne', mul_assoc, ← exp_add,
      show -2*(s*x) + (-x^2 - 2*t*x) = -(x^2) - 2*(s+t)*x by ring, mul_pow]
    ring
  simp_rw [e, integral_const_mul] at h
  rw [← h, pow_succ]
  unfold moment
  ring

private theorem majorize (j : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ‖profile j s t x‖ ≤ base j x := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  change 0 < x at hx
  unfold profile base
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))))

private theorem integrable_base (j : ℕ) : IntegrableOn (base j) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gamma]
  positivity

private theorem scaled_limit (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℝ => s^(j+1) * moment j s t) atTop
      (𝓝 ((j.factorial : ℝ) / 2^(j+1))) := by
  rw [← gamma]
  have h : Tendsto (fun s : ℝ => ∫ x in Ioi (0:ℝ), profile j s t x)
      atTop (𝓝 (∫ x in Ioi (0:ℝ), base j x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (base j)
    · exact Eventually.of_forall fun s => by unfold profile base; fun_prop
    · exact (eventually_gt_atTop 0).mono fun _ hs => majorize j hs ht
    · exact integrable_base j
    · refine Eventually.of_forall fun x => ?_
      have hx : Tendsto (fun s : ℝ => x/s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      unfold profile
      simpa using ((((hx.pow 2).neg.sub (hx.const_mul (2*t))).rexp).const_mul (base j x))
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hs => (scale j hs t).symm)

theorem moment_limit (j : ℕ) :
    Tendsto (fun s : ℝ => s^(j+1) * moment j s 0) atTop
      (𝓝 ((j.factorial : ℝ) / 2^(j+1))) :=
  scaled_limit j le_rfl

private theorem tangents (j : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    2 * profile (j+1) s 1 x ≤ s * (profile j s 0 x - profile j s 1 x) ∧
    s * (profile j s 0 x - profile j s 1 x) ≤ 2 * profile (j+1) s 0 x := by
  have pos (t : ℝ) : 0 ≤ profile j s t x := by unfold profile base; positivity
  have inc (t : ℝ) : profile (j+1) s t x = x * profile j s t x := by
    unfold profile base
    rw [pow_succ]
    ring
  have e (a b : ℝ) : profile j s a x * exp (2*(a-b)*(x/s)) = profile j s b x := by
    unfold profile
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have bound (a b : ℝ) := mul_le_mul_of_nonneg_left
    (add_one_le_exp (2*(a-b)*(x/s))) (pos a)
  have lo := bound 1 0
  have hi := bound 0 1
  rw [e] at lo hi
  field_simp at lo hi
  rw [inc, inc]
  constructor <;> linarith

private theorem sandwich (j : ℕ) {s : ℝ} (hs : 0 < s) :
    2 * (s^(j+2) * moment (j+1) s 1) ≤ s^(j+2) * (moment j s 0 - moment j s 1) ∧
    s^(j+2) * (moment j s 0 - moment j s 1) ≤ 2 * (s^(j+2) * moment (j+1) s 0) := by
  have hi (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : IntegrableOn (profile k s t) (Ioi 0) :=
    (integrable_base k).mono' (by unfold profile base; fun_prop) (majorize k hs ht)
  have e : s^(j+2) * (moment j s 0 - moment j s 1) =
      s * (s^(j+1) * moment j s 0 - s^(j+1) * moment j s 1) := by ring
  rw [e, scale (j+1) hs 1, scale (j+1) hs 0, scale j hs 0, scale j hs 1,
    ← integral_sub (hi j 0 le_rfl) (hi j 1 zero_le_one),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hd := ((hi j 0 le_rfl).sub (hi j 1 zero_le_one)).const_mul s
  constructor
  · apply integral_mono_ae ((hi (j+1) 1 zero_le_one).const_mul 2) hd
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (tangents j hs hx).1
  · apply integral_mono_ae hd ((hi (j+1) 0 le_rfl).const_mul 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (tangents j hs hx).2

theorem difference_limit (j : ℕ) :
    Tendsto (fun s : ℝ => s^(j+2) * (moment j s 0 - moment j s 1)) atTop
      (𝓝 (((j+1).factorial : ℝ) / 2^(j+1))) := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun s : ℝ => 2 * (s^(j+2) * moment (j+1) s t)) atTop
        (𝓝 (((j+1).factorial : ℝ) / 2^(j+1))) := by
    have H := (scaled_limit (j+1) ht).const_mul 2
    rw [show 2 * (((j+1).factorial : ℝ) / 2^(j+1+1)) =
      ((j+1).factorial : ℝ) / 2^(j+1) by rw [pow_succ _ (j+1)]; ring] at H
    exact H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h 1 zero_le_one) (h 0 le_rfl)
    ((eventually_gt_atTop 0).mono fun _ hs => (sandwich j hs).1)
    ((eventually_gt_atTop 0).mono fun _ hs => (sandwich j hs).2)

end YMMassGap.DetectorMassless
