module

public import ym_mass_gap.quantum_rigidity.detector_radial
public import ym_mass_gap.quantum_rigidity.detector_massless
public import ym_mass_gap.quantum_rigidity.detector_massive
public import Mathlib.Tactic.FieldSimp

/-!
The equal-width two-particle trial in detector-coupling.md. The powers
a,b count copies of the predictor and trial. t adds the energy filter.
The constant exp(-4m) in the subtracted term restores the pair threshold
removed from both single-particle energies.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter
open scoped Topology
namespace YMMassGap.DetectorPair
open DetectorRadial

def profile (m s a b t x : ℝ) :=
  -(x^2) - (a*s+t)*(√(m^2+x^2)-m) - b*s*x^2/(2*m)

def raw (m s a b t : ℝ) := pair (profile m s a b t)

def form (m s a b : ℝ) :=
  raw m s a b 0 - exp (-4*m) * raw m s a b 2

def loss (m s : ℝ) := form m s 2 0 / raw m s 2 0 0

def gain (m s : ℝ) :=
  form m s 1 1 ^ 2 / (raw m s 2 0 0 * form m s 0 2)

/-- The subtracted term in the radial form gives exactly the detector loss
weight times the predictor and trial powers in the paper. -/
theorem integrand {m : ℝ} (hm : 0 < m) (s p k z : ℝ) (a b : ℕ) :
    let E := √(m^2+p^2) + √(m^2+k^2)
    exp (profile m s a b 0 p + profile m s a b 0 k) -
      exp (-4*m) * exp (profile m s a b 2 p + profile m s a b 2 k) =
    exp (-(p^2)-k^2) * exp (-s*(E-2*m)) ^ a *
      DetectorAngles.trial s (1/(4*m)) (1/(4*m)) p k z ^ b * (1-exp (-2*E)) := by
  dsimp only
  rw [DetectorAngles.matched, mul_sub, mul_one]
  simp only [← exp_add, ← exp_natCast_mul]
  unfold profile
  congr 2 <;> field_simp <;> ring

theorem product {m s a b t : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    raw m s a b t = 4 * moment 4 (profile m s a b t) * moment 2 (profile m s a b t) := by
  apply factor (by unfold profile; fun_prop)
  intro x _
  have h : 0 ≤ √(m^2+x^2)-m := sub_nonneg.mpr (by
    exact (Real.sqrt_sq hm).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg x)))
    )
  unfold profile
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

def light (s t x : ℝ) := -(x^2) - 2*(s+t)*x

theorem light_product {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    raw 0 s 2 0 (2*t) = 4 * moment 4 (light s t) * moment 2 (light s t) := by
  rw [product le_rfl hs (by norm_num) le_rfl (by positivity)]
  have he (j : ℕ) : moment j (profile 0 s 2 0 (2*t)) = moment j (light s t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    have e : profile 0 s 2 0 (2*t) x = light s t x := by
      simp only [profile, light, zero_pow (by decide : 2 ≠ 0), zero_add,
        Real.sqrt_sq hx.le, sub_zero, zero_mul, zero_div]
      ring
    simp only [e]
  rw [he, he]

theorem light_limit :
    Tendsto (fun s : ℝ => s * loss 0 s) atTop (𝓝 8) := by
  have a := DetectorMassless.moment_limit 4
  have b := DetectorMassless.moment_limit 2
  have c := DetectorMassless.difference_limit 4
  have d := DetectorMassless.difference_limit 2
  norm_num [Nat.factorial] at a b c d
  have e := (c.mul b).add ((a.sub (c.mul tendsto_inv_atTop_zero)).mul d)
  have f := e.div (a.mul b) (by norm_num)
  norm_num at f
  apply f.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have h₀ := light_product hs.le (t := 0) le_rfl
  have h₁ := light_product hs.le (t := 1) zero_le_one
  rw [mul_zero] at h₀
  rw [mul_one] at h₁
  simp only [Pi.div_apply, loss, form, h₀, h₁, mul_zero, exp_zero, one_mul]
  unfold moment light DetectorMassless.moment
  rw [← mul_div_assoc]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

def scale (m : ℝ) := 4 * DetectorMassive.constant 4 m * DetectorMassive.constant 2 m

theorem raw_limit {m a b t : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hab : a+b = 2) :
    Tendsto (fun s : ℝ => (√s)^8 * raw m s a b t) atTop (𝓝 (scale m)) := by
  have h := DetectorMassive.moment_limit 4 hm ha hb ht hab
  have k := DetectorMassive.moment_limit 2 hm ha hb ht hab
  apply ((h.const_mul 4).mul k).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [product hm.le hs.le ha hb ht]
  unfold DetectorMassive.moment moment profile
  ring

theorem form_limit {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 2) :
    Tendsto (fun s : ℝ => (√s)^8 * form m s a b) atTop
      (𝓝 ((1-exp (-4*m))*scale m)) := by
  have h := raw_limit hm ha hb (t := 0) le_rfl hab
  have k := raw_limit hm ha hb (t := 2) (by norm_num) hab
  rw [sub_mul, one_mul]
  apply (h.sub (k.const_mul (exp (-4*m)))).congr'
  filter_upwards with s
  unfold form
  ring

theorem massive {m : ℝ} (hm : 0 < m) :
    Tendsto (loss m) atTop (𝓝 (1-exp (-4*m))) ∧
    Tendsto (gain m) atTop (𝓝 (1-exp (-4*m))) := by
  have hp : 0 < scale m :=
    mul_pos (mul_pos (by norm_num) (DetectorMassive.constant_pos 4 hm))
      (DetectorMassive.constant_pos 2 hm)
  have he : 0 < 1-exp (-4*m) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h := raw_limit hm (a := 2) (b := 0) (t := 0) (by norm_num) le_rfl le_rfl (by norm_num)
  have f := form_limit hm (a := 2) (b := 0) (by norm_num) le_rfl (by norm_num)
  have g := form_limit hm (a := 1) (b := 1) zero_le_one zero_le_one (by norm_num)
  have v := form_limit hm (a := 0) (b := 2) le_rfl (by norm_num) (by norm_num)
  constructor
  · have l := f.div h hp.ne'
    rw [mul_div_cancel_right₀ _ hp.ne'] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Pi.div_apply, loss]
    rw [mul_div_mul_left _ _ (by positivity : (√s)^8 ≠ 0)]
  · have l := (g.pow 2).div (h.mul v) (by positivity)
    rw [show ((1-exp (-4*m))*scale m)^2 / (scale m * ((1-exp (-4*m))*scale m)) =
        1-exp (-4*m) by field_simp] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Pi.div_apply, gain, mul_pow]
    rw [mul_mul_mul_comm ((√s)^8) (raw m s 2 0 0), ← sq,
      mul_div_mul_left _ _ (by positivity : ((√s)^8)^2 ≠ 0)]

end YMMassGap.DetectorPair
