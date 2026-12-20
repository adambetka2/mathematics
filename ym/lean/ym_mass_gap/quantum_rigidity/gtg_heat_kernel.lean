module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# A lattice cutoff effect in continuous Wilson-flowed GTG

The one-dimensional angular integral with x = 4s determines the
complementary-plane Gaussian commutator on the four-dimensional lattice.

* `angular_identity` and `start` are angular integration by parts.
* `angular_surplus` and `heat_doubling` give a signed quantitative
  inequality over all x ≥ 1, with no Bessel asymptotic assumption.
* `raw_doubling_fails` transfers this sign to two measurements with
  controlled relative errors.

The probability comparison for the interacting Wilson law is a paper
argument in `ym/notes/quantum-rigidity/gtg-dynamical-wilson-flow.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real MeasureTheory Filter Set
open scoped Topology
namespace YMMassGap.QuantumRigidity.GTGHeat

/-! ## Differentiating the angular integral -/

def symbol (θ : ℝ) : ℝ := 1 - cos θ

theorem symbol_nonneg (θ : ℝ) : 0 ≤ symbol θ := sub_nonneg.mpr (cos_le_one _)

def angular (n : ℕ) (x θ : ℝ) : ℝ :=
  (symbol θ)^n * exp (-x * symbol θ)

def moment (n : ℕ) (x : ℝ) := ∫ θ in (0:ℝ)..π, angular n x θ

theorem cangular (n : ℕ) (x : ℝ) : Continuous (angular n x) := by
  unfold angular symbol
  fun_prop

theorem integral_angular (n : ℕ) (x : ℝ) :
    IntervalIntegrable (angular n x) volume 0 π :=
  (cangular n x).intervalIntegrable _ _

theorem moment_nonneg (n : ℕ) (x : ℝ) : 0 ≤ moment n x := by
  apply intervalIntegral.integral_nonneg pi_pos.le
  intro t _
  exact mul_nonneg (pow_nonneg (symbol_nonneg t) _) (exp_pos _).le

theorem dangular (n : ℕ) (x θ : ℝ) :
    HasDerivAt (fun z => angular n z θ) (-angular (n+1) x θ) x := by
  unfold angular
  convert (((hasDerivAt_id' x).neg.mul_const (symbol θ)).exp.const_mul ((symbol θ)^n)) using 1
  simp only [Pi.neg_apply]
  ring

theorem dmoment (n : ℕ) (x : ℝ) :
    HasDerivAt (moment n) (-moment (n+1) x) x := by
  have hh : HasDerivAt (moment n) (∫ θ in (0:ℝ)..π, -angular (n+1) x θ) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := angular n) (F' := fun z θ => -angular (n+1) z θ)
      (bound := angular (n+1) (x-1))
      (lt_mem_nhds (show x-1 < x by linarith)) ?_ (integral_angular _ _)
      ?_ ?_ (integral_angular _ _) ?_).2
    · exact Eventually.of_forall (fun t => (cangular _ t).aestronglyMeasurable)
    · exact (cangular _ _).neg.aestronglyMeasurable
    · filter_upwards with θ
      intro _ z hz
      have hh := symbol_nonneg θ
      have h : 0 ≤ angular (n+1) z θ :=
        mul_nonneg (pow_nonneg hh _) (exp_pos _).le
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt (show x-1 < z from hz))) hh))
        (pow_nonneg hh _)
    · exact Eventually.of_forall (fun θ _ z _ => dangular n z θ)
  rwa [intervalIntegral.integral_neg] at hh

/-! ## Integration by parts -/

theorem decompose (x θ : ℝ) :
    HasDerivAt (fun z => sin z * exp (-x * symbol z))
      (angular 0 x θ - (1+2*x)*angular 1 x θ + x*angular 2 x θ) θ := by
  have hd : HasDerivAt symbol (sin θ) θ := by
    unfold symbol
    simpa only [neg_neg] using ((hasDerivAt_cos θ).const_sub 1)
  convert (hasDerivAt_sin θ).mul ((hd.const_mul (-x)).exp) using 1
  unfold angular symbol
  linear_combination x*exp (-x*(1-cos θ)) * (sin_sq_add_cos_sq θ)

theorem angular_identity (x : ℝ) :
    moment 0 x - (1+2*x)*moment 1 x + x*moment 2 x = 0 := by
  have h1 := (integral_angular 1 x).const_mul (1+2*x)
  have h2 := (integral_angular 2 x).const_mul x
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => sin z * exp (-x * symbol z))
    (f' := fun θ => angular 0 x θ - (1+2*x)*angular 1 x θ + x*angular 2 x θ)
    (fun θ _ => decompose x θ)
    (((integral_angular 0 x).sub h1).add h2)
  rw [intervalIntegral.integral_add ((integral_angular 0 x).sub h1) h2,
    intervalIntegral.integral_sub (integral_angular 0 x) h1,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  simpa [moment] using ht

theorem at_zero : moment 0 0 = π ∧ moment 1 0 = π := by
  have h : moment 0 0 = π := by simp [moment, angular,intervalIntegral.integral_const]
  exact ⟨h,by linarith [angular_identity 0]⟩

theorem moment_lower (x : ℝ) : π * exp (-x) ≤ moment 0 x := by
  have hi : IntervalIntegrable (fun θ => x * cos θ + 1) volume 0 π :=
    (show Continuous (fun θ => x * cos θ + 1) by fun_prop).intervalIntegrable _ _
  have hlo : (∫ θ in (0:ℝ)..π, exp (-x) * (x * cos θ + 1)) ≤ moment 0 x := by
    apply intervalIntegral.integral_mono_on pi_pos.le (hi.const_mul _) (integral_angular _ _)
    intro θ _
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp (x*cos θ)) (exp_pos _).le)
    unfold angular symbol
    rw [pow_zero, one_mul, ← exp_add]
    exact le_of_eq (by congr 1;ring)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((continuous_cos.intervalIntegrable _ _).const_mul x)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_cos] at hlo
  simpa [intervalIntegral.integral_const,mul_comm] using hlo

theorem moment_pos (x : ℝ) : 0 < moment 0 x :=
  lt_of_lt_of_le (mul_pos pi_pos (exp_pos _)) (moment_lower x)

/-! ## Initial inequality at one -/

def fourth (θ : ℝ) :=
  (sin θ ^ 2 - 1/2)^2 / 3 * exp (-1 * symbol θ)

def primitive (θ : ℝ) :=
  (sin θ * cos θ + sin θ ^ 3 / 3 - 7/3 * sin θ) * exp (-1 * symbol θ)

theorem primitive_deriv (θ : ℝ) :
    HasDerivAt primitive (7/3*angular 1 1 θ - 5/4*angular 0 1 θ - fourth θ) θ := by
  have hd : HasDerivAt symbol (sin θ) θ := by
    unfold symbol
    simpa only [neg_neg] using ((hasDerivAt_cos θ).const_sub 1)
  have h := hasDerivAt_sin θ
  have h' := (h.mul (hasDerivAt_cos θ)).add ((h.pow 3).div_const 3)
  convert (h'.sub (h.const_mul (7/3))).mul ((hd.const_mul (-1)).exp) using 1
  · ext y
    simp [primitive]
  norm_num [angular, fourth, symbol, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  linear_combination -exp (cos θ-1) * (sin_sq_add_cos_sq θ)

theorem start : 15 * moment 0 1 ≤ 28 * moment 1 1 := by
  have hi : IntervalIntegrable fourth volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold fourth symbol
    fun_prop
  have h1 := (integral_angular 1 1).const_mul (7/3)
  have h0 := (integral_angular 0 1).const_mul (5/4)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive)
    (f' := fun θ => 7/3 * angular 1 1 θ - 5/4 * angular 0 1 θ - fourth θ)
    (fun θ _ => primitive_deriv θ)
    ((h1.sub h0).sub hi)
  have hn : 0 ≤ ∫ θ in (0:ℝ)..π, fourth θ := by
    apply intervalIntegral.integral_nonneg pi_pos.le
    intro θ _
    unfold fourth
    positivity
  rw [intervalIntegral.integral_sub (h1.sub h0) hi,intervalIntegral.integral_sub h1 h0,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  simp [primitive] at ht
  unfold moment
  linarith

/-! ## Preservation of an angular inequality -/

def barrier (x : ℝ) :=
  exp (2*x) * ((x-1/16) * moment 1 x - moment 0 x/2)

theorem barrier_deriv (x : ℝ) :
    HasDerivAt barrier (exp (2*x) * (6*moment 1 x + moment 2 x)/16) x := by
  have he := ((hasDerivAt_id' x).const_mul 2).exp
  have hj := ((hasDerivAt_id' x).sub_const (1/16)).mul (dmoment 1 x)
  convert he.mul (hj.sub ((dmoment 0 x).div_const 2)) using 1
  · ext y
    simp [barrier]
  norm_num [Pi.mul_apply,Pi.sub_apply]
  linear_combination exp (2*x) * (angular_identity x)

theorem barrier_mono : Monotone barrier := by
  apply monotone_of_deriv_nonneg (fun t => (barrier_deriv t).differentiableAt)
  intro x
  rw [(barrier_deriv x).deriv]
  have h1 := moment_nonneg 1 x
  have h2 := moment_nonneg 2 x
  positivity

theorem angular_surplus {x : ℝ} (hx : 1 ≤ x) :
    (32*x+1)*moment 0 x ≤ 64*x^2*moment 1 x := by
  have hi : 0 ≤ barrier 1 := by
    apply mul_nonneg (exp_pos _).le
    linarith [start,moment_nonneg 1 1]
  have hv := nonneg_of_mul_nonneg_right (hi.trans (barrier_mono hx)) (exp_pos _)
  have he : moment 0 x ≤ 2*x*moment 1 x := by
    linarith [moment_nonneg 1 x]
  linarith only [moment_nonneg 0 x,he,mul_nonneg (by linarith : 0 ≤ x) hv]

/-! ## Radius doubling -/

/-- For x=4s this is proportional to the squared Wilson heat
factor v(s)^2. The omitted divisor is 1024π⁸. -/
def heat (x : ℝ) : ℝ := x^4*(moment 0 x)^8

def rate (x : ℝ) : ℝ :=
  4*x^3*(moment 0 x)^7*(moment 0 x - 2*x*moment 1 x)

theorem heat_pos {x : ℝ} (hx : 0 < x) : 0 < heat x :=
  mul_pos (pow_pos hx _) (pow_pos (moment_pos x) _)

theorem heat_deriv (x : ℝ) : HasDerivAt heat (rate x) x := by
  convert ((hasDerivAt_id' x).pow 4).mul ((dmoment 0 x).pow 8) using 1
  · ext y
    simp [heat]
  norm_num [rate,Pi.pow_apply]
  ring

theorem heat_slope {x : ℝ} (hx : 1 ≤ x) : 8*x^2 * rate x ≤ - heat x := by
  have ht := mul_le_mul_of_nonneg_left (angular_surplus hx)
    (mul_nonneg (pow_nonneg (show 0 ≤ x by linarith) 4)
      (pow_nonneg (moment_pos x).le 7))
  unfold rate heat
  linarith only [ht]

theorem heat_decreasing : AntitoneOn heat (Ici 1) := by
  have hd : Differentiable ℝ heat := fun x => (heat_deriv x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn ?_
  intro x hx
  have hx' : 1 ≤ x := interior_subset hx
  have hv : 0 < x := by linarith
  rw [(heat_deriv x).deriv]
  apply le_of_mul_le_mul_left _ (show 0 < 2*x^2 by positivity)
  linarith [heat_slope hx',heat_pos hv]

theorem heat_doubling {x : ℝ} (hx : 1 ≤ x) :
    3*heat (4*x) ≤ 128*x*(heat x - heat (4*x)) := by
  have hx' : 0 < x := by linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope heat rate
    (show x < 4*x by linarith)
    (show Continuous heat from continuous_iff_continuousAt.mpr
      (fun a => (heat_deriv a).continuousAt)).continuousOn (fun a _ => heat_deriv a)
  have hl := hx.trans hz.1.le
  have hpos : 0 < z := by linarith
  have hz' : z^2 ≤ (4*x)^2 := pow_le_pow_left₀ hpos.le hz.2.le 2
  have hdec : heat (4*x) ≤ heat z :=
    heat_decreasing hl (le_trans hl hz.2.le) hz.2.le
  have hr : rate z ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*z^2 by positivity)
    linarith [heat_slope hl,heat_pos hpos]
  rw [eq_div_iff (by linarith : 4*x-x ≠ 0)] at he
  have hw := mul_le_mul_of_nonpos_right hz' hr
  linarith only [hw,heat_slope hl,hdec,congrArg (fun y => 128*x*y) he]

/-- A relative error of this size on each reading cannot reverse the sign. -/
theorem robust_sign {x r A B : ℝ} (hx : 1 ≤ x) (hr : 0 < r)
    (ha : (1-1/(400*x))*r*heat x ≤ A)
    (hb : B ≤ (1+1/(400*x))*r*heat (4*x)) :
    B < A := by
  apply lt_of_le_of_lt hb
  apply lt_of_lt_of_le _ ha
  have ht : 0 < x := by linarith
  have hp := heat_pos (show 0 < 4*x by positivity)
  suffices hh : (1+1/(400*x))*heat (4*x) < (1-1/(400*x))*heat x by
    linarith only [mul_lt_mul_of_pos_left hh hr]
  have hw : heat (4*x) ≤ heat x :=
    heat_decreasing hx (by show (1:ℝ) ≤ 4*x;linarith) (by linarith)
  field_simp
  rw [mul_comm x 4]
  nlinarith only [heat_doubling hx,hp,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hw)]

/-! ## Transfer to the normalized readings -/

def variance (s : ℝ) : ℝ := s^2/2*(moment 0 (4*s)/π)^4

theorem heat_eq (s : ℝ) :
    heat (4*s) = 1024*π^8*(variance s)^2 := by
  unfold heat variance
  field_simp
  ring

theorem color_ratio {d c s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    (d*c/2*(variance s)^2)/(d/2*variance s)^2 = 2*c/d := by
  have hv : 0 < variance s := by
    unfold variance
    have := moment_pos (4*s)
    positivity
  field_simp

/-- A raw scaled commutator with these error bars violates the descent
condition whenever that step is required. The Wilson error estimate
which gives the two bounds is an analytic input to this theorem. -/
theorem raw_doubling_fails {s r A B γ : ℝ} (hs : 1/4 ≤ s) (hr : 0 < r)
    (ha : (1-1/(1600*s))*r*(variance s)^2 ≤ A)
    (hb : B ≤ (1+1/(1600*s))*r*(variance (4*s))^2)
    (hp : 0 < B) (hg : 0 ≤ γ) :
    B < A ∧ ¬ 1 / √B ≤ 1 / √A - γ := by
  have hd : 0 < 1024*π^8 := by positivity
  have he : B < A := by
    apply robust_sign (x:=4*s) (r:=r/(1024*π^8)) (by linarith) (by positivity)
    · rw [heat_eq]
      refine le_trans (le_of_eq ?_) ha
      field_simp
      ring
    · rw [heat_eq]
      refine le_trans hb (le_of_eq ?_)
      field_simp
      ring
  have hi := one_div_lt_one_div_of_lt (sqrt_pos_of_pos hp) (sqrt_lt_sqrt hp.le he)
  exact ⟨he,by linarith⟩

end YMMassGap.QuantumRigidity.GTGHeat
