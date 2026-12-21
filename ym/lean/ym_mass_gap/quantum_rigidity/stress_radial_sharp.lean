module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unformalized equations and sharpness control for `docs/ym/wightman/stress-radial.md`

Formalizes:
1. The exact angular weights `w(r) = 1 - sin r / r` and `b(r) = 1 - cos r - w(r)`:
   strict positivity `w(r) > 0` for `r > 0`, the derivative identity `r w'(r) = b(r)`,
   and the sharp uniform ratio bounds `-1 ≤ b(r) / w(r) ≤ 2` for all `r > 0`
   together with `b(r) / w(r) → 2` as `r → 0⁺`.
2. Rearrangement of radial boost identity (1) into the invariant-mass decomposition
   `-d'(t) / d(t) = ⟨s / E⟩_t + (1 / t) ⟨6 + s / E² + b / w⟩_t`.
3. The finite pin-loss difference bound
   `‖F - G‖² ≥ ‖H - G‖² + (1 - ((n+3)/(n+5))⁸ - δ) B_n`.
4. The exact massless sharpness control integral
   `∫_{0}^∞ exp(-t r) r⁵ w(r) dr = 120 / t⁶ - Im (24 / (t - i)⁵)`
   and its exact asymptotic `t⁸ ∫_{0}^∞ exp(-t r) r⁵ w(r) dr → 840` as `t → ∞`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Real Filter Set
open scoped Topology
namespace YMMassGap.StressRadialSharp

/-! ## Section 1: Angular weight `w(r)` and uniform bounds on `b(r) / w(r)` -/

def w (r : ℝ) : ℝ := if r = 0 then 0 else 1 - Real.sin r / r

def b (r : ℝ) : ℝ := 1 - Real.cos r - w r

theorem w_of_ne_zero {r : ℝ} (hr : r ≠ 0) : w r = 1 - Real.sin r / r := by
  simp [w, hr]

theorem w_pos {r : ℝ} (hr : 0 < r) : 0 < w r := by
  rw [w_of_ne_zero hr.ne']
  have hsin : Real.sin r < r := Real.sin_lt hr
  have hdiv : Real.sin r / r < 1 := (div_lt_one hr).mpr hsin
  linarith

theorem hasDerivAt_w {r : ℝ} (hr : r ≠ 0) : HasDerivAt w (b r / r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.sin x / x) (b r / r) r := by
    refine (((Real.hasDerivAt_sin r).div (hasDerivAt_id r) hr).const_sub 1).congr_deriv ?_
    rw [b, w_of_ne_zero hr]
    simp only [id_eq]
    field_simp [hr]
    ring
  have heq : w =ᶠ[𝓝 r] fun x => 1 - Real.sin x / x := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    exact w_of_ne_zero hx
  exact h1.congr_of_eventuallyEq heq

/-- Auxiliary monotonicity: `r (2 + cos r) ≥ 3 sin r` for all `r ≥ 0`. -/
theorem aux_three_sin_le {r : ℝ} (hr : 0 ≤ r) : 3 * Real.sin r ≤ r * (2 + Real.cos r) := by
  by_cases hbig : 3 ≤ r
  · have hcos : -1 ≤ Real.cos r := Real.neg_one_le_cos r
    have hsin : Real.sin r ≤ 1 := Real.sin_le_one r
    nlinarith
  · push Not at hbig
    -- On `[0, 3] ⊂ [0, 2π]`, `g(x) = x (2 + cos x) - 3 sin x` satisfies
    -- `g'(x) = 2 (1 - cos x) - x sin x = 4 sin(x/2) (sin(x/2) - (x/2) cos(x/2)) ≥ 0`.
    let g : ℝ → ℝ := fun x => x * (2 + Real.cos x) - 3 * Real.sin x
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (2 * (1 - Real.cos x) - x * Real.sin x) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 2 + Real.cos t) (-Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_add 2
      have h2 := (hasDerivAt_id x).mul h1
      have h3 := (Real.hasDerivAt_sin x).const_mul 3
      exact (h2.sub h3).congr_deriv (by simp only [id_eq]; ring)
    -- Helper: `h(u) = sin u - u cos u ≥ 0` on `[0, π]` since `h'(u) = u sin u ≥ 0`.
    have hsin_sub : ∀ u ∈ Icc (0 : ℝ) Real.pi, 0 ≤ Real.sin u - u * Real.cos u := by
      intro u hu
      let h : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
      have hh0 : h 0 = 0 := by simp [h]
      have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * Real.sin t) t := fun t =>
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
          (by simp only [id_eq]; ring)
      have hmono : MonotoneOn h (Icc 0 Real.pi) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
          (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hh_deriv t).deriv]
            have ht0 : 0 ≤ t := (interior_subset ht).1
            have htpi : t ≤ Real.pi := (interior_subset ht).2
            exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi))
      simpa [h, hh0] using hmono ⟨le_refl 0, Real.pi_pos.le⟩ hu hu.1
    have hg_mono : MonotoneOn g (Icc 0 (2 * Real.pi)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * Real.pi))
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hg_deriv x).deriv]
          have hx0 : 0 ≤ x := (interior_subset hx).1
          have hx2 : x ≤ 2 * Real.pi := (interior_subset hx).2
          have hu : x / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
          have h1 : 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := by
            have := Real.cos_two_mul' (x / 2)
            rw [show 2 * (x / 2) = x by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
          have h2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
            simpa [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x / 2)
          have hfac : 2 * (1 - Real.cos x) - x * Real.sin x =
              4 * Real.sin (x / 2) * (Real.sin (x / 2) - (x / 2) * Real.cos (x / 2)) := by
            rw [h1, h2]; ring
          rw [hfac]
          exact mul_nonneg (mul_nonneg (by norm_num)
            (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)) (hsin_sub (x / 2) hu))
    have hr_in : r ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hr, by linarith [Real.pi_gt_three]⟩
    have h0_in : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_refl 0, by positivity⟩
    have hge := hg_mono h0_in hr_in hr
    dsimp [g] at hge
    linarith [hg0]

/-- Sharp uniform bounds `-1 ≤ b(r) / w(r) ≤ 2` for every `r > 0`
(`docs/ym/wightman/stress-radial.md`). -/
theorem b_div_w_bounds {r : ℝ} (hr : 0 < r) :
    -1 ≤ b r / w r ∧ b r / w r ≤ 2 := by
  have hw : 0 < w r := w_pos hr
  constructor
  · rw [le_div_iff₀ hw]
    have hcos : Real.cos r ≤ 1 := Real.cos_le_one r
    dsimp [b]
    linarith
  · rw [div_le_iff₀ hw]
    rw [b, w_of_ne_zero hr.ne']
    have haux := aux_three_sin_le hr.le
    have hdiv : 3 * (Real.sin r / r) ≤ 2 + Real.cos r := by
      rw [show 3 * (Real.sin r / r) = (3 * Real.sin r) / r by ring, div_le_iff₀ hr]
      linarith
    linarith

/-- Small-momentum limit `b(r) / w(r) → 2` as `r → 0⁺` (`docs/ym/wightman/stress-radial.md`). -/
theorem b_div_w_tendsto_zero : Tendsto (fun r : ℝ => b r / w r) (𝓝[>] 0) (𝓝 2) := by
  have hsin_ge_all : ∀ x ≥ (0 : ℝ), x - x ^ 3 / 6 ≤ Real.sin x := by
    have hcos_ge : ∀ t ≥ (0 : ℝ), 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
      let f2 : ℝ → ℝ := fun x => Real.cos x - 1 + x ^ 2 / 2
      have hf2_d : ∀ x, HasDerivAt f2 (x - Real.sin x) x := fun x =>
        (((Real.hasDerivAt_cos x).sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
          (by ring)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf2_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf2_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf2_d x).deriv]
          exact sub_nonneg.mpr (Real.sin_le (interior_subset hx)))
      have hle := hmono (mem_Ici.mpr (le_refl 0)) ht ht
      simp only [f2, Real.cos_zero] at hle
      linarith
    intro x hx
    let f3 : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
    have hf3_d : ∀ t, HasDerivAt f3 (Real.cos t - 1 + t ^ 2 / 2) t := fun t =>
      (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf3_d t).continuousAt.continuousWithinAt)
      (fun t _ => (hf3_d t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hf3_d t).deriv]; linarith [hcos_ge t (interior_subset ht)])
    have hle := hmono (mem_Ici.mpr (le_refl 0)) hx hx
    simp only [f3, Real.sin_zero] at hle
    linarith
  have hlo : Tendsto (fun r : ℝ => (2 : ℝ) - r) (𝓝[>] 0) (𝓝 2) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · have hmem : Ioo (0 : ℝ) 3 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with r hr
    have hr0 : 0 < r := hr.1
    have hr3 : r ≤ 3 := hr.2.le
    have hw : 0 < w r := w_pos hr0
    rw [le_div_iff₀ hw]
    have hw_le : w r ≤ r ^ 2 / 6 := by
      rw [w_of_ne_zero hr0.ne']
      have hsin_ge := hsin_ge_all r hr0.le
      have hdiv : 1 - r ^ 2 / 6 ≤ Real.sin r / r := by
        rw [le_div_iff₀ hr0]; linarith
      linarith
    have hcos_le : r ^ 2 / 2 - r ^ 4 / 24 ≤ 1 - Real.cos r := by
      have hu0 : 0 ≤ r / 2 := by linarith
      have hsin_u := hsin_ge_all (r / 2) hu0
      have hr2 : r ^ 2 ≤ 9 := by nlinarith
      have hcube : (r / 2) ^ 3 / 6 = r * r ^ 2 / 48 := by ring
      have hnn : 0 ≤ r / 2 - (r / 2) ^ 3 / 6 := by nlinarith [hr0, hr2, hcube]
      have hsq := pow_le_pow_left₀ hnn hsin_u 2
      have h1cos : 1 - Real.cos r = 2 * (Real.sin (r / 2)) ^ 2 := by
        have := Real.cos_two_mul' (r / 2)
        rw [show 2 * (r / 2) = r by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (r / 2)]
      rw [h1cos]
      nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    dsimp [b]
    have h4r : 0 ≤ 4 - r := by linarith
    have hrem : 0 ≤ r ^ 3 * (4 - r) / 24 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hw_le (by linarith : 0 ≤ 3 - r)]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (b_div_w_bounds hr).2

/-! ## Section 2: Invariant-mass rearrangement of radial identity (1) & pin-loss bound -/

/-- Exact rearrangement of radial boost identity (1) in `docs/ym/wightman/stress-radial.md`:
from `∫ e^{-tE} [((t r²/E + r²/E² - 7) w - b)] dμ = 0` with `s = E² - r²`,
`-d'(t) / d(t) = ⟨s / E⟩_t + (1 / t) ⟨6 + s / E² + b / w⟩_t`. -/
theorem radial_rearrangement {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {t d d' : ℝ} (ht : 0 < t) (hd : 0 < d)
    (E r W B : X → ℝ)
    (hE : ∀ᵐ q ∂μ, 0 < E q)
    (hW : ∀ᵐ q ∂μ, W q ≠ 0)
    (h1 : Integrable (fun q => exp (-t * E q) * E q * W q) μ)
    (h2 : Integrable (fun q => exp (-t * E q) * W q * ((E q ^ 2 - r q ^ 2) / E q)) μ)
    (h3 : Integrable (fun q => exp (-t * E q) * W q *
        (6 + (E q ^ 2 - r q ^ 2) / E q ^ 2 + B q / W q)) μ)
    (hd'_eq : -d' = ∫ q, exp (-t * E q) * E q * W q ∂μ)
    (hboost : ∫ q, exp (-t * E q) *
        ((t * (r q ^ 2 / E q) + r q ^ 2 / E q ^ 2 - 7) * W q - B q) ∂μ = 0) :
    -d' / d =
      (∫ q, exp (-t * E q) * W q * ((E q ^ 2 - r q ^ 2) / E q) ∂μ) / d +
      (1 / t) * ((∫ q, exp (-t * E q) * W q *
        (6 + (E q ^ 2 - r q ^ 2) / E q ^ 2 + B q / W q) ∂μ) / d) := by
  have hpw : ∀ᵐ q ∂μ,
      exp (-t * E q) * ((t * (r q ^ 2 / E q) + r q ^ 2 / E q ^ 2 - 7) * W q - B q) =
      t * (exp (-t * E q) * E q * W q) -
        t * (exp (-t * E q) * W q * ((E q ^ 2 - r q ^ 2) / E q)) -
        exp (-t * E q) * W q * (6 + (E q ^ 2 - r q ^ 2) / E q ^ 2 + B q / W q) := by
    filter_upwards [hE, hW] with q hEq hWq
    have hE0 : E q ≠ 0 := hEq.ne'
    field_simp [hE0, hWq]
    ring
  have hsub1 : Integrable
      (fun q => t * (exp (-t * E q) * E q * W q) -
        t * (exp (-t * E q) * W q * ((E q ^ 2 - r q ^ 2) / E q))) μ :=
    (h1.const_mul t).sub (h2.const_mul t)
  rw [integral_congr_ae hpw, integral_sub hsub1 h3,
    integral_sub (h1.const_mul t) (h2.const_mul t),
    integral_const_mul, integral_const_mul] at hboost
  rw [hd'_eq]
  set I1 := ∫ q, exp (-t * E q) * E q * W q ∂μ
  set I2 := ∫ q, exp (-t * E q) * W q * ((E q ^ 2 - r q ^ 2) / E q) ∂μ
  set I3 := ∫ q, exp (-t * E q) * W q * (6 + (E q ^ 2 - r q ^ 2) / E q ^ 2 + B q / W q) ∂μ
  have hlin : t * I1 = t * I2 + I3 := by linarith
  have hmul : (t * d) * (I1 / d) = (t * d) * (I2 / d + (1 / t) * (I3 / d)) := by
    field_simp [ht.ne', hd.ne']
    linarith
  exact mul_left_cancel₀ (mul_ne_zero ht.ne' hd.ne') hmul

/-- Finite pin-loss difference inequality (`docs/ym/wightman/stress-radial.md`):
given `loss_near - loss_far = B_n - B_{n+2}` and `B_{n+2} / B_n ≤ ((n+3)/(n+5))⁸ + δ`,
`loss_near ≥ loss_far + (1 - ((n+3)/(n+5))⁸ - δ) * B_n`. -/
theorem pin_loss_difference {loss_near loss_far Bn Bn2 δ : ℝ} {n : ℕ}
    (hBn : 0 < Bn)
    (hid : loss_near - loss_far = Bn - Bn2)
    (hratio : Bn2 / Bn ≤ (((n : ℝ) + 3) / ((n : ℝ) + 5)) ^ 8 + δ) :
    loss_near ≥ loss_far + (1 - (((n : ℝ) + 3) / ((n : ℝ) + 5)) ^ 8 - δ) * Bn := by
  have hBn2 : Bn2 ≤ ((((n : ℝ) + 3) / ((n : ℝ) + 5)) ^ 8 + δ) * Bn :=
    (div_le_iff₀ hBn).mp hratio
  linarith

/-! ## Section 3: Exact massless sharpness control integral and `840 / t⁸` asymptotic -/

/-- Complex exponential-power Laplace integral: for `z ∈ ℂ` with `0 < z.re` and `k : ℕ`,
`∫_{0}^∞ r^k exp(-z r) dr = k! / z^{k+1}`. -/
theorem complex_gamma_laplace (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ k * Complex.exp (-z * (r : ℂ)) =
      (Nat.factorial k : ℂ) / z ^ (k + 1) := by
  induction k with
  | zero =>
    have h0 : (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 0 * Complex.exp (-z * (r : ℂ))) =
        ∫ r in Ioi (0 : ℝ), Complex.exp ((-z) * (r : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp
    rw [h0]
    have hneg : (-z).re < 0 := by simpa using hz
    rw [integral_exp_mul_complex_Ioi hneg 0]
    simp only [Nat.factorial, Nat.cast_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  | succ k ih =>
    -- Integration by parts on `[0, R]` and taking `R → ∞`.
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    -- Antiderivative `F(r) = -(r^{k+1} / z) * exp(-z r)` has derivative
    -- `F'(r) = r^{k+1} exp(-z r) - ((k+1)/z) r^k exp(-z r)`.
    let F : ℝ → ℂ := fun r => -((r : ℂ) ^ (k + 1) / z) * Complex.exp (-z * (r : ℂ))
    have hderiv : ∀ r : ℝ, HasDerivAt F
        ((r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / z) * ((r : ℂ) ^ k * Complex.exp (-z * (r : ℂ)))) r := fun r => by
      have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ k) r := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (hasDerivAt_pow (k + 1) (r : ℂ)).comp_ofReal
      have h1 : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (k + 1) / z))
          (-(((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ k / z)) r := (hpow.div_const z).neg
      have hlin : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-z)
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ)))
          (Complex.exp (-z * (r : ℂ)) * (-z)) r := hlin.cexp
      exact (h1.mul hexp).congr_deriv (by field_simp [hz0]; ring)
    -- Integrability of `r^n * exp(-z r)` on `Ioi 0` for any `n : ℕ`
    have hint_pow : ∀ n : ℕ, IntegrableOn (fun r : ℝ => (r : ℂ) ^ n * Complex.exp (-z * (r : ℂ)))
        (Ioi 0) := fun n => by
      have hdom : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-z.re * r)) (Ioi 0) := by
        have hcomp := (Real.GammaIntegral_convergent (s := (n + 1 : ℝ)) (by positivity))
        have hscaled : IntegrableOn
            (fun r : ℝ => Real.exp (-(z.re * r)) * (z.re * r) ^ ((n + 1 : ℝ) - 1)) (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff
            (f := fun s : ℝ => Real.exp (-s) * s ^ ((n + 1 : ℝ) - 1)) 0 hz).mpr
            (by rw [mul_zero]; exact hcomp)
        have hconst : IntegrableOn
            (fun r : ℝ => z.re⁻¹ ^ n * (Real.exp (-(z.re * r)) * (z.re * r) ^ ((n + 1 : ℝ) - 1)))
            (Ioi 0) := hscaled.const_mul (z.re⁻¹ ^ n)
        refine hconst.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only
        rw [show (n + 1 : ℝ) - 1 = (n : ℕ) by ring, Real.rpow_natCast, mul_pow]
        calc z.re⁻¹ ^ n * (Real.exp (-(z.re * r)) * (z.re ^ n * r ^ n))
            = (z.re⁻¹ * z.re) ^ n * (r ^ n * Real.exp (-(z.re * r))) := by rw [mul_pow]; ring
          _ = r ^ n * Real.exp (-(z.re * r)) := by
              rw [inv_mul_cancel₀ hz.ne', one_pow, one_mul]
          _ = r ^ n * Real.exp (-z.re * r) := by rw [neg_mul]
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp, show (-z * (r : ℂ)).re = -z.re * r by simp]
    have hF0 : F 0 = 0 := by simp [F]
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hnorm : Tendsto (fun r : ℝ => ‖F r‖) atTop (𝓝 0) := by
        have heq : ∀ᶠ r : ℝ in atTop,
            ‖F r‖ = ‖z‖⁻¹ * (r ^ (k + 1) * Real.exp (-z.re * r)) := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
          dsimp [F]
          rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
            Complex.norm_exp, show (-z * (r : ℂ)).re = -z.re * r by simp]
          ring
        rw [tendsto_congr' heq]
        have hdecay : Tendsto (fun r : ℝ => r ^ (k + 1) * Real.exp (-z.re * r)) atTop (𝓝 0) := by
          have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
          have h2 := h1.comp (Tendsto.const_mul_atTop hz tendsto_id)
          have hrew : ∀ r : ℝ,
              r ^ (k + 1) * Real.exp (-z.re * r) =
                (z.re ^ (k + 1))⁻¹ * ((z.re * r) ^ (k + 1) * Real.exp (-(z.re * r))) := fun r => by
            rw [mul_pow, neg_mul]
            field_simp [hz.ne']
          simp_rw [hrew]
          simpa using h2.const_mul (z.re ^ (k + 1))⁻¹
        simpa using hdecay.const_mul ‖z‖⁻¹
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hftc_lim : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R,
        ((r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / z) * ((r : ℂ) ^ k * Complex.exp (-z * (r : ℂ))))) atTop (𝓝 0) := by
      have hsub : ∀ R : ℝ,
          (∫ r in (0 : ℝ)..R,
            ((r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) -
              (((k + 1 : ℕ) : ℂ) / z) * ((r : ℂ) ^ k * Complex.exp (-z * (r : ℂ))))) =
            F R - F 0 := fun R => by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r) ?_
        exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hsub, hF0, sub_zero]
      exact hF_lim
    have hint_diff : IntegrableOn
        (fun r : ℝ => (r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / z) * ((r : ℂ) ^ k * Complex.exp (-z * (r : ℂ)))) (Ioi 0) :=
      (hint_pow (k + 1)).sub ((hint_pow k).const_mul _)
    have hIoi := intervalIntegral_tendsto_integral_Ioi 0 hint_diff tendsto_id
    have hzero : ∫ r in Ioi (0 : ℝ),
        ((r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / z) * ((r : ℂ) ^ k * Complex.exp (-z * (r : ℂ)))) = 0 :=
      tendsto_nhds_unique hIoi hftc_lim
    rw [integral_sub (hint_pow (k + 1)) ((hint_pow k).const_mul _), integral_const_mul, ih] at hzero
    have hval : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (k + 1) * Complex.exp (-z * (r : ℂ)) =
        (((k + 1 : ℕ) : ℂ) / z) * ((Nat.factorial k : ℂ) / z ^ (k + 1)) := sub_eq_zero.mp hzero
    rw [hval, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hz0]
    ring

/-- Exact evaluation of the sharpness control integral (`docs/ym/wightman/stress-radial.md`):
for every `t > 0`,
`∫_{0}^∞ exp(-t r) r⁵ w(r) dr = 120 / t⁶ - Im (24 / (t - i)⁵)`. -/
theorem sharpness_integral {t : ℝ} (ht : 0 < t) :
    ∫ r in Ioi (0 : ℝ), exp (-t * r) * r ^ 5 * w r =
      120 / t ^ 6 - ((24 : ℂ) / ((t : ℂ) - Complex.I) ^ 5).im := by
  -- Split `exp(-t r) r⁵ w(r) = exp(-t r) r⁵ - exp(-t r) r⁴ sin r` on `Ioi 0`.
  have hrew : EqOn (fun r : ℝ => exp (-t * r) * r ^ 5 * w r)
      (fun r : ℝ => exp (-t * r) * r ^ 5 - exp (-t * r) * r ^ 4 * Real.sin r) (Ioi 0) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [w_of_ne_zero hr0]
    field_simp [hr0]
  rw [setIntegral_congr_fun measurableSet_Ioi hrew]
  -- Integrability of both terms on `Ioi 0`
  have hint5 : IntegrableOn (fun r : ℝ => exp (-t * r) * r ^ 5) (Ioi 0) := by
    have hcomp := (Real.GammaIntegral_convergent (s := (6 : ℝ)) (by norm_num))
    have hscaled := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun s : ℝ => Real.exp (-s) * s ^ ((6 : ℝ) - 1)) 0 ht).mpr (by simpa using hcomp)
    have hconst : IntegrableOn
        (fun r : ℝ => t⁻¹ ^ 5 * (Real.exp (-(t * r)) * (t * r) ^ ((6 : ℝ) - 1))) (Ioi 0) :=
      hscaled.const_mul (t⁻¹ ^ 5)
    refine hconst.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show (6 : ℝ) - 1 = (5 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, neg_mul]
    field_simp [ht.ne']
  have hint4 : IntegrableOn (fun r : ℝ => exp (-t * r) * r ^ 4 * Real.sin r) (Ioi 0) := by
    have hcomp := (Real.GammaIntegral_convergent (s := (5 : ℝ)) (by norm_num))
    have hscaled := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun s : ℝ => Real.exp (-s) * s ^ ((5 : ℝ) - 1)) 0 ht).mpr (by simpa using hcomp)
    have hdom : IntegrableOn
        (fun r : ℝ => t⁻¹ ^ 4 * (Real.exp (-(t * r)) * (t * r) ^ ((5 : ℝ) - 1))) (Ioi 0) :=
      hscaled.const_mul (t⁻¹ ^ 4)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (pow_nonneg hr0 4)]
    have hsin : |Real.sin r| ≤ 1 := Real.abs_sin_le_one r
    calc exp (-t * r) * r ^ 4 * |Real.sin r|
        ≤ exp (-t * r) * r ^ 4 * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = t⁻¹ ^ 4 * (exp (-(t * r)) * (t * r) ^ ((5 : ℝ) - 1)) := by
          rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, neg_mul]
          field_simp [ht.ne']
  rw [integral_sub hint5 hint4]
  -- Term 1: `∫ exp(-t r) r⁵ dr = 120 / t⁶`
  have hI5 : ∫ r in Ioi (0 : ℝ), exp (-t * r) * r ^ 5 = 120 / t ^ 6 := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun s : ℝ => exp (-s) * s ^ (5 : ℕ)) (0 : ℝ) ht
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrew5 : (∫ x in Ioi (0 : ℝ), exp (-(t * x)) * (t * x) ^ 5) =
        t ^ 5 * ∫ x in Ioi (0 : ℝ), exp (-t * x) * x ^ 5 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [mul_pow, neg_mul]; ring
    rw [hrew5] at hcomp
    have hG6 : ∫ s in Ioi (0 : ℝ), exp (-s) * s ^ (5 : ℕ) = 120 := by
      have hcast : EqOn (fun s : ℝ => exp (-s) * s ^ (5 : ℕ))
          (fun s : ℝ => exp (-s) * s ^ ((6 : ℝ) - 1)) (Ioi 0) := fun s _ => by
        dsimp only
        rw [show (6 : ℝ) - 1 = (5 : ℕ) by norm_num, Real.rpow_natCast]
      rw [setIntegral_congr_fun measurableSet_Ioi hcast, ← Real.Gamma_eq_integral (by norm_num)]
      rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [hG6] at hcomp
    have ht5 : t ^ 5 ≠ 0 := pow_ne_zero 5 ht.ne'
    have := congrArg (fun z => (t ^ 5)⁻¹ * z) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ ht5, one_mul] at this
    rw [this]
    field_simp [ht.ne']
  -- Term 2: `∫ exp(-t r) r⁴ sin r dr = Im (24 / (t - i)⁵)` via `complex_gamma_laplace 4`
  have hI4 : ∫ r in Ioi (0 : ℝ), exp (-t * r) * r ^ 4 * Real.sin r =
      ((24 : ℂ) / ((t : ℂ) - Complex.I) ^ 5).im := by
    have hz : 0 < ((t : ℂ) - Complex.I).re := by simp [ht]
    have hc := complex_gamma_laplace 4 hz
    have hfac : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at hc
    rw [← hc]
    have hintC : IntegrableOn
        (fun r : ℝ => (r : ℂ) ^ 4 * Complex.exp (-((t : ℂ) - Complex.I) * (r : ℂ))) (Ioi 0) := by
      have hdom : IntegrableOn (fun r : ℝ => r ^ 4 * Real.exp (-t * r)) (Ioi 0) := by
        have hcomp := (Real.GammaIntegral_convergent (s := (5 : ℝ)) (by norm_num))
        have hscaled := (integrableOn_Ioi_comp_mul_left_iff
          (f := fun s : ℝ => Real.exp (-s) * s ^ ((5 : ℝ) - 1)) 0 ht).mpr (by simpa using hcomp)
        have hconst : IntegrableOn
            (fun r : ℝ => t⁻¹ ^ 4 * (Real.exp (-(t * r)) * (t * r) ^ ((5 : ℝ) - 1))) (Ioi 0) :=
          hscaled.const_mul (t⁻¹ ^ 4)
        refine hconst.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only
        rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, neg_mul]
        field_simp [ht.ne']
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp, show (-((t : ℂ) - Complex.I) * (r : ℂ)).re = -t * r by simp]
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hintC]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Complex.imCLM_apply]
    have hexp : -((t : ℂ) - Complex.I) * (r : ℂ) = ((-t * r : ℝ) : ℂ) + (r : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    have hpow : (r : ℂ) ^ 4 = ((r ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    ring
  rw [hI5, hI4]

/-- Exact rational closed form for the sharpness control integral (`t > 0`):
`120 / t⁶ - Im(24 / (t - i)⁵) = (840 t⁸ + 1176 t⁶ + 1200 t⁴ + 600 t² + 120) / (t⁶ (t² + 1)⁵)`. -/
theorem sharpness_closed_form {t : ℝ} (ht : t ≠ 0) :
    120 / t ^ 6 - ((24 : ℂ) / ((t : ℂ) - Complex.I) ^ 5).im =
      (840 * t ^ 8 + 1176 * t ^ 6 + 1200 * t ^ 4 + 600 * t ^ 2 + 120) /
        (t ^ 6 * (t ^ 2 + 1) ^ 5) := by
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hdiv : ((24 : ℂ) / ((t : ℂ) - Complex.I) ^ 5).im =
      24 * (5 * t ^ 4 - 10 * t ^ 2 + 1) / (t ^ 2 + 1) ^ 5 := by
    have hconj : ((t : ℂ) - Complex.I) * ((t : ℂ) + Complex.I) = ((t ^ 2 + 1 : ℝ) : ℂ) := by
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -hI
    have hpow : ((t : ℂ) - Complex.I) ^ 5 * ((t : ℂ) + Complex.I) ^ 5 =
        (((t ^ 2 + 1) ^ 5 : ℝ) : ℂ) := by
      rw [← mul_pow, hconj]; push_cast; rfl
    have hne : ((t : ℂ) - Complex.I) ^ 5 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpow
      have hre := congrArg Complex.re hpow
      simp only [Complex.zero_re, Complex.ofReal_re] at hre
      exact pow_ne_zero 5 h1 hre.symm
    have hfrac : (24 : ℂ) / ((t : ℂ) - Complex.I) ^ 5 =
        (24 * ((t : ℂ) + Complex.I) ^ 5) / (((t ^ 2 + 1) ^ 5 : ℝ) : ℂ) := by
      rw [div_eq_div_iff hne (by exact_mod_cast pow_ne_zero 5 h1)]
      calc (24 : ℂ) * (((t ^ 2 + 1) ^ 5 : ℝ) : ℂ)
          = (24 : ℂ) * (((t : ℂ) - Complex.I) ^ 5 * ((t : ℂ) + Complex.I) ^ 5) := by rw [hpow]
        _ = 24 * ((t : ℂ) + Complex.I) ^ 5 * ((t : ℂ) - Complex.I) ^ 5 := by ring
    rw [hfrac, Complex.div_ofReal_im]
    congr 1
    have hexp : ((t : ℂ) + Complex.I) ^ 5 =
        ((t ^ 5 - 10 * t ^ 3 + 5 * t : ℝ) : ℂ) + ((5 * t ^ 4 - 10 * t ^ 2 + 1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
      have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
      linear_combination 10 * (t : ℂ) ^ 3 * hI2 + 10 * (t : ℂ) ^ 2 * hI3 +
        5 * (t : ℂ) * hI4 + hI5
    rw [hexp]
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [hdiv]
  field_simp [ht, h1]
  ring

/-- Exact asymptotic `t⁸ ∫_{0}^∞ exp(-t r) r⁵ w(r) dr → 840` as `t → ∞`
(`docs/ym/wightman/stress-radial.md` sharpness control). -/
theorem sharpness_asymptotic :
    Tendsto (fun t : ℝ => t ^ 8 * ∫ r in Ioi (0 : ℝ), exp (-t * r) * r ^ 5 * w r)
      atTop (𝓝 840) := by
  have heq : ∀ᶠ t : ℝ in atTop,
      t ^ 8 * (∫ r in Ioi (0 : ℝ), exp (-t * r) * r ^ 5 * w r) =
        (840 + 1176 / t ^ 2 + 1200 / t ^ 4 + 600 / t ^ 6 + 120 / t ^ 8) /
          (1 + 1 / t ^ 2) ^ 5 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have h1 : t ^ 2 + 1 ≠ 0 := by positivity
    rw [sharpness_integral ht0, sharpness_closed_form ht0.ne']
    field_simp [ht0.ne', h1]
  rw [tendsto_congr' heq]
  have h2 : Tendsto (fun t : ℝ => (1176 : ℝ) / t ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1176 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
  have h4 : Tendsto (fun t : ℝ => (1200 : ℝ) / t ^ 4) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1200 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0) : Tendsto (fun t : ℝ => t ^ 4) atTop atTop)
  have h6 : Tendsto (fun t : ℝ => (600 : ℝ) / t ^ 6) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (600 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 6 ≠ 0) : Tendsto (fun t : ℝ => t ^ 6) atTop atTop)
  have h8 : Tendsto (fun t : ℝ => (120 : ℝ) / t ^ 8) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (120 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 8 ≠ 0) : Tendsto (fun t : ℝ => t ^ 8) atTop atTop)
  have hnum : Tendsto
      (fun t : ℝ => (840 : ℝ) + 1176 / t ^ 2 + 1200 / t ^ 4 + 600 / t ^ 6 + 120 / t ^ 8)
      atTop (𝓝 840) := by
    simpa using ((((tendsto_const_nhds (x := (840 : ℝ))).add h2).add h4).add h6).add h8
  have hden : Tendsto (fun t : ℝ => (1 + (1 : ℝ) / t ^ 2) ^ 5) atTop (𝓝 1) := by
    have hp2 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hp2).pow 5
  have hdiv : Tendsto (fun t : ℝ =>
      ((840 : ℝ) + 1176 / t ^ 2 + 1200 / t ^ 4 + 600 / t ^ 6 + 120 / t ^ 8) /
        (1 + (1 : ℝ) / t ^ 2) ^ 5) atTop (𝓝 (840 / 1)) :=
    hnum.div hden one_ne_zero
  simpa using hdiv

end YMMassGap.StressRadialSharp
