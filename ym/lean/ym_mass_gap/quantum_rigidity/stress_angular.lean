module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Weighted angular contraction for the Wilson stress prediction

Formalizes the equations and analytic estimates of
`docs/ym/wightman/stress-angular.md` (§§1–6):

* §1: Nonnegative real quadratic form gives weighted contraction `‖(1 + η C_δ)⁻¹‖ ≤ 1`
  and `‖T f - f‖ ≤ η ‖C_δ f‖` (`weighted_contraction_norm`, `resolvent_approx_error`);
  exact complex-shift identity (2) for trigonometric/Fourier polynomials
  (`complex_shift_quadratic`); convexity of `x ↦ cosh(δ √x)` and Casimir multiplier
  lower bound `c_π ≥ cosh(δ √(λ_π / r))` (`cosh_sqrt_convex`, `casimir_multiplier_lower`);
  truncated multiplier tail bound (3) (`truncated_tail_bound`).
* §2: Simultaneous telescoping product bound (1) with `(1 + η)^n` control and degree
  threshold `d ≥ C B (B + log(n / ε))` (`simultaneous_telescoping`, `simultaneous_degree_bound`).
* §3: Projection norm loss (4) (`projection_norm_loss`) and odd-slab truncation (5)
  (`odd_response_truncation`).
* §4: Weighted centering approximation and sharper degree bound (6)
  (`sharper_degree_centering`, `sharper_degree_bound`).
* §5: Poisson-tail Markov bound for polynomial weight approximation
  (`poisson_tail_markov`), layer-cake inverse fourth moment bound (8)
  (`weighted_inverse_moment_4`), and stress-gradient lower bound (7)
  (`stress_gradient_loss_bound`).
* §6: Exact SU(2) class-function multiplier `sinh((l + 1) δ) / ((l + 1) sinh δ)`
  (`su2_class_multiplier`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.StressAngular

/-! ## §1. Weighted contraction on a single link (Equations (2)–(3)) -/

/-- If `C : H →ₗ[ℂ] H` on a complex inner product space has nonnegative real quadratic form
`0 ≤ Re ⟨u, C u⟩` and `η ≥ 0`, then `‖u‖ ≤ ‖u + η • C u‖`.
Equivalently `T = (1 + η C)⁻¹` is a contraction: `‖T g‖ ≤ ‖g‖`. -/
theorem weighted_contraction_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : H →ₗ[ℂ] H) {η : ℝ} (hη : 0 ≤ η)
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (C u)).re) (u : H) :
    ‖u‖ ≤ ‖u + (η : ℂ) • C u‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖u + (η : ℂ) • C u‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ) u ((η : ℂ) • C u)]
    simp only [RCLike.re_to_complex]
    have hre : (inner ℂ u ((η : ℂ) • C u)).re = η * (inner ℂ u (C u)).re := by
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre]
    nlinarith [sq_nonneg ‖(η : ℂ) • C u‖, mul_nonneg hη (hpos u)]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Resolvent approximation error (`docs/ym/wightman/stress-angular.md` §1):
if `T` is a contraction (`‖T v‖ ≤ ‖v‖`) satisfying `T f - f = -η T (C f)`,
then `‖T f - f‖ ≤ η ‖C f‖`. -/
theorem resolvent_approx_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T C : H →ₗ[ℂ] H} {η : ℝ} (hη : 0 ≤ η)
    (hcontr : ∀ v : H, ‖T v‖ ≤ ‖v‖)
    (hres : ∀ f : H, T f - f = -((η : ℂ) • T (C f))) (f : H) :
    ‖T f - f‖ ≤ η * ‖C f‖ := by
  rw [hres f, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (hcontr (C f)) hη

/-- Exact complex-shift identity (Equation (2) of `docs/ym/wightman/stress-angular.md`)
on Fourier/trigonometric polynomials on `[0, 2π]`:
for `w(z) = ∑_{k ∈ s} ŵ_k e^{i k z}` and `g(z) = ∑_{m ∈ t} ĝ_m e^{i m z}`,
`∫₀^{2π} w(θ) conj(g(θ)) g(θ + i δ) dθ = ∫₀^{2π} w(θ - i δ / 2) |g(θ + i δ / 2)|² dθ`. -/
theorem complex_shift_quadratic (s t : Finset ℤ) (wHat gHat : ℤ → ℂ) (δ : ℝ) :
    let w : ℂ → ℂ := fun z => ∑ k ∈ s, wHat k * Complex.exp (Complex.I * (k : ℂ) * z)
    let g : ℂ → ℂ := fun z => ∑ m ∈ t, gHat m * Complex.exp (Complex.I * (m : ℂ) * z)
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        w (θ : ℂ) * starRingEnd ℂ (g (θ : ℂ)) * g ((θ : ℂ) + Complex.I * (δ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        w ((θ : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)) *
        ((‖g ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  intro w g
  have hexp_int : ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
        if n = 0 then (2 * Real.pi : ℂ) else 0 := fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
      have hc : (Complex.I * (n : ℂ)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) / (Complex.I * (n : ℂ)))
            (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := fun θ _ => by
        have hlin : HasDerivAt (fun x : ℝ => Complex.I * (n : ℂ) * (x : ℂ))
            (Complex.I * (n : ℂ)) θ := by
          have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
          simpa using this
        exact ((hlin.cexp).div_const (Complex.I * (n : ℂ))).congr_deriv (by field_simp [hc])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have hrew : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
      rw [h2pi]; simp
  have h3sum : ∀ (A B C : ℤ → ℂ),
      (∑ k ∈ s, A k) * (∑ m ∈ t, B m) * (∑ n ∈ t, C n) =
      ∑ k ∈ s, ∑ m ∈ t, ∑ n ∈ t, A k * B m * C n := fun A B C => by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : A k * ∑ m ∈ t, B m = ∑ m ∈ t, A k * B m := Finset.mul_sum ..
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum ..
  have hL_pt : ∀ θ : ℝ,
      w (θ : ℂ) * starRingEnd ℂ (g (θ : ℂ)) * g ((θ : ℂ) + Complex.I * (δ : ℂ)) =
      ∑ k ∈ s, ∑ m ∈ t, ∑ n ∈ t,
        (wHat k * starRingEnd ℂ (gHat m) * gHat n * Complex.exp (-((n : ℂ) * (δ : ℂ)))) *
          Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ)) := fun θ => by
    dsimp only [w, g]
    rw [map_sum, h3sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * (m : ℂ) * (θ : ℂ)) = -(Complex.I * (m : ℂ) * (θ : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    have hexp_prod :
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
        Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * (δ : ℂ))) =
        Complex.exp (-((n : ℂ) * (δ : ℂ))) *
          Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (n : ℂ) * (δ : ℂ) * hI2
    calc wHat k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          (starRingEnd ℂ (gHat m) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))) *
          (gHat n * Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * (δ : ℂ))))
        = (wHat k * starRingEnd ℂ (gHat m) * gHat n) *
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
           Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
           Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * (δ : ℂ)))) := by ring
      _ = (wHat k * starRingEnd ℂ (gHat m) * gHat n) *
          (Complex.exp (-((n : ℂ) * (δ : ℂ))) *
            Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ))) := by rw [hexp_prod]
      _ = _ := by ring
  have hR_pt : ∀ θ : ℝ,
      w ((θ : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)) *
        ((‖g ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ s, ∑ m ∈ t, ∑ n ∈ t,
        (wHat k * starRingEnd ℂ (gHat m) * gHat n *
          Complex.exp (((k - m - n : ℤ) : ℂ) * ((δ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ)) := fun θ => by
    have hnsq : ((‖g ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (g ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))) *
        g ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hnsq, ← mul_assoc]
    dsimp only [w, g]
    rw [map_sum, h3sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (Complex.I * (m : ℂ) * ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))) =
        -(Complex.I * (m : ℂ) * (θ : ℂ)) - (m : ℂ) * ((δ / 2 : ℝ) : ℂ) := by
      simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (m : ℂ) * ((δ : ℂ) / 2) * hI2
    rw [hconj]
    have hexp_prod :
        Complex.exp (Complex.I * (k : ℂ) * ((θ : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)) - (m : ℂ) * ((δ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))) =
        Complex.exp (((k - m - n : ℤ) : ℂ) * ((δ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Int.cast_sub, Int.cast_add, Complex.ofReal_div, Complex.ofReal_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((n : ℂ) - (k : ℂ)) * ((δ : ℂ) / 2) * hI2
    calc wHat k * Complex.exp (Complex.I * (k : ℂ) * ((θ : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ))) *
          (starRingEnd ℂ (gHat m) *
            Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)) - (m : ℂ) * ((δ / 2 : ℝ) : ℂ))) *
          (gHat n * Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ))))
        = (wHat k * starRingEnd ℂ (gHat m) * gHat n) *
          (Complex.exp (Complex.I * (k : ℂ) * ((θ : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ))) *
           Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)) - (m : ℂ) * ((δ / 2 : ℝ) : ℂ)) *
           Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)))) := by ring
      _ = (wHat k * starRingEnd ℂ (gHat m) * gHat n) *
          (Complex.exp (((k - m - n : ℤ) : ℂ) * ((δ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ))) := by rw [hexp_prod]
      _ = _ := by ring
  simp_rw [hL_pt, hR_pt]
  have hint_sum : ∀ (c : ℤ → ℤ → ℤ → ℂ),
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ k ∈ s, ∑ m ∈ t, ∑ n ∈ t,
          c k m n * Complex.exp (Complex.I * ((k - m + n : ℤ) : ℂ) * (θ : ℂ))) =
      ∑ k ∈ s, ∑ m ∈ t, ∑ n ∈ t,
        c k m n * (if k - m + n = 0 then (2 * Real.pi : ℂ) else 0) := fun c => by
    rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, hexp_int]
  rw [hint_sum, hint_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  by_cases h0 : k - m + n = 0
  · simp only [h0, ↓reduceIte]
    congr 1; congr 1; congr 1
    have hkm : k - m - n = -2 * n := by omega
    rw [hkm]; push_cast; ring
  · simp [h0]

/-- Auxiliary inequality: `sinh u ≤ u cosh u` for all `u ≥ 0`. -/
lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * Real.sinh x) x := fun x => by
    have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 := Real.hasDerivAt_sinh x
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le))
  have hle : f 0 ≤ f u := hmono (le_refl 0) hu hu
  linarith [hf0]

/-- Convexity of `x ↦ cosh(δ √x)` on `[0, ∞)` (`docs/ym/wightman/stress-angular.md` §1). -/
theorem cosh_sqrt_convex (δ : ℝ) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun x => Real.cosh (δ * Real.sqrt x)) := by
  have hcont : ContinuousOn (fun x : ℝ => Real.cosh (δ * Real.sqrt x)) (Ici 0) :=
    (Real.continuous_cosh.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn
  have hsqrt_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := fun x hx => by
    have hxpos : 0 < x := hx
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hrp : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have heq : Real.sqrt = fun t : ℝ => t ^ (1 / 2 : ℝ) := by ext t; exact Real.sqrt_eq_rpow t
    have hm : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hxpos.le]; congr 1; norm_num
    rw [hm] at hrp
    have hcongr : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) (1 / (2 * Real.sqrt x)) x :=
      hrp.congr_deriv (by field_simp [hsqpos.ne'])
    rwa [← heq] at hcongr
  have hd1 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => Real.cosh (δ * Real.sqrt t))
        (δ * Real.sinh (δ * Real.sqrt x) / (2 * Real.sqrt x)) x := fun x hx => by
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hcomp := (Real.hasDerivAt_cosh (δ * Real.sqrt x)).comp x ((hsqrt_d x hx).const_mul δ)
    exact hcomp.congr_deriv (by field_simp [hsqpos.ne'])
  have hd2 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => δ * Real.sinh (δ * Real.sqrt t) / (2 * Real.sqrt t))
        (δ * (δ * Real.sqrt x * Real.cosh (δ * Real.sqrt x) - Real.sinh (δ * Real.sqrt x)) /
          (4 * x * Real.sqrt x)) x := fun x hx => by
    have hxpos : 0 < x := hx
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsinh_comp : HasDerivAt (fun t : ℝ => Real.sinh (δ * Real.sqrt t))
        (Real.cosh (δ * Real.sqrt x) * (δ * (1 / (2 * Real.sqrt x)))) x := by
      change HasDerivAt (Real.sinh ∘ fun t : ℝ => δ * Real.sqrt t) _ x
      exact (Real.hasDerivAt_sinh (δ * Real.sqrt x)).comp x ((hsqrt_d x hx).const_mul δ)
    have hnum : HasDerivAt (fun t : ℝ => δ * Real.sinh (δ * Real.sqrt t))
        (δ ^ 2 * Real.cosh (δ * Real.sqrt x) / (2 * Real.sqrt x)) x :=
      (hsinh_comp.const_mul δ).congr_deriv (by field_simp [hsqpos.ne'])
    have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (1 / Real.sqrt x) x :=
      ((hsqrt_d x hx).const_mul 2).congr_deriv (by field_simp [hsqpos.ne'])
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    set s := Real.sqrt x
    have hsq2 : s ^ 2 = x := Real.sq_sqrt hxpos.le
    rw [← hsq2]
    field_simp [hsqpos.ne']
    ring
  have hd_mono : MonotoneOn (deriv (fun t : ℝ => Real.cosh (δ * Real.sqrt t))) (Ioi 0) := by
    have hcongr : Set.EqOn (deriv (fun t : ℝ => Real.cosh (δ * Real.sqrt t)))
        (fun t : ℝ => δ * Real.sinh (δ * Real.sqrt t) / (2 * Real.sqrt t)) (Ioi 0) :=
      fun x hx => (hd1 x hx).deriv
    refine (monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)).congr hcongr.symm
    rw [interior_Ioi] at hx
    rw [(hd2 x hx).deriv]
    have hxpos : 0 < x := hx
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    refine div_nonneg ?_ (by positivity)
    rcases le_total 0 δ with hδ | hδ
    · have hu : 0 ≤ δ * Real.sqrt x := mul_nonneg hδ hsqpos.le
      exact mul_nonneg hδ (sub_nonneg.mpr (sinh_le_mul_cosh hu))
    · have hnd : 0 ≤ -δ := neg_nonneg.mpr hδ
      have hu : 0 ≤ (-δ) * Real.sqrt x := mul_nonneg hnd hsqpos.le
      have hrew : δ * (δ * Real.sqrt x * Real.cosh (δ * Real.sqrt x) - Real.sinh (δ * Real.sqrt x)) =
          (-δ) * (((-δ) * Real.sqrt x) * Real.cosh ((-δ) * Real.sqrt x) -
            Real.sinh ((-δ) * Real.sqrt x)) := by
        have hc : Real.cosh (δ * Real.sqrt x) = Real.cosh ((-δ) * Real.sqrt x) := by
          rw [neg_mul, Real.cosh_neg]
        have hs : Real.sinh (δ * Real.sqrt x) = -Real.sinh ((-δ) * Real.sqrt x) := by
          rw [neg_mul, Real.sinh_neg, neg_neg]
        rw [hc, hs]; ring
      rw [hrew]
      exact mul_nonneg hnd (sub_nonneg.mpr (sinh_le_mul_cosh hu))
  have hd_mono' : MonotoneOn (deriv (fun t : ℝ => Real.cosh (δ * Real.sqrt t))) (interior (Ici 0)) := by
    rwa [interior_Ici]
  exact hd_mono'.convexOn_of_deriv (convex_Ici 0) hcont
    (fun x hx => by rw [interior_Ici] at hx; exact (hd1 x hx).differentiableAt.differentiableWithinAt)

/-- Casimir lower bound (`docs/ym/wightman/stress-angular.md` §1):
for probability weights `p_i ≥ 0` (`∑ p_i = 1`) and real eigenvalues `μ_i` whose mean
square equals `λ_π / r`, `∑ p_i cosh(δ μ_i) ≥ cosh(δ √(λ_π / r))`. -/
theorem casimir_multiplier_lower {ι : Type*} (s : Finset ι) {p μ : ι → ℝ} {δ lam r : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hmean : ∑ i ∈ s, p i * (μ i) ^ 2 = lam / r) :
    Real.cosh (δ * Real.sqrt (lam / r)) ≤ ∑ i ∈ s, p i * Real.cosh (δ * μ i) := by
  have hconv := (cosh_sqrt_convex δ).map_sum_le hp_nn hp_sum (fun i _ => sq_nonneg (μ i))
  simp only [smul_eq_mul] at hconv
  rw [hmean] at hconv
  refine hconv.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Real.sqrt_sq_eq_abs]
  rcases abs_cases (μ i) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, mul_neg, Real.cosh_neg]

/-- Tail multiplier bound (Equation (3) of `docs/ym/wightman/stress-angular.md`):
1. `(1 + η cosh(δ √(λ / r)))⁻¹ ≤ 2 η⁻¹ exp(-δ d / √r)` whenever `λ ≥ d²`, `d ≥ 0`, `η > 0`, `δ ≥ 0`, `r > 0`;
2. Given a weight ratio `w_max / w_min ≤ exp(C B)` and Haar tail norm `M_tail`, the weighted
   tail operator norm is at most `exp(C B / 2) M_tail`. -/
theorem truncated_tail_bound {η δ d lam r C B w_min w_max : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hr : 0 < r)
    (hlam : d ^ 2 ≤ lam)
    (_hw_min : 0 < w_min) (hw_ratio : w_max / w_min ≤ exp (C * B)) :
    (1 + η * Real.cosh (δ * Real.sqrt (lam / r)))⁻¹ ≤
      2 * η⁻¹ * exp (-(δ * d / Real.sqrt r)) ∧
    Real.sqrt (w_max / w_min) * (2 * η⁻¹ * exp (-(δ * d / Real.sqrt r))) ≤
      2 * exp (C * B / 2) * η⁻¹ * exp (-(δ * d / Real.sqrt r)) := by
  have hsq_ge : d / Real.sqrt r ≤ Real.sqrt (lam / r) := by
    rw [Real.sqrt_div (by nlinarith [sq_nonneg d])]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.mpr hr).le
    rw [← Real.sqrt_sq hd]
    exact Real.sqrt_le_sqrt hlam
  have hcosh_ge : exp (δ * d / Real.sqrt r) / 2 ≤ Real.cosh (δ * Real.sqrt (lam / r)) := by
    have h1 : exp (δ * Real.sqrt (lam / r)) / 2 ≤ Real.cosh (δ * Real.sqrt (lam / r)) := by
      rw [Real.cosh_eq]
      linarith [exp_pos (-(δ * Real.sqrt (lam / r)))]
    have h2 : exp (δ * d / Real.sqrt r) ≤ exp (δ * Real.sqrt (lam / r)) := by
      apply exp_le_exp.mpr
      calc δ * d / Real.sqrt r = δ * (d / Real.sqrt r) := by ring
        _ ≤ δ * Real.sqrt (lam / r) := mul_le_mul_of_nonneg_left hsq_ge hδ
    linarith
  have hden_ge : η * exp (δ * d / Real.sqrt r) / 2 ≤
      1 + η * Real.cosh (δ * Real.sqrt (lam / r)) := by
    have := mul_le_mul_of_nonneg_left hcosh_ge hη.le
    linarith
  have hpart1 : (1 + η * Real.cosh (δ * Real.sqrt (lam / r)))⁻¹ ≤
      2 * η⁻¹ * exp (-(δ * d / Real.sqrt r)) := by
    have hpos : 0 < η * exp (δ * d / Real.sqrt r) / 2 := by positivity
    refine (inv_anti₀ hpos hden_ge).trans_eq ?_
    rw [Real.exp_neg]
    field_simp [hη.ne', (exp_pos (δ * d / Real.sqrt r)).ne']
  refine ⟨hpart1, ?_⟩
  have hw_sqrt : Real.sqrt (w_max / w_min) ≤ exp (C * B / 2) := by
    calc Real.sqrt (w_max / w_min)
        ≤ Real.sqrt (exp (C * B)) := Real.sqrt_le_sqrt hw_ratio
      _ = exp (C * B / 2) := (Real.exp_half (C * B)).symm
  have hnonneg : 0 ≤ 2 * η⁻¹ * exp (-(δ * d / Real.sqrt r)) := by positivity
  calc Real.sqrt (w_max / w_min) * (2 * η⁻¹ * exp (-(δ * d / Real.sqrt r)))
      ≤ exp (C * B / 2) * (2 * η⁻¹ * exp (-(δ * d / Real.sqrt r))) :=
        mul_le_mul_of_nonneg_right hw_sqrt hnonneg
    _ = 2 * exp (C * B / 2) * η⁻¹ * exp (-(δ * d / Real.sqrt r)) := by ring

/-! ## §2. Simultaneous telescoping product bound (Equation (1)) -/

/-- Composition of a list of linear endomorphisms. -/
def compList {H : Type*} [AddCommGroup H] [Module ℂ H] : List (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H)
  | [] => LinearMap.id
  | T :: Ts => T.comp (compList Ts)

/-- Simultaneous telescoping product bound (`docs/ym/wightman/stress-angular.md` §2):
for any list `Ts` of `n` linear operators with `‖T v‖ ≤ (1 + η) ‖v‖` and `‖T f - f‖ ≤ A η`
(`η ≥ 0, A ≥ 0`), we have
`‖(∏ T_k) f - f‖ ≤ n (1 + η)^n A η ≤ exp(n η) · n A η`. -/
theorem simultaneous_telescoping {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ts : List (H →ₗ[ℂ] H)) (f : H) {η A : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hnorm : ∀ T ∈ Ts, ∀ v : H, ‖T v‖ ≤ (1 + η) * ‖v‖)
    (hdiff : ∀ T ∈ Ts, ‖T f - f‖ ≤ A * η) :
    ‖compList Ts f - f‖ ≤ (Ts.length : ℝ) * (1 + η) ^ Ts.length * (A * η) ∧
    (Ts.length : ℝ) * (1 + η) ^ Ts.length * (A * η) ≤
      exp ((Ts.length : ℝ) * η) * ((Ts.length : ℝ) * A * η) := by
  have h1 : ‖compList Ts f - f‖ ≤ (Ts.length : ℝ) * (1 + η) ^ Ts.length * (A * η) := by
    induction Ts with
    | nil => simp [compList]
    | cons T rest ih =>
      simp only [compList, LinearMap.comp_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hT_norm := hnorm T (List.mem_cons_self)
      have hT_diff := hdiff T (List.mem_cons_self)
      have hrest := ih (fun S hS => hnorm S (List.mem_cons_of_mem T hS))
        (fun S hS => hdiff S (List.mem_cons_of_mem T hS))
      have hsplit : T (compList rest f) - f = T (compList rest f - f) + (T f - f) := by
        rw [map_sub]; abel
      have hge1 : 1 ≤ (1 + η) ^ rest.length := one_le_pow₀ (by linarith)
      have hge1' : 1 ≤ (1 + η) ^ (rest.length + 1) := one_le_pow₀ (by linarith)
      calc ‖T (compList rest f) - f‖
          = ‖T (compList rest f - f) + (T f - f)‖ := by rw [hsplit]
        _ ≤ ‖T (compList rest f - f)‖ + ‖T f - f‖ := norm_add_le _ _
        _ ≤ (1 + η) * ‖compList rest f - f‖ + A * η := add_le_add (hT_norm _) hT_diff
        _ ≤ (1 + η) * ((rest.length : ℝ) * (1 + η) ^ rest.length * (A * η)) +
            (1 + η) ^ (rest.length + 1) * (A * η) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hrest (by linarith)) ?_
              exact le_mul_of_one_le_left (mul_nonneg hA hη) hge1'
        _ = ((rest.length : ℝ) + 1) * (1 + η) ^ (rest.length + 1) * (A * η) := by
              rw [pow_succ]; ring
  refine ⟨h1, ?_⟩
  have hexp_pow : (1 + η) ^ Ts.length ≤ exp ((Ts.length : ℝ) * η) := by
    have hbase : 1 + η ≤ exp η := by linarith [Real.add_one_le_exp η]
    calc (1 + η) ^ Ts.length
        ≤ (exp η) ^ Ts.length := pow_le_pow_left₀ (by linarith) hbase _
      _ = exp ((Ts.length : ℝ) * η) := by rw [← Real.exp_natCast_mul]
  calc (Ts.length : ℝ) * (1 + η) ^ Ts.length * (A * η)
      = (1 + η) ^ Ts.length * ((Ts.length : ℝ) * A * η) := by ring
    _ ≤ exp ((Ts.length : ℝ) * η) * ((Ts.length : ℝ) * A * η) :=
        mul_le_mul_of_nonneg_right hexp_pow (by positivity)

/-- Equation (1) degree closure (`docs/ym/wightman/stress-angular.md` §2):
with `η = ε / (3 A n)` (`0 < ε ≤ A`, `n ≥ 1`, `B > 0`, `c' > 0`),
1. `exp(n η) · n A η ≤ ε`;
2. whenever `c' d / B ≥ C B / 2 + log(18 A² n² / ε²)`, the tail bound (3) is at most `η`. -/
theorem simultaneous_degree_bound {n A ε B C c' d : ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (hε_pos : 0 < ε) (hε_le : ε ≤ A)
    (_hB : 0 < B) (_hc' : 0 < c')
    (hd : C * B / 2 + Real.log (18 * A ^ 2 * n ^ 2 / ε ^ 2) ≤ c' * d / B) :
    let η := ε / (3 * A * n)
    exp (n * η) * (n * A * η) ≤ ε ∧
    2 * exp (C * B / 2) * η⁻¹ * exp (-(c' * d / B)) ≤ η := by
  intro η
  have hn_pos : 0 < n := by linarith
  have hη_pos : 0 < η := by positivity
  constructor
  · have hprod : n * A * η = ε / 3 := by dsimp [η]; field_simp [hn_pos.ne', hA.ne']
    have hnη : n * η ≤ 1 := by
      dsimp [η]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hexp1 : exp (n * η) ≤ 3 := by
      calc exp (n * η) ≤ exp 1 := exp_le_exp.mpr hnη
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [hprod]
    nlinarith
  · have h2η : 2 / η ^ 2 = 18 * A ^ 2 * n ^ 2 / ε ^ 2 := by
      dsimp [η]; field_simp [hA.ne', hn_pos.ne', hε_pos.ne']; ring
    have hexp_le : exp (-(c' * d / B)) ≤ exp (-(C * B / 2)) * (η ^ 2 / 2) := by
      have hneg : -(c' * d / B) ≤ -(C * B / 2) + Real.log (η ^ 2 / 2) := by
        have hinv : Real.log (η ^ 2 / 2) = -Real.log (18 * A ^ 2 * n ^ 2 / ε ^ 2) := by
          rw [← h2η, ← Real.log_inv, inv_div]
        linarith
      calc exp (-(c' * d / B))
          ≤ exp (-(C * B / 2) + Real.log (η ^ 2 / 2)) := exp_le_exp.mpr hneg
        _ = exp (-(C * B / 2)) * exp (Real.log (η ^ 2 / 2)) := Real.exp_add _ _
        _ = exp (-(C * B / 2)) * (η ^ 2 / 2) := by rw [Real.exp_log (by positivity)]
    have hstep := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * exp (C * B / 2) * η⁻¹)
    refine hstep.trans_eq ?_
    have hcancel : exp (C * B / 2) * exp (-(C * B / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 2 * exp (C * B / 2) * η⁻¹ * (exp (-(C * B / 2)) * (η ^ 2 / 2))
        = (exp (C * B / 2) * exp (-(C * B / 2))) * (2 * η⁻¹ * (η ^ 2 / 2)) := by ring
      _ = 1 * η := by rw [hcancel]; field_simp [hη_pos.ne']
      _ = η := one_mul η

/-! ## §3. Application to the stress difference and odd slab (Equations (4)–(5)) -/

/-- Equation (4) of `docs/ym/wightman/stress-angular.md`:
for an orthogonal projection `P_d` on a complex inner product space,
`0 ≤ ‖F‖² - ‖P_d F‖² = ‖F - P_d F‖² ≤ err²`. -/
theorem projection_norm_loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) [V.HasOrthogonalProjection] (F : H) {err : ℝ}
    (herr : ‖F - V.starProjection F‖ ≤ err) :
    0 ≤ ‖F‖ ^ 2 - ‖V.starProjection F‖ ^ 2 ∧
    ‖F‖ ^ 2 - ‖V.starProjection F‖ ^ 2 ≤ err ^ 2 := by
  have horth : inner ℂ (F - V.starProjection F) (V.starProjection F) = 0 :=
    inner_eq_zero_symm.mp (Submodule.sub_starProjection_mem_orthogonal (K := V) F _
      (Submodule.starProjection_apply_mem V F))
  have hpyth : ‖F‖ ^ 2 = ‖F - V.starProjection F‖ ^ 2 + ‖V.starProjection F‖ ^ 2 := by
    have hsplit : F = (F - V.starProjection F) + V.starProjection F :=
      (sub_add_cancel F _).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq (𝕜 := ℂ), horth]
    simp only [RCLike.re_to_complex, Complex.zero_re]
    ring
  constructor
  · linarith [sq_nonneg ‖F - V.starProjection F‖]
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) herr 2
    linarith

/-- Equation (5) of `docs/ym/wightman/stress-angular.md`:
for an isometric reflection `J` commuting with the orthogonal projection `P_d` onto `V`,
the time-odd response `Q = 2 ‖(1/2)(L - J L)‖²` and its truncated counterpart
`Q_d = 2 ‖(1/2)(P_d L - J (P_d L))‖²` satisfy
`0 ≤ Q - Q_d ≤ 2 ‖L - P_d L‖²`. -/
theorem odd_response_truncation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (J : H →ₗᵢ[ℂ] H)
    (hcomm : ∀ x : H, J (V.starProjection x) = V.starProjection (J x))
    (L : H) :
    let Q := 2 * ‖((1 / 2 : ℝ) : ℂ) • (L - J L)‖ ^ 2
    let Qd := 2 * ‖((1 / 2 : ℝ) : ℂ) • (V.starProjection L - J (V.starProjection L))‖ ^ 2
    0 ≤ Q - Qd ∧ Q - Qd ≤ 2 * ‖L - V.starProjection L‖ ^ 2 := by
  intro Q Qd
  set w := ((1 / 2 : ℝ) : ℂ) • (L - J L)
  have hPw : V.starProjection w =
      ((1 / 2 : ℝ) : ℂ) • (V.starProjection L - J (V.starProjection L)) := by
    dsimp only [w]
    rw [map_smul, map_sub, hcomm L]
  have hdiff_eq : w - V.starProjection w =
      ((1 / 2 : ℝ) : ℂ) • ((L - V.starProjection L) - J (L - V.starProjection L)) := by
    rw [hPw]; dsimp only [w]
    rw [map_sub, ← smul_sub]
    congr 1; abel
  have hbound : ‖w - V.starProjection w‖ ≤ ‖L - V.starProjection L‖ := by
    rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have htri : ‖(L - V.starProjection L) - J (L - V.starProjection L)‖ ≤
        ‖L - V.starProjection L‖ + ‖J (L - V.starProjection L)‖ :=
      norm_sub_le _ _
    rw [J.norm_map] at htri
    linarith
  have hloss := projection_norm_loss V w hbound
  have hQd_eq : Qd = 2 * ‖V.starProjection w‖ ^ 2 := by
    dsimp only [Qd]; rw [hPw]
  have hQ_eq : Q = 2 * ‖w‖ ^ 2 := rfl
  rw [hQ_eq, hQd_eq]
  constructor <;> linarith

/-! ## §4. Sharper degree for the physical score calculation (Equation (6)) -/

/-- Weighted centering lemma (`docs/ym/wightman/stress-angular.md` §4):
in a real inner product space (representing `L²(w)`), let `‖R_z‖ = 1` and `⟨g_*, R_z⟩ = 0`.
If `‖g - g_*‖ ≤ E` and `‖r - R_z‖ ≤ ε` with `0 ≤ ε < 1/2`, then the centered element
`g̃ = g - (⟨g, R_z⟩ / ⟨r, R_z⟩) • r` satisfies `⟨g̃, R_z⟩ = 0` and `‖g̃ - g_*‖ ≤ 4 E`. -/
theorem sharper_degree_centering {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g g_star r R_z : H} {E ε : ℝ}
    (hR : ‖R_z‖ = 1) (hE : 0 ≤ E) (_hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (horth : inner ℝ g_star R_z = 0)
    (hg : ‖g - g_star‖ ≤ E) (hr : ‖r - R_z‖ ≤ ε) :
    let g_tilde := g - (inner ℝ g R_z / inner ℝ r R_z) • r
    inner ℝ g_tilde R_z = 0 ∧ ‖g_tilde - g_star‖ ≤ 4 * E := by
  intro g_tilde
  have hr_inner_ge : 1 - ε ≤ inner ℝ r R_z := by
    have hdiff : inner ℝ r R_z - 1 = inner ℝ (r - R_z) R_z := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hR]; ring
    have habs : |inner ℝ (r - R_z) R_z| ≤ ε := by
      calc |inner ℝ (r - R_z) R_z| ≤ ‖r - R_z‖ * ‖R_z‖ := abs_real_inner_le_norm _ _
        _ = ‖r - R_z‖ := by rw [hR, mul_one]
        _ ≤ ε := hr
    linarith [(abs_le.mp habs).1]
  have hr_inner_pos : 0 < inner ℝ r R_z := by linarith
  have hg_inner : |inner ℝ g R_z| ≤ E := by
    have heq : inner ℝ g R_z = inner ℝ (g - g_star) R_z := by
      rw [inner_sub_left, horth, sub_zero]
    rw [heq]
    calc |inner ℝ (g - g_star) R_z| ≤ ‖g - g_star‖ * ‖R_z‖ := abs_real_inner_le_norm _ _
      _ = ‖g - g_star‖ := by rw [hR, mul_one]
      _ ≤ E := hg
  have hr_norm : ‖r‖ ≤ 1 + ε := by
    have h1 : ‖r‖ = ‖R_z + (r - R_z)‖ := by congr 1; abel
    rw [h1]
    calc ‖R_z + (r - R_z)‖ ≤ ‖R_z‖ + ‖r - R_z‖ := norm_add_le _ _
      _ ≤ 1 + ε := by linarith [hR, hr]
  constructor
  · dsimp only [g_tilde]
    rw [inner_sub_left, real_inner_smul_left]
    field_simp [hr_inner_pos.ne']
    ring
  · dsimp only [g_tilde]
    have hsplit : g - (inner ℝ g R_z / inner ℝ r R_z) • r - g_star =
        (g - g_star) - (inner ℝ g R_z / inner ℝ r R_z) • r := by abel
    rw [hsplit]
    have hratio : |inner ℝ g R_z / inner ℝ r R_z| ≤ 2 * E := by
      rw [abs_div, abs_of_pos hr_inner_pos]
      calc |inner ℝ g R_z| / inner ℝ r R_z
          ≤ E / (1 / 2) := div_le_div₀ hE hg_inner (by norm_num) (by linarith)
        _ = 2 * E := by ring
    calc ‖(g - g_star) - (inner ℝ g R_z / inner ℝ r R_z) • r‖
        ≤ ‖g - g_star‖ + ‖(inner ℝ g R_z / inner ℝ r R_z) • r‖ := norm_sub_le _ _
      _ = ‖g - g_star‖ + |inner ℝ g R_z / inner ℝ r R_z| * ‖r‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ E + (2 * E) * (3 / 2) := by
          refine add_le_add hg ?_
          exact mul_le_mul hratio (by linarith) (norm_nonneg _) (by positivity)
      _ = 4 * E := by ring

/-- Equation (6) closure (`docs/ym/wightman/stress-angular.md` §4):
combining the centered approximation error `I_loss - L_d ≤ (4 ε β √n |b|)²` with the
horizontal lower bound `I_loss ≥ c_m² exp(-10 k β) s_*⁴ |b|²`, choosing
`ε ≤ √δ c_m exp(-5 k β) s_*² / (4 β √n)` yields `L_d ≥ (1 - δ) I_loss`. -/
theorem sharper_degree_bound {I_loss L_d ε β n b c_m k s_star δ : ℝ}
    (hβ : 0 < β) (hn : 0 < n) (_hc : 0 < c_m) (_hs : 0 < s_star) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (herr : I_loss - L_d ≤ (4 * ε * β * Real.sqrt n * b) ^ 2)
    (hlo : c_m ^ 2 * exp (-10 * k * β) * s_star ^ 4 * b ^ 2 ≤ I_loss)
    (hchoose : ε ≤ Real.sqrt δ * c_m * exp (-5 * k * β) * s_star ^ 2 / (4 * β * Real.sqrt n)) :
    (1 - δ) * I_loss ≤ L_d := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hmul : 4 * ε * β * Real.sqrt n ≤ Real.sqrt δ * c_m * exp (-5 * k * β) * s_star ^ 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * β * Real.sqrt n)).mp hchoose
    linarith
  have hsq : (4 * ε * β * Real.sqrt n) ^ 2 ≤ δ * (c_m ^ 2 * exp (-10 * k * β) * s_star ^ 4) := by
    have h2 := pow_le_pow_left₀ (by positivity) hmul 2
    refine h2.trans_eq ?_
    have hexp : exp (-5 * k * β) ^ 2 = exp (-10 * k * β) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (Real.sqrt δ * c_m * exp (-5 * k * β) * s_star ^ 2) ^ 2
        = Real.sqrt δ ^ 2 * c_m ^ 2 * exp (-5 * k * β) ^ 2 * s_star ^ 4 := by ring
      _ = δ * (c_m ^ 2 * exp (-10 * k * β) * s_star ^ 4) := by
          rw [Real.sq_sqrt hδ.le, hexp]; ring
  have herr_le : I_loss - L_d ≤ δ * I_loss := by
    calc I_loss - L_d
        ≤ (4 * ε * β * Real.sqrt n) ^ 2 * b ^ 2 := by linarith [show (4 * ε * β * Real.sqrt n * b) ^ 2 = (4 * ε * β * Real.sqrt n) ^ 2 * b ^ 2 by ring]
      _ ≤ δ * (c_m ^ 2 * exp (-10 * k * β) * s_star ^ 4) * b ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg b)
      _ = δ * (c_m ^ 2 * exp (-10 * k * β) * s_star ^ 4 * b ^ 2) := by ring
      _ ≤ δ * I_loss := mul_le_mul_of_nonneg_left hlo hδ.le
  linarith

/-! ## §5. Poisson-tail Markov bound, weighted inverse 4th moment (8), and gradient loss (7) -/

/-- Poisson-tail Markov approximation (`docs/ym/wightman/stress-angular.md` §5):
for any `t ≥ 0` and integer degree `D` with `2 t ≤ D + 1`, the Taylor sum
`P_D(t) = ∑_{k=0}^D t^k / k!` satisfies `(1/2) exp(t) ≤ P_D(t) ≤ exp(t)`. -/
theorem poisson_tail_markov {t : ℝ} {D : ℕ} (ht : 0 ≤ t) (hD : 2 * t ≤ (D : ℝ) + 1) :
    exp t / 2 ≤ ∑ k ∈ Finset.range (D + 1), t ^ k / (k.factorial : ℝ) ∧
    ∑ k ∈ Finset.range (D + 1), t ^ k / (k.factorial : ℝ) ≤ exp t := by
  refine ⟨?_, Real.sum_le_exp_of_nonneg ht (D + 1)⟩
  have hsum : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hsplit := hsum.tsum_eq
  have htail_sum : Summable (fun j : ℕ => t ^ (j + (D + 1)) / ((j + (D + 1)).factorial : ℝ)) :=
    (summable_nat_add_iff (D + 1)).mpr hsum.summable
  have hdecomp : exp t = (∑ k ∈ Finset.range (D + 1), t ^ k / (k.factorial : ℝ)) +
      ∑' j : ℕ, t ^ (j + (D + 1)) / ((j + (D + 1)).factorial : ℝ) := by
    rw [← hsplit]
    exact (hsum.summable.sum_add_tsum_nat_add (D + 1)).symm
  have hshift_sum : Summable (fun j : ℕ => (t / ((D : ℝ) + 1)) * (t ^ (j + D) / ((j + D).factorial : ℝ))) :=
    ((summable_nat_add_iff D).mpr hsum.summable).mul_left _
  have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have htail_le : (∑' j : ℕ, t ^ (j + (D + 1)) / ((j + (D + 1)).factorial : ℝ)) ≤
      (t / ((D : ℝ) + 1)) * exp t := by
    have hpt : ∀ j : ℕ, t ^ (j + (D + 1)) / ((j + (D + 1)).factorial : ℝ) ≤
        (t / ((D : ℝ) + 1)) * (t ^ (j + D) / ((j + D).factorial : ℝ)) := fun j => by
      have hfac_eq : ((j + (D + 1)).factorial : ℝ) = ((j + D + 1 : ℕ) : ℝ) * ((j + D).factorial : ℝ) := by
        rw [show j + (D + 1) = (j + D) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hfac_ge : ((D : ℝ) + 1) * ((j + D).factorial : ℝ) ≤ ((j + (D + 1)).factorial : ℝ) := by
        rw [hfac_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        push_cast; linarith
      have hpow : t ^ (j + (D + 1)) = t * t ^ (j + D) := by
        rw [show j + (D + 1) = (j + D) + 1 by omega, pow_succ]; ring
      rw [hpow]
      calc t * t ^ (j + D) / ((j + (D + 1)).factorial : ℝ)
          ≤ t * t ^ (j + D) / (((D : ℝ) + 1) * ((j + D).factorial : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos hD_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))) hfac_ge
        _ = (t / ((D : ℝ) + 1)) * (t ^ (j + D) / ((j + D).factorial : ℝ)) := by
              rw [div_mul_div_comm]
    have hle1 := htail_sum.tsum_le_tsum hpt hshift_sum
    rw [tsum_mul_left] at hle1
    have hshift_le_exp : (∑' j : ℕ, t ^ (j + D) / ((j + D).factorial : ℝ)) ≤ exp t := by
      have hd2 := hsum.summable.sum_add_tsum_nat_add D
      have hfin_nn : 0 ≤ ∑ k ∈ Finset.range D, t ^ k / (k.factorial : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith [hd2, hsplit]
    exact hle1.trans (mul_le_mul_of_nonneg_left hshift_le_exp (div_nonneg ht hD_pos.le))
  have hhalf : (t / ((D : ℝ) + 1)) * exp t ≤ exp t / 2 := by
    have htr : t / ((D : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hD_pos).mpr (by linarith)
    nlinarith [exp_pos t]
  linarith

/-- Weighted inverse fourth moment bound (Equation (8) of
`docs/ym/wightman/stress-angular.md`):
for any finite measure `ν` (representing `|p|² dμ`) and positive measurable `s` satisfying
`ν {ω | s ω ≤ z} ≤ ENNReal.ofReal (C_m * (K * z)^q) * ν univ` for `0 < z < K⁻¹`
with `K > 0` and `q > 4`, layer-cake integration yields
`∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ 4) ∂ν ≤ ENNReal.ofReal (K⁴ * (1 + 4 C_m / (q - 4))) * ν univ`. -/
theorem weighted_inverse_moment_4 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {s : Ω → ℝ} {K C_m q : ℝ}
    (hs_meas : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    (hK : 0 < K) (hCm : 0 ≤ C_m) (hq : 4 < q)
    (htail : ∀ z : ℝ, 0 < z → z < K⁻¹ →
      ν {ω | s ω ≤ z} ≤ ENNReal.ofReal (C_m * (K * z) ^ q) * ν univ) :
    ∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ 4) ∂ν ≤
      ENNReal.ofReal (K ^ 4 * (1 + 4 * C_m / (q - 4))) * ν univ := by
  have hq4 : 0 < q - 4 := sub_pos.mpr hq
  have hf_meas : Measurable (fun ω => (s ω)⁻¹) := hs_meas.inv
  have hf_nn : 0 ≤ᵐ[ν] (fun ω => (s ω)⁻¹) := Eventually.of_forall fun ω => (inv_pos.mpr (hs_pos ω)).le
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul ν hf_nn hf_meas.aemeasurable
    (g := fun t : ℝ => 4 * t ^ ((4 : ℝ) - 1))
    (fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by norm_num) (rpow_nonneg ht.le _))
  have hrew : (∫⁻ ω, ENNReal.ofReal ((s ω)⁻¹ ^ 4) ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ), ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)) := by
    rw [← hlc]
    refine lintegral_congr fun ω => ?_
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  rw [hrew]
  have hunion : Ioi (0 : ℝ) = Ioc 0 K ∪ Ioi K := (Ioc_union_Ioi_eq_Ioi hK.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) K) (Ioi K) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : (∫⁻ t in Ioc (0 : ℝ) K,
      ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1))) ≤
      ENNReal.ofReal (K ^ 4) * ν univ := by
    calc (∫⁻ t in Ioc (0 : ℝ) K,
          ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)))
        ≤ ∫⁻ t in Ioc (0 : ℝ) K, ν univ * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
            gcongr; exact subset_univ _
      _ = ν univ * ∫⁻ t in Ioc (0 : ℝ) K, ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)) :=
            lintegral_const_mul' _ _ (measure_ne_top ν univ)
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..K, 4 * t ^ ((4 : ℝ) - 1)) * ν univ := by
            rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal]
            · rw [intervalIntegral.integral_of_le hK.le]
            · have hint : IntervalIntegrable (fun t : ℝ => 4 * t ^ ((4 : ℝ) - 1)) volume 0 K :=
                (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp hint
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact mul_nonneg (by norm_num) (rpow_nonneg ht.1.le _)
      _ = ENNReal.ofReal (K ^ 4) * ν univ := by
            congr 2
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
            norm_num
            ring
  have hpart2 : (∫⁻ t in Ioi K,
      ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1))) ≤
      ENNReal.ofReal (K ^ 4 * (4 * C_m / (q - 4))) * ν univ := by
    have hpt : ∀ t ∈ Ioi K,
        ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)) ≤
        ν univ * ENNReal.ofReal ((4 * C_m * K ^ q) * t ^ (4 - q - 1)) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hK ht
      have hz_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
      have hz_lt : t⁻¹ < K⁻¹ := inv_strictAnti₀ hK ht
      have hset : {ω | t ≤ (s ω)⁻¹} = {ω | s ω ≤ t⁻¹} := by
        ext ω; simp only [mem_ofPred_eq, le_inv_comm₀ ht_pos (hs_pos ω)]
      rw [hset]
      calc ν {ω | s ω ≤ t⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1))
          ≤ (ENNReal.ofReal (C_m * (K * t⁻¹) ^ q) * ν univ) *
            ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)) := by
              gcongr; exact htail t⁻¹ hz_pos hz_lt
        _ = ν univ * (ENNReal.ofReal (C_m * (K * t⁻¹) ^ q) *
            ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1))) := by ring
        _ = ν univ * ENNReal.ofReal ((C_m * (K * t⁻¹) ^ q) * (4 * t ^ ((4 : ℝ) - 1))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hCm (rpow_nonneg (by positivity) _))]
        _ = ν univ * ENNReal.ofReal ((4 * C_m * K ^ q) * t ^ (4 - q - 1)) := by
            congr 2
            rw [Real.mul_rpow hK.le hz_pos.le, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
            have hpow : t ^ (-q) * t ^ ((4 : ℝ) - 1) = t ^ (4 - q - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            calc C_m * (K ^ q * t ^ (-q)) * (4 * t ^ ((4 : ℝ) - 1))
                = (4 * C_m * K ^ q) * (t ^ (-q) * t ^ ((4 : ℝ) - 1)) := by ring
              _ = (4 * C_m * K ^ q) * t ^ (4 - q - 1) := by rw [hpow]
    calc (∫⁻ t in Ioi K,
          ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)))
        ≤ ∫⁻ t in Ioi K, ν univ * ENNReal.ofReal ((4 * C_m * K ^ q) * t ^ (4 - q - 1)) :=
            setLIntegral_mono' measurableSet_Ioi hpt
      _ = ν univ * ∫⁻ t in Ioi K, ENNReal.ofReal ((4 * C_m * K ^ q) * t ^ (4 - q - 1)) :=
            lintegral_const_mul' _ _ (measure_ne_top ν univ)
      _ = ENNReal.ofReal (∫ t in Ioi K, (4 * C_m * K ^ q) * t ^ (4 - q - 1)) * ν univ := by
            rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal]
            · exact (integrableOn_Ioi_rpow_of_lt (by linarith : 4 - q - 1 < -1) hK).const_mul _
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (by positivity) (rpow_nonneg (lt_trans hK ht).le _)
      _ = ENNReal.ofReal (K ^ 4 * (4 * C_m / (q - 4))) * ν univ := by
            congr 2
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : 4 - q - 1 < -1) hK]
            have hsub : 4 - q - 1 + 1 = -(q - 4) := by ring
            rw [hsub]
            have hpow : K ^ q * K ^ (-(q - 4)) = K ^ 4 := by
              rw [← Real.rpow_add hK, show q + -(q - 4) = ((4 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
            calc 4 * C_m * K ^ q * (-K ^ (-(q - 4)) / -(q - 4))
                = (K ^ q * K ^ (-(q - 4))) * (4 * C_m / (q - 4)) := by field_simp [hq4.ne']
              _ = K ^ 4 * (4 * C_m / (q - 4)) := by rw [hpow]
  calc (∫⁻ t in Ioc (0 : ℝ) K,
        ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1))) +
       (∫⁻ t in Ioi K,
        ν {ω | t ≤ (s ω)⁻¹} * ENNReal.ofReal (4 * t ^ ((4 : ℝ) - 1)))
      ≤ ENNReal.ofReal (K ^ 4) * ν univ +
        ENNReal.ofReal (K ^ 4 * (4 * C_m / (q - 4))) * ν univ := add_le_add hpart1 hpart2
    _ = (ENNReal.ofReal (K ^ 4) + ENNReal.ofReal (K ^ 4 * (4 * C_m / (q - 4)))) * ν univ :=
        (add_mul _ _ _).symm
    _ = ENNReal.ofReal (K ^ 4 * (1 + 4 * C_m / (q - 4))) * ν univ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- Equation (7) assembly (`docs/ym/wightman/stress-angular.md` §5):
given `N = ∑_e E[B_e]`, `W_avg = E[∑_e B_e / (s_i² s_j²)] ≤ C_L · L⁴ · N` (from AM-GM
`s_i⁻² s_j⁻² ≤ (s_i⁻⁴ + s_j⁻⁴)/2`, polynomial approximation `p_{e,i}` with error `√(N/n)`,
and Equation (8)), and the Cauchy–Schwarz inequality `N² ≤ (c₀⁻¹ E[loss]) · W_avg`,
we obtain `E[loss] ≥ (c₀ / C_L) · L⁻⁴ · N`. -/
theorem stress_gradient_loss_bound {N W_avg loss_avg c₀ C_L L : ℝ}
    (hN : 0 ≤ N) (hc₀ : 0 < c₀) (hCL : 0 < C_L) (hL : 0 < L)
    (hloss_nn : 0 ≤ loss_avg)
    (hW_le : W_avg ≤ C_L * L ^ 4 * N)
    (hcs : c₀ * N ^ 2 ≤ loss_avg * W_avg) :
    (c₀ / C_L) * L⁻¹ ^ 4 * N ≤ loss_avg := by
  by_cases hN0 : N = 0
  · rw [hN0, mul_zero]; exact hloss_nn
  have hN_pos : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
  have h1 : c₀ * N ^ 2 ≤ loss_avg * (C_L * L ^ 4 * N) :=
    hcs.trans (mul_le_mul_of_nonneg_left hW_le hloss_nn)
  have h2 : c₀ * N ≤ loss_avg * (C_L * L ^ 4) := by
    nlinarith
  have hden : 0 < C_L * L ^ 4 := by positivity
  calc (c₀ / C_L) * L⁻¹ ^ 4 * N
      = (c₀ * N) / (C_L * L ^ 4) := by rw [inv_pow]; field_simp [hCL.ne', hL.ne']
    _ ≤ loss_avg := (div_le_iff₀ hden).mpr h2

/-! ## §6. Exact SU(2) class-function multiplier -/

/-- Exact SU(2) class-function multiplier (`docs/ym/wightman/stress-angular.md` §6):
for any `l : ℕ` and `δ ≠ 0`,
`(l + 1)⁻¹ ∑_{j=0}^l exp((l - 2 j) δ) = sinh((l + 1) δ) / ((l + 1) sinh δ)`. -/
theorem su2_class_multiplier (l : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    ((l + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (l + 1), exp (((l : ℝ) - 2 * (j : ℝ)) * δ) =
      Real.sinh (((l + 1 : ℕ) : ℝ) * δ) / (((l + 1 : ℕ) : ℝ) * Real.sinh δ) := by
  have hsinh_ne : Real.sinh δ ≠ 0 := by
    intro h0; exact hδ (Real.sinh_eq_zero.mp h0)
  have hl_ne : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  -- Telescope `(exp δ - exp(-δ)) * ∑_{j=0}^l exp((l - 2 j) δ) = exp((l + 1) δ) - exp(-(l + 1) δ)`
  have htele : (2 * Real.sinh δ) * ∑ j ∈ Finset.range (l + 1), exp (((l : ℝ) - 2 * (j : ℝ)) * δ) =
      2 * Real.sinh (((l + 1 : ℕ) : ℝ) * δ) := by
    have h2s : 2 * Real.sinh δ = exp δ - exp (-δ) := by rw [Real.sinh_eq]; ring
    have h2sl : 2 * Real.sinh (((l + 1 : ℕ) : ℝ) * δ) =
        exp (((l + 1 : ℕ) : ℝ) * δ) - exp (-(((l + 1 : ℕ) : ℝ) * δ)) := by
      rw [Real.sinh_eq]; ring
    rw [h2s, h2sl, Finset.mul_sum]
    have hterm : ∀ j : ℕ, (exp δ - exp (-δ)) * exp (((l : ℝ) - 2 * (j : ℝ)) * δ) =
        exp (((l : ℝ) + 1 - 2 * (j : ℝ)) * δ) - exp (((l : ℝ) + 1 - 2 * ((j + 1 : ℕ) : ℝ)) * δ) := by
      intro j
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    simp_rw [hterm]
    -- Reverse telescoping: `∑_{j=0}^l (f(j) - f(j+1)) = f(0) - f(l+1)`
    have hsum_sub : ∀ n : ℕ, ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := fun n f => by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum_sub (l + 1) (fun j => exp (((l : ℝ) + 1 - 2 * (j : ℝ)) * δ))]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  field_simp [hl_ne, hsinh_ne]
  linarith

end YMMassGap.StressAngular
