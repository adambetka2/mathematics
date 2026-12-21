import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic GTG Identities & Inequalities: Bridge Information, Calibration, Circuits,
# Local Cleaning, Energy Filter, and Wilson Flow Projection

Formalizes the paper-level analytic estimates across six Wightman GTG notes:
- `docs/ym/wightman/gtg-bridge-information.md`: two-half bridge kernel difference identity (5),
  weighted `L¹`–KL bound via Pinsker–Hellinger, Markov spectral bound `λ^{2j}(1 - λ^{2s}) ≤ s/(j+1)`,
  Lagrange `L₀` product bound, and Taylor exponential remainder bound;
- `docs/ym/wightman/gtg-calibration.md`: pressure difference algebra (2), scaling criterion limits
  (`80 d`, `20 d`, `+∞`, `0`), and dyadic ring decay sum `∑ (2^{-j})^5 (1 + 2^{-j} n)^{-6} ≤ 256 / (1 + n)^5`;
- `docs/ym/wightman/gtg-circuits.md`: Chebyshev squared identity `2 T_k² = 1 + T_{2k}`,
  reflection-walk spectral fiber `(R₁ R₀)^k_{00} = T_k(2p - 1)`, concave chord/tangent comparison (3),
  generating function identity (4) & gain limit `(e^{ah} - 1)/(e^{hE} - 1)`, shell density derivative,
  and Jacobi optimal residual upper bound `R_j(z) ≤ exp(2 √S)`;
- `docs/ym/wightman/gtg-cleaning.md`: one-slice `L¹` vs `L²` density bound, transverse Gaussian
  canonical state covariance/variance & Eq. (4) algebra, Gaussian determinant `c_s > 0`, and
  Chebyshev two-state separation Eq. (7);
- `docs/ym/wightman/gtg-energy-filter.md`: `√(u² + r²) ≤ u + 2`, dyadic sinc-block exponential decay,
  cumulative mass transfer `ν_low ≥ F_t / 4`, and mutual information integral bound Eq. (6);
- `docs/ym/wightman/gtg-flow-projection.md`: variance constants Eq. (1), resolvent identity
  `T - Π = -T (M - 1) Π`, binomial averaging norm bounds `15` & `16` Eq. (3), disjoint-axis Fourier
  mode vanishing Eq. (6), and conditional-independence orthogonal projection inequalities.
-/

namespace YMMassGap.GTGBridgeCircuitsFilter

open Filter Topology BigOperators
open scoped RealInnerProductSpace Matrix

/-- Explicit inverse hyperbolic cosine on `[1, ∞)`. -/
noncomputable def arcosh (x : ℝ) : ℝ := Real.log (x + √(x ^ 2 - 1))

private lemma arcosh_one : arcosh 1 = 0 := by
  simp [arcosh]

private lemma arcosh_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcosh x := by
  unfold arcosh
  apply Real.log_nonneg
  have hnn : 0 ≤ √(x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

private lemma cosh_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcosh x) = x := by
  unfold arcosh
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq : √(x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt h1
  have hpos : 0 < x + √(x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : (x + √(x ^ 2 - 1))⁻¹ = x - √(x ^ 2 - 1) := by
    have hmul : (x + √(x ^ 2 - 1)) * (x - √(x ^ 2 - 1)) = 1 := by nlinarith [hsq]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv]; ring

private lemma hasDerivAt_arcosh {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcosh (1 / √(x ^ 2 - 1)) x := by
  have hsub : 0 < x ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hsub
  have hsum_pos : 0 < x + √(x ^ 2 - 1) := by linarith
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const 1)
  have h2 : HasDerivAt (fun y : ℝ => √(y ^ 2 - 1)) (2 * x / (2 * √(x ^ 2 - 1))) x :=
    h1.sqrt hsub.ne'
  have h3 : HasDerivAt (fun y : ℝ => y + √(y ^ 2 - 1)) (1 + 2 * x / (2 * √(x ^ 2 - 1))) x :=
    (hasDerivAt_id' x).add h2
  have h4 := h3.log hsum_pos.ne'
  refine h4.congr_deriv ?_
  field_simp [hsqrt_pos.ne', hsum_pos.ne']
  ring

/-! ## §1. Wilson Bridge Information (`gtg-bridge-information.md`) -/

/-- Bridge information identities and inequalities (`docs/ym/wightman/gtg-bridge-information.md` §§1, 3):
1. Two-half bridge kernel difference identity Eq. (5) on a finite reversible chain;
2. Weighted `L¹`–KL inequality: `(∑ |a u_x - b v_x|)² ≤ 2 (a - b)² + 8 a b KL(u ‖ v)`;
3. Spectral decay bound: `λ^{2j} (1 - λ^{2s}) ≤ s / (j + 1)` for `0 ≤ λ ≤ 1`;
4. Lagrange basis `L₀(x) ∈ [0, 1]` for `|x| ≤ 1/4` and Taylor exponential remainder bound
   `(p v E₀)^{p+1} / (p+1)! · exp(-(m - p v) E₀) ≤ exp(-m E₀ / 2) · (4 p v / m)^{p+1}`. -/
theorem bridge_info_tv_kl_and_lagrange {Ω : Type*} [Fintype Ω] :
    (∀ (π : Ω → ℝ) (q_j q_mj q_2s : Ω → Ω → ℝ) (x y : Ω),
      (∀ v, ∑ v' : Ω, q_2s v v' * π v' = 1) →
      (∀ v v', q_2s v v' = q_2s v' v) →
      (1 / 2 : ℝ) * ∑ v : Ω, ∑ v' : Ω,
          (q_j x v - q_j x v') * (q_mj y v - q_mj y v') * q_2s v v' * π v * π v' =
        (∑ v : Ω, q_j x v * q_mj y v * π v) -
        (∑ v : Ω, ∑ v' : Ω, q_j x v * q_2s v v' * q_mj y v' * π v * π v')) ∧
    (∀ {a b : ℝ} (u v : Ω → ℝ), 0 ≤ a → 0 ≤ b →
      (∀ x, 0 < u x) → (∀ x, 0 < v x) →
      ∑ x : Ω, u x = 1 → ∑ x : Ω, v x = 1 →
      (∑ x : Ω, |a * u x - b * v x|) ^ 2 ≤
        2 * (a - b) ^ 2 + 8 * a * b * ∑ x : Ω, u x * Real.log (u x / v x)) ∧
    (∀ {lam : ℝ} (j s : ℕ), 0 ≤ lam → lam ≤ 1 →
      lam ^ (2 * j) * (1 - lam ^ (2 * s)) ≤ (s : ℝ) / ((j : ℝ) + 1)) ∧
    (∀ (p : ℕ) {x : ℝ}, |x| ≤ 1 / 4 →
      0 ≤ ∏ j ∈ Finset.range p, (1 - x ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) ∧
      ∏ j ∈ Finset.range p, (1 - x ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1) ∧
    (∀ (p : ℕ) {m v E₀ : ℝ}, 0 < m → 0 ≤ E₀ → 0 ≤ v → (p : ℝ) * v ≤ m / 4 →
      ((p : ℝ) * v * E₀) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) *
        Real.exp (-(m - (p : ℝ) * v) * E₀) ≤
      Real.exp (-(m * E₀) / 2) * (4 * (p : ℝ) * v / m) ^ (p + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π q_j q_mj q_2s x y hrow hsym
    have hexpand : ∀ v v' : Ω,
        (q_j x v - q_j x v') * (q_mj y v - q_mj y v') * q_2s v v' * π v * π v' =
          q_j x v * q_mj y v * π v * (q_2s v v' * π v') +
          q_j x v' * q_mj y v' * π v' * (q_2s v' v * π v) -
          q_j x v * q_2s v v' * q_mj y v' * π v * π v' -
          q_j x v' * q_2s v' v * q_mj y v * π v' * π v := fun v v' => by
      rw [hsym v' v]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ v : Ω, ∑ v' : Ω, q_j x v * q_mj y v * π v * (q_2s v v' * π v') =
        ∑ v : Ω, q_j x v * q_mj y v * π v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hrow v, mul_one]
    have h2 : ∑ v : Ω, ∑ v' : Ω, q_j x v' * q_mj y v' * π v' * (q_2s v' v * π v) =
        ∑ v' : Ω, q_j x v' * q_mj y v' * π v' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [← Finset.mul_sum, hrow v', mul_one]
    have h3 : ∑ v : Ω, ∑ v' : Ω, q_j x v' * q_2s v' v * q_mj y v * π v' * π v =
        ∑ v : Ω, ∑ v' : Ω, q_j x v * q_2s v v' * q_mj y v' * π v * π v' := by
      rw [Finset.sum_comm]
    rw [h1, h2, h3]; ring
  · intro a b u v ha hb hu hv hsu hsv
    -- First prove Pinsker-Hellinger: `(∑ |u_x - v_x|)² ≤ 4 KL(u ‖ v)`
    have hpinsker : (∑ x : Ω, |u x - v x|) ^ 2 ≤ 4 * ∑ x : Ω, u x * Real.log (u x / v x) := by
      have hfac : ∀ x : Ω, |u x - v x| = |√(u x) - √(v x)| * (√(u x) + √(v x)) := fun x => by
        have hdiff : u x - v x = (√(u x) - √(v x)) * (√(u x) + √(v x)) := by
          have h1 := Real.sq_sqrt (hu x).le
          have h2 := Real.sq_sqrt (hv x).le
          nlinarith
        rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hcs : (∑ x : Ω, |u x - v x|) ^ 2 ≤
          (∑ x : Ω, (√(u x) - √(v x)) ^ 2) * (∑ x : Ω, (√(u x) + √(v x)) ^ 2) := by
        calc (∑ x : Ω, |u x - v x|) ^ 2
            = (∑ x : Ω, |√(u x) - √(v x)| * (√(u x) + √(v x))) ^ 2 := by
                congr 1; exact Finset.sum_congr rfl fun x _ => hfac x
          _ ≤ (∑ x : Ω, |√(u x) - √(v x)| ^ 2) * (∑ x : Ω, (√(u x) + √(v x)) ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq ..
          _ = (∑ x : Ω, (√(u x) - √(v x)) ^ 2) * (∑ x : Ω, (√(u x) + √(v x)) ^ 2) := by
                simp only [sq_abs]
      have hplus : ∑ x : Ω, (√(u x) + √(v x)) ^ 2 ≤ 4 := by
        calc ∑ x : Ω, (√(u x) + √(v x)) ^ 2
            ≤ ∑ x : Ω, (2 * u x + 2 * v x) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have h1 := Real.sq_sqrt (hu x).le
              have h2 := Real.sq_sqrt (hv x).le
              have h3 : 0 ≤ (√(u x) - √(v x)) ^ 2 := sq_nonneg _
              nlinarith
          _ = 2 * (∑ x : Ω, u x) + 2 * (∑ x : Ω, v x) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 4 := by rw [hsu, hsv]; ring
      have hhell : ∑ x : Ω, (√(u x) - √(v x)) ^ 2 ≤ ∑ x : Ω, u x * Real.log (u x / v x) := by
        have hrew : ∑ x : Ω, (√(u x) - √(v x)) ^ 2 =
            ∑ x : Ω, (2 * u x * (1 - √(v x / u x)) + (v x - u x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h1 := Real.sq_sqrt (hu x).le
          have h2 := Real.sq_sqrt (hv x).le
          have h3 : u x * √(v x / u x) = √(u x) * √(v x) := by
            rw [Real.sqrt_div (hv x).le]
            have hup : √(u x) ≠ 0 := (Real.sqrt_pos.mpr (hu x)).ne'
            field_simp [hup]; rw [Real.sq_sqrt (hu x).le]; ring
          nlinarith
        rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsv, hsu, sub_self, add_zero]
        refine Finset.sum_le_sum fun x _ => ?_
        have hratio_pos : 0 < √(v x / u x) := Real.sqrt_pos.mpr (div_pos (hv x) (hu x))
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq : -2 * Real.log (√(v x / u x)) = Real.log (u x / v x) := by
          rw [Real.log_sqrt (div_nonneg (hv x).le (hu x).le), Real.log_div (hv x).ne' (hu x).ne',
            Real.log_div (hu x).ne' (hv x).ne']
          ring
        have h1 : 2 * (1 - √(v x / u x)) ≤ Real.log (u x / v x) := by linarith
        nlinarith [hu x]
      have hhell_nn : 0 ≤ ∑ x : Ω, (√(u x) - √(v x)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hplus_nn : 0 ≤ ∑ x : Ω, (√(u x) + √(v x)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ x : Ω, |u x - v x|) ^ 2
          ≤ (∑ x : Ω, (√(u x) - √(v x)) ^ 2) * (∑ x : Ω, (√(u x) + √(v x)) ^ 2) := hcs
        _ ≤ (∑ x : Ω, (√(u x) - √(v x)) ^ 2) * 4 := mul_le_mul_of_nonneg_left hplus hhell_nn
        _ ≤ (∑ x : Ω, u x * Real.log (u x / v x)) * 4 := by linarith
        _ = 4 * ∑ x : Ω, u x * Real.log (u x / v x) := by ring
    have hkl_nn : 0 ≤ ∑ x : Ω, u x * Real.log (u x / v x) := by nlinarith [sq_nonneg (∑ x : Ω, |u x - v x|)]
    rcases le_total b a with hba | hab
    · have hlin : ∑ x : Ω, |a * u x - b * v x| ≤ (a - b) + b * ∑ x : Ω, |u x - v x| := by
        calc ∑ x : Ω, |a * u x - b * v x|
            ≤ ∑ x : Ω, ((a - b) * u x + b * |u x - v x|) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hsp : a * u x - b * v x = (a - b) * u x + b * (u x - v x) := by ring
              rw [hsp]
              calc |(a - b) * u x + b * (u x - v x)|
                  ≤ |(a - b) * u x| + |b * (u x - v x)| := abs_add_le ..
                _ = (a - b) * u x + b * |u x - v x| := by
                    rw [abs_of_nonneg (mul_nonneg (by linarith) (hu x).le), abs_mul, abs_of_nonneg hb]
          _ = (a - b) * (∑ x : Ω, u x) + b * ∑ x : Ω, |u x - v x| := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (a - b) + b * ∑ x : Ω, |u x - v x| := by rw [hsu, mul_one]
      have hsq : (∑ x : Ω, |a * u x - b * v x|) ^ 2 ≤
          2 * (a - b) ^ 2 + 2 * b ^ 2 * (∑ x : Ω, |u x - v x|) ^ 2 := by
        have hnn : 0 ≤ ∑ x : Ω, |a * u x - b * v x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h1 := pow_le_pow_left₀ hnn hlin 2
        have h2 : 0 ≤ ((a - b) - b * ∑ x : Ω, |u x - v x|) ^ 2 := sq_nonneg _
        nlinarith
      have hb2 : b ^ 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg (∑ x : Ω, |u x - v x|)]
    · have hlin : ∑ x : Ω, |a * u x - b * v x| ≤ (b - a) + a * ∑ x : Ω, |u x - v x| := by
        calc ∑ x : Ω, |a * u x - b * v x|
            ≤ ∑ x : Ω, ((b - a) * v x + a * |u x - v x|) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hsp : a * u x - b * v x = -(b - a) * v x + a * (u x - v x) := by ring
              rw [hsp]
              calc |-(b - a) * v x + a * (u x - v x)|
                  ≤ |-(b - a) * v x| + |a * (u x - v x)| := abs_add_le ..
                _ = (b - a) * v x + a * |u x - v x| := by
                    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (hv x).le),
                      abs_mul, abs_of_nonneg ha]
          _ = (b - a) * (∑ x : Ω, v x) + a * ∑ x : Ω, |u x - v x| := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (b - a) + a * ∑ x : Ω, |u x - v x| := by rw [hsv, mul_one]
      have hsq : (∑ x : Ω, |a * u x - b * v x|) ^ 2 ≤
          2 * (a - b) ^ 2 + 2 * a ^ 2 * (∑ x : Ω, |u x - v x|) ^ 2 := by
        have hnn : 0 ≤ ∑ x : Ω, |a * u x - b * v x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h1 := pow_le_pow_left₀ hnn hlin 2
        have h2 : 0 ≤ ((b - a) - a * ∑ x : Ω, |u x - v x|) ^ 2 := sq_nonneg _
        nlinarith
      have ha2 : a ^ 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg (∑ x : Ω, |u x - v x|)]
  · intro lam j s hlam0 hlam1
    set x := lam ^ 2
    have hx0 : 0 ≤ x := sq_nonneg lam
    have hx1 : x ≤ 1 := by nlinarith
    have h1 : ∀ m : ℕ, 1 - x ^ m ≤ (m : ℝ) * (1 - x) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hxpow : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
        nlinarith
    have h2 : ∀ m : ℕ, ((m : ℝ) + 1) * x ^ m * (1 - x) ≤ 1 - x ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, pow_succ, pow_succ]
        have hxpow : x ^ m * x ≤ x ^ m := mul_le_of_le_one_right (pow_nonneg hx0 m) hx1
        have hxj1 : 0 ≤ x ^ m * (1 - x) := mul_nonneg (pow_nonneg hx0 m) (by linarith)
        have hfac : 0 ≤ ((m : ℝ) + 1) * (1 - x) := by nlinarith
        have hmul : ((m : ℝ) + 1) * (x ^ m * x) * (1 - x) ≤ ((m : ℝ) + 1) * x ^ m * (1 - x) := by
          have := mul_le_mul_of_nonneg_right hxpow hfac
          linarith
        have hpow_eq1 : x ^ (m + 1) = x ^ m * x := pow_succ x m
        nlinarith
    have hpow_eq : lam ^ (2 * j) * (1 - lam ^ (2 * s)) = x ^ j * (1 - x ^ s) := by
      dsimp [x]; rw [pow_mul, pow_mul]
    rw [hpow_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    have h3 : 1 - x ^ (j + 1) ≤ 1 := by linarith [pow_nonneg hx0 (j + 1)]
    have h4 : x ^ j * (1 - x ^ s) ≤ (s : ℝ) * (x ^ j * (1 - x)) := by
      have := mul_le_mul_of_nonneg_left (h1 s) (pow_nonneg hx0 j)
      linarith
    have h5 : (x ^ j * (1 - x ^ s)) * ((j : ℝ) + 1) ≤ (s : ℝ) * (((j : ℝ) + 1) * x ^ j * (1 - x)) := by
      nlinarith
    have h6 : (s : ℝ) * (((j : ℝ) + 1) * x ^ j * (1 - x)) ≤ (s : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left ((h2 j).trans h3) (Nat.cast_nonneg s)
    linarith
  · intro p x hx
    have hx2 : x ^ 2 ≤ 1 / 16 := by
      have := abs_le.mp hx; nlinarith
    have hfac : ∀ j : ℕ, 0 ≤ 1 - x ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 ∧
        1 - x ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := fun j => by
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hdiv : x ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact ⟨by linarith, by linarith [div_nonneg (sq_nonneg x) (sq_nonneg ((j + 1 : ℕ) : ℝ))]⟩
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg ih.1 (hfac p).1, (mul_le_of_le_one_left (hfac p).1 ih.2).trans (hfac p).2⟩
  · intro p m v E₀ hm hE₀ hv hpv
    have hterm : (m * E₀ / 4) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp (m * E₀ / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ m * E₀ / 4) (p + 2)
      have hmem : p + 1 ∈ Finset.range (p + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans hsum
    have hfac : ((p : ℝ) * v * E₀) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) =
        (4 * (p : ℝ) * v / m) ^ (p + 1) * ((m * E₀ / 4) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp [hm.ne']
    rw [hfac, mul_assoc]
    have hmul : (4 * (p : ℝ) * v / m) ^ (p + 1) *
        ((m * E₀ / 4) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) * Real.exp (-(m - (p : ℝ) * v) * E₀)) ≤
        (4 * (p : ℝ) * v / m) ^ (p + 1) *
        (Real.exp (m * E₀ / 4) * Real.exp (-(m - (p : ℝ) * v) * E₀)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
    refine hmul.trans ?_
    rw [← Real.exp_add, mul_comm (Real.exp (-(m * E₀) / 2))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith

/-! ## §2. Pressure Calibration Criterion & Dyadic Ring Decay (`gtg-calibration.md`) -/

/-- Pressure calibration algebra Eq. (2), scaling criterion limits (§1), and dyadic ring sum decay
(`docs/ym/wightman/gtg-calibration.md` §§1–2):
1. `81 Z(q, v_q, b_q) - Z(3 q, v_{3q}, b_{3q}) = 40 d log B + 81 q⁴ (v_q - v_{3q} - (3 d / 2) log(b_q / b_{3q}))`;
2. With `w = √H`, the pressure ratio tends to `80 d` and `20 d`; with `w = exp √(log H)`,
   `log(σ H) / √(log H) → +∞` and `√(log H) / log(σ H) → 0`;
3. For every `n ≥ 0` and `J : ℕ`, `∑_{j=0}^{J-1} (2^{-j})^5 (1 + 2^{-j} n)^{-6} ≤ 256 / (1 + n)^5`. -/
theorem calibration_pressure_criterion_and_algebra :
    (∀ (d q B c₀ I_F v_q v_3q b_q b_3q : ℝ), 0 < b_q → 0 < b_3q →
      let Z : ℝ → ℝ → ℝ → ℝ := fun r vr br =>
        r ^ 4 * (vr + c₀ - (3 * d / 2) * Real.log br - d * I_F) + (d / 2) * Real.log B
      81 * Z q v_q b_q - Z (3 * q) v_3q b_3q =
        40 * d * Real.log B + 81 * q ^ 4 * (v_q - v_3q - (3 * d / 2) * Real.log (b_q / b_3q))) ∧
    (∀ {d σ : ℝ}, 0 < d → 0 < σ →
      Tendsto (fun H : ℝ => (40 * d * Real.log (σ * H)) / Real.log (σ * √H)) atTop (𝓝 (80 * d)) ∧
      Tendsto (fun H : ℝ => (40 * d * Real.log (σ * √H)) / Real.log (σ * H)) atTop (𝓝 (20 * d)) ∧
      Tendsto (fun H : ℝ => Real.log (σ * H) / √(Real.log H)) atTop atTop ∧
      Tendsto (fun H : ℝ => √(Real.log H) / Real.log (σ * H)) atTop (𝓝 0)) ∧
    (∀ {n : ℝ} (J : ℕ), 0 ≤ n →
      ∑ j ∈ Finset.range J,
        ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 * (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤
      256 / (1 + n) ^ 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d q B c₀ I_F v_q v_3q b_q b_3q hbq hb3q Z
    dsimp [Z]
    rw [Real.log_div hbq.ne' hb3q.ne']
    ring
  · intro d σ _hd hσ
    have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hlog_inv : Tendsto (fun H : ℝ => (Real.log H)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    have hlogσ_div : Tendsto (fun H : ℝ => Real.log σ / Real.log H) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using hlog_inv.const_mul (Real.log σ)
    have hnum_div : Tendsto (fun H : ℝ => Real.log (σ * H) / Real.log H) atTop (𝓝 1) := by
      have hrew : ∀ᶠ H : ℝ in atTop, Real.log (σ * H) / Real.log H = 1 + Real.log σ / Real.log H := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
        rw [Real.log_mul hσ.ne' (by linarith), add_div, div_self hlogH]; ring
      rw [tendsto_congr' hrew]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlogσ_div
    have hden_div : Tendsto (fun H : ℝ => Real.log (σ * √H) / Real.log H) atTop (𝓝 (1 / 2)) := by
      have hrew : ∀ᶠ H : ℝ in atTop, Real.log (σ * √H) / Real.log H = 1 / 2 + Real.log σ / Real.log H := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hH0 : 0 < H := by linarith
        have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
        rw [Real.log_mul hσ.ne' (Real.sqrt_pos.mpr hH0).ne', Real.log_sqrt hH0.le, add_div]
        field_simp [hlogH]; ring
      rw [tendsto_congr' hrew]
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlogσ_div
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew : ∀ᶠ H : ℝ in atTop,
          (40 * d * Real.log (σ * H)) / Real.log (σ * √H) =
            40 * d * ((Real.log (σ * H) / Real.log H) / (Real.log (σ * √H) / Real.log H)) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
        field_simp [hlogH]
      rw [tendsto_congr' hrew]
      have hq : Tendsto (fun H : ℝ => 40 * d * ((Real.log (σ * H) / Real.log H) /
          (Real.log (σ * √H) / Real.log H))) atTop (𝓝 (40 * d * (1 / (1 / 2 : ℝ)))) :=
        (hnum_div.div hden_div (by norm_num)).const_mul (40 * d)
      rw [show 40 * d * (1 / (1 / 2 : ℝ)) = 80 * d by ring] at hq
      exact hq
    · have hrew : ∀ᶠ H : ℝ in atTop,
          (40 * d * Real.log (σ * √H)) / Real.log (σ * H) =
            40 * d * ((Real.log (σ * √H) / Real.log H) / (Real.log (σ * H) / Real.log H)) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hlogH : Real.log H ≠ 0 := (Real.log_pos hH).ne'
        field_simp [hlogH]
      rw [tendsto_congr' hrew]
      have hq : Tendsto (fun H : ℝ => 40 * d * ((Real.log (σ * √H) / Real.log H) /
          (Real.log (σ * H) / Real.log H))) atTop (𝓝 (40 * d * ((1 / 2 : ℝ) / 1))) :=
        (hden_div.div hnum_div one_ne_zero).const_mul (40 * d)
      rw [show 40 * d * ((1 / 2 : ℝ) / 1) = 20 * d by ring] at hq
      exact hq
    · have hsqrt_top : Tendsto (fun H : ℝ => √(Real.log H)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => by
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hlog_top (max b 0 ^ 2)
          refine ⟨M, fun H hH => ?_⟩
          have h1 : max b 0 ^ 2 ≤ Real.log H := hM H hH
          have h2 : max b 0 ≤ √(Real.log H) := by
            rw [← Real.sqrt_sq (le_max_right b 0)]
            exact Real.sqrt_le_sqrt h1
          exact (le_max_left b 0).trans h2
      have hrew : ∀ᶠ H : ℝ in atTop,
          Real.log (σ * H) / √(Real.log H) = (Real.log (σ * H) / Real.log H) * √(Real.log H) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hs : √(Real.log H) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos hH)).ne'
        field_simp [hs, (Real.log_pos hH).ne']
        rw [Real.sq_sqrt (Real.log_pos hH).le]
      rw [tendsto_congr' hrew]
      exact Filter.Tendsto.pos_mul_atTop zero_lt_one hnum_div hsqrt_top
    · have hinv_sqrt : Tendsto (fun H : ℝ => (√(Real.log H))⁻¹) atTop (𝓝 0) := by
        have hsq := hlog_inv.sqrt
        have hrew : ∀ᶠ H : ℝ in atTop, √((Real.log H)⁻¹) = (√(Real.log H))⁻¹ := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
          rw [Real.sqrt_inv]
        rw [← tendsto_congr' hrew]
        simpa [Real.sqrt_zero] using hsq
      have hrew : ∀ᶠ H : ℝ in atTop,
          √(Real.log H) / Real.log (σ * H) = (√(Real.log H))⁻¹ / (Real.log (σ * H) / Real.log H) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
        have hs : √(Real.log H) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos hH)).ne'
        field_simp [hs, (Real.log_pos hH).ne']
        rw [Real.sq_sqrt (Real.log_pos hH).le]
      rw [tendsto_congr' hrew]
      have hlim : Tendsto (fun H : ℝ => (√(Real.log H))⁻¹ / (Real.log (σ * H) / Real.log H)) atTop (𝓝 (0 / 1)) :=
        hinv_sqrt.div hnum_div one_ne_zero
      rw [zero_div] at hlim
      exact hlim
  · intro n J hn
    have hgeom32 : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 / 32 : ℝ) ^ j) ≤ 2 := fun m => by
      have h := geom_sum_eq (by norm_num : (1 / 32 : ℝ) ≠ 1) m
      rw [h]
      have hrew : ((1 / 32 : ℝ) ^ m - 1) / (1 / 32 - 1) = (32 / 31) * (1 - (1 / 32 : ℝ) ^ m) := by ring
      rw [hrew]
      have hnn : 0 ≤ (1 / 32 : ℝ) ^ m := by positivity
      linarith
    by_cases hn1 : n ≤ 1
    · have hsum : ∑ j ∈ Finset.range J,
          ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 * (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤
          ∑ j ∈ Finset.range J, ((1 / 32 : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 = (1 / 32 : ℝ) ^ j := by
          rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm j 5, pow_mul, one_div, inv_pow]
          norm_num
        rw [hpow]
        have hge1 : 1 ≤ 1 + (2 : ℝ) ^ (-(j : ℤ)) * n := by
          have : 0 ≤ (2 : ℝ) ^ (-(j : ℤ)) * n := by positivity
          linarith
        have hle1 : (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤ 1 := by
          rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
        exact mul_le_of_le_one_right (by positivity) hle1
      have hden : (1 + n) ^ 5 ≤ 32 := by
        have h1 : 1 + n ≤ 2 := by linarith
        calc (1 + n) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
          _ = 32 := by norm_num
      have hgoal : (2 : ℝ) ≤ 256 / (1 + n) ^ 5 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact (hsum.trans (hgeom32 J)).trans hgoal
    · push Not at hn1
      -- Pick `k : ℕ` with `2^k ≤ n < 2^(k + 1)`
      set k := Nat.log 2 ⌊n⌋₊
      have hfloor_pos : 1 ≤ ⌊n⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hk_le : (2 : ℝ) ^ k ≤ n := by
        have h1 : 2 ^ k ≤ ⌊n⌋₊ := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (⌊n⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      have hk_gt : n < (2 : ℝ) ^ (k + 1) := by
        have h1 : ⌊n⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊n⌋₊
        have h2 : (⌊n⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one n]
      -- Split `range J` into `j ≤ k` (bounded by `2^j / n^6`) and `j ≥ k + 1` (bounded by `(2^{-(j-k-1)})^5 / n^5`)
      have hpt : ∀ j ∈ Finset.range J,
          ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 * (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤
            (if j ≤ k then (2 : ℝ) ^ j / n ^ 6 else (1 / 32 : ℝ) ^ (j - (k + 1)) / n ^ 5) := fun j _ => by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
        split_ifs with hjk
        · have hge : ((2 : ℝ) ^ j)⁻¹ * n ≤ 1 + ((2 : ℝ) ^ j)⁻¹ * n := by linarith
          have hpos_a : 0 < ((2 : ℝ) ^ j)⁻¹ * n := by positivity
          have hinv : (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤ ((2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) := by
            rw [zpow_neg, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast,
              zpow_neg, zpow_natCast]
            exact inv_anti₀ (pow_pos hpos_a 6) (pow_le_pow_left₀ hpos_a.le hge 6)
          have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ 5)
          refine hmul.trans_eq ?_
          rw [zpow_neg, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
          have h2j : ((2 : ℝ) ^ j) ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne'
          field_simp [h2j, (by linarith : n ≠ 0)]
        · have hj_ge : k + 1 ≤ j := by omega
          have hge1 : 1 ≤ 1 + (2 : ℝ) ^ (-(j : ℤ)) * n := by
            have : 0 ≤ (2 : ℝ) ^ (-(j : ℤ)) * n := by positivity
            linarith
          have hle1 : (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤ 1 := by
            rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
          have hstep := mul_le_of_le_one_right (by positivity : 0 ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ 5) hle1
          refine hstep.trans ?_
          have hsplit : j = (k + 1) + (j - (k + 1)) := by omega
          have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 =
              ((2 : ℝ) ^ (k + 1))⁻¹ ^ 5 * (1 / 32 : ℝ) ^ (j - (k + 1)) := by
            conv_lhs => rw [hsplit]
            rw [zpow_neg, zpow_natCast, pow_add, mul_inv, mul_pow]
            congr 1
            rw [inv_pow, ← pow_mul, mul_comm _ 5, pow_mul, one_div, inv_pow]
            norm_num
          rw [hpow, show (1 / 32 : ℝ) ^ (j - (k + 1)) / n ^ 5 = (n ^ 5)⁻¹ * (1 / 32 : ℝ) ^ (j - (k + 1)) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hk_gt.le 5)
      have hsum1 : ∑ j ∈ (Finset.range J).filter (fun j => j ≤ k), (2 : ℝ) ^ j / n ^ 6 ≤ 2 / n ^ 5 := by
        have hsub : (Finset.range J).filter (fun j => j ≤ k) ⊆ Finset.range (k + 1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        calc ∑ j ∈ (Finset.range J).filter (fun j => j ≤ k), (2 : ℝ) ^ j / n ^ 6
            ≤ ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j / n ^ 6 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j) / n ^ 6 := (Finset.sum_div ..).symm
          _ = ((2 : ℝ) ^ (k + 1) - 1) / n ^ 6 := by
              rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
          _ ≤ (2 * n) / n ^ 6 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [pow_succ']; linarith
          _ = 2 / n ^ 5 := by field_simp [(by linarith : n ≠ 0)]
      have hsum2 : ∑ j ∈ (Finset.range J).filter (fun j => ¬ j ≤ k),
          (1 / 32 : ℝ) ^ (j - (k + 1)) / n ^ 5 ≤ 2 / n ^ 5 := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsum_img : ∑ j ∈ (Finset.range J).filter (fun j => ¬ j ≤ k),
            (1 / 32 : ℝ) ^ (j - (k + 1)) ≤ ∑ m ∈ Finset.range J, (1 / 32 : ℝ) ^ m := by
          have hinj : Set.InjOn (fun j => j - (k + 1)) ((Finset.range J).filter (fun j => ¬ j ≤ k)) := by
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at hab
            omega
          have hsub : ((Finset.range J).filter (fun j => ¬ j ≤ k)).image (fun j => j - (k + 1)) ⊆
              Finset.range J := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        exact hsum_img.trans (hgeom32 J)
      have htot : ∑ j ∈ Finset.range J,
          ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 * (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ) ≤ 4 / n ^ 5 := by
        calc ∑ j ∈ Finset.range J,
              ((2 : ℝ) ^ (-(j : ℤ))) ^ 5 * (1 + (2 : ℝ) ^ (-(j : ℤ)) * n) ^ (-6 : ℤ)
            ≤ ∑ j ∈ Finset.range J,
                (if j ≤ k then (2 : ℝ) ^ j / n ^ 6 else (1 / 32 : ℝ) ^ (j - (k + 1)) / n ^ 5) :=
              Finset.sum_le_sum hpt
          _ = (∑ j ∈ (Finset.range J).filter (fun j => j ≤ k), (2 : ℝ) ^ j / n ^ 6) +
              (∑ j ∈ (Finset.range J).filter (fun j => ¬ j ≤ k), (1 / 32 : ℝ) ^ (j - (k + 1)) / n ^ 5) :=
              Finset.sum_ite ..
          _ ≤ 2 / n ^ 5 + 2 / n ^ 5 := add_le_add hsum1 hsum2
          _ = 4 / n ^ 5 := by ring
      refine htot.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1n : (1 + n) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      rw [mul_pow] at h1n
      nlinarith [pow_pos (by linarith : 0 < n) 5]

/-! ## §3. Reflected Walk Circuits, Chebyshev Generating Function & Jacobi Residual (`gtg-circuits.md`) -/

/-- Chebyshev reflection walk, concave chord/tangent bounds Eq. (3), generating function Eq. (4),
shell density monotonicity, and Jacobi optimal residual upper bound (`docs/ym/wightman/gtg-circuits.md` §§1–4):
1. `2 T_k(x)² = 1 + T_{2k}(x)`;
2. Reflection-walk spectral fiber: for `p ∈ [0, 1]`, `(R₁ R₀)^k_{00} = T_k(2 p - 1)`;
3. Concave chord/tangent comparison Eq. (3): for `0 ≤ E ≤ a`,
   `G - (G/a) E ≤ 2 k arcosh(e^{h(a-E)/2}) ≤ G - τ E` and
   `(1/2) e^{G - (G/a) E} ≤ cosh(2 k arcosh(e^{h(a-E)/2})) ≤ e^{G - τ E}`;
4. Chebyshev generating function Eq. (4) & return-gain limit `(e^{ah} - 1)/(e^{hE} - 1)` as `r → 1`;
5. Shell density derivative `d/dr [r⁵ (1 - sin r / r)] = r⁴ (4(1 - sin r / r) + (1 - cos r)) ≥ 0`;
6. Jacobi series upper bound `R_j(z) ≤ exp(2 √S)` for `z ≥ 1`, `α ≥ 0`, `j ≤ k` (and `R_j(1) = 1`). -/
theorem circuits_chebyshev_reflection_and_jacobi :
    (∀ (k : ℕ) (x : ℝ),
      2 * ((Polynomial.Chebyshev.T ℝ k).eval x) ^ 2 =
        1 + (Polynomial.Chebyshev.T ℝ (2 * k)).eval x) ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      let J0 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
      let J1 : Matrix (Fin 2) (Fin 1) ℝ := !![√p; √(1 - p)]
      let R0 : Matrix (Fin 2) (Fin 2) ℝ := 2 • (J0 * J0ᵀ) - 1
      let R1 : Matrix (Fin 2) (Fin 2) ℝ := 2 • (J1 * J1ᵀ) - 1
      ∀ k : ℕ, ((R1 * R0) ^ k) 0 0 = (Polynomial.Chebyshev.T ℝ k).eval (2 * p - 1)) ∧
    (∀ {a h E : ℝ} {k : ℕ}, 0 < a → 0 < h → 1 ≤ k → 0 ≤ E → E ≤ a →
      let G := 2 * (k : ℝ) * arcosh (Real.exp (a * h / 2))
      let τ := (k : ℝ) * h / √(1 - Real.exp (-(a * h)))
      let φ := 2 * (k : ℝ) * arcosh (Real.exp (h * (a - E) / 2))
      G - (G / a) * E ≤ φ ∧ φ ≤ G - τ * E ∧
      (1 / 2 : ℝ) * Real.exp (G - (G / a) * E) ≤ Real.cosh φ ∧
      Real.cosh φ ≤ Real.exp (G - τ * E)) ∧
    ((∀ {r p a h : ℝ}, 0 < r → r < 1 → 0 ≤ p → p ≤ 1 → 0 < a → 0 < h →
        let A_r := (1 - r) ^ 2 + 4 * r * (1 - p)
        let X' := 2 * Real.exp (a * h) * p - 1
        let q := 4 * r * (Real.exp (a * h) - 1) * p / A_r
        q < 1 →
        (1 - r * X') / (1 - 2 * r * X' + r ^ 2) =
          1 / 2 + ((1 - r ^ 2) / (2 * A_r)) * (1 / (1 - q))) ∧
     (∀ {E a h : ℝ}, 0 < E → 0 < a → 0 < h →
        Tendsto (fun r : ℝ =>
            4 * r * (Real.exp (a * h) - 1) * Real.exp (-(h * E)) /
              ((1 - r) ^ 2 + 4 * r * (1 - Real.exp (-(h * E)))))
          (𝓝 1) (𝓝 ((Real.exp (a * h) - 1) / (Real.exp (h * E) - 1))))) ∧
    (∀ {r : ℝ}, 0 < r →
      HasDerivAt (fun x : ℝ => x ^ 5 * (1 - Real.sin x / x))
        (r ^ 4 * (4 * (1 - Real.sin r / r) + (1 - Real.cos r))) r ∧
      0 ≤ r ^ 4 * (4 * (1 - Real.sin r / r) + (1 - Real.cos r))) ∧
    (∀ (j k : ℕ) {z α : ℝ}, j ≤ k → 1 ≤ z → 0 ≤ α →
      let R : ℝ → ℝ := fun w =>
        ∑ l ∈ Finset.range (j + 1), ((w - 1) ^ l / ((Nat.factorial l : ℝ) ^ 2)) *
          ∏ i ∈ Finset.range l, (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + α + (i : ℝ)))
      R 1 = 1 ∧ R z ≤ Real.exp (2 * √((z - 1) * (k : ℝ) * ((k : ℝ) + α)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x
    have hmul : Polynomial.Chebyshev.T ℝ (2 * (k : ℤ)) =
        (Polynomial.Chebyshev.T ℝ 2).comp (Polynomial.Chebyshev.T ℝ k) :=
      Polynomial.Chebyshev.T_mul ℝ 2 k
    have hev := congr_arg (Polynomial.eval x) hmul
    rw [Polynomial.eval_comp, Polynomial.Chebyshev.T_two] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
    linarith
  · intro p hp0 hp1 J0 J1 R0 R1 k
    set θ := Real.arccos (2 * p - 1)
    have hcos : Real.cos θ = 2 * p - 1 := Real.cos_arccos (by linarith) (by linarith)
    have hsin : Real.sin θ = 2 * √(p * (1 - p)) := by
      rw [Real.sin_arccos]
      have h1 : 1 - (2 * p - 1) ^ 2 = 4 * (p * (1 - p)) := by ring
      rw [h1, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hrot : R1 * R0 = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R0, R1, J0, J1, hcos, hsin, Matrix.mul_apply, Matrix.vecHead, Function.swap, Fin.sum_univ_two]
      · rw [← mul_assoc (√p) 2 (√p), mul_comm (√p) 2, mul_assoc, Real.mul_self_sqrt hp0]; ring
      · rw [Real.sqrt_mul hp0]; ring
      · rw [Real.sqrt_mul hp0]; ring
      · rw [← mul_assoc (√(1 - p)) 2 (√(1 - p)), mul_comm (√(1 - p)) 2, mul_assoc,
          Real.mul_self_sqrt (by linarith)]; ring
    have hpow : ∀ m : ℕ, (R1 * R0) ^ m =
        !![Real.cos ((m : ℝ) * θ), -Real.sin ((m : ℝ) * θ);
           Real.sin ((m : ℝ) * θ), Real.cos ((m : ℝ) * θ)] := by
      intro m
      induction m with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ m ih =>
        rw [pow_succ, ih, hrot]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ, add_mul, one_mul,
            Real.cos_add, Real.sin_add] <;> ring
    rw [hpow k]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    rw [← hcos]
    have hTcos : ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos ((m : ℝ) * θ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp
        | 1 => simp
        | m + 2 =>
          have hrec := Polynomial.Chebyshev.T_add_two ℝ m
          have hev := congr_arg (Polynomial.eval (Real.cos θ)) hrec
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X] at hev
          have ihm1 := ih (m + 1) (by omega)
          have ihm0 := ih m (by omega)
          push_cast at hev ihm1 ⊢
          rw [hev, ihm1, ihm0]
          have h1 : (((m : ℝ) + 2) * θ) = ((m : ℝ) + 1) * θ + θ := by ring
          have h2 : ((m : ℝ) * θ) = ((m : ℝ) + 1) * θ - θ := by ring
          rw [h1, h2, Real.cos_add, Real.cos_sub]
          ring
    exact (hTcos k).symm
  · intro a h E k ha hh hk hE0 hEa G τ φ
    let f : ℝ → ℝ := fun x => 2 * (k : ℝ) * arcosh (Real.exp (h * (a - x) / 2))
    let f' : ℝ → ℝ := fun x => -((k : ℝ) * h) / √(1 - Real.exp (-(h * (a - x))))
    have hf0 : f 0 = G := by dsimp [f, G]; congr 3; ring
    have hfa : f a = 0 := by dsimp [f]; rw [sub_self, mul_zero, zero_div, Real.exp_zero, arcosh_one, mul_zero]
    have hf_cont : ContinuousOn f (Set.Icc 0 a) := by
      have harg : ContinuousOn (fun x : ℝ => Real.exp (h * (a - x) / 2) +
          √(Real.exp (h * (a - x) / 2) ^ 2 - 1)) (Set.Icc 0 a) := by
        fun_prop
      have hne : ∀ x ∈ Set.Icc 0 a,
          Real.exp (h * (a - x) / 2) + √(Real.exp (h * (a - x) / 2) ^ 2 - 1) ≠ 0 := fun x _ => by
        have : 0 < Real.exp (h * (a - x) / 2) := Real.exp_pos _
        have : 0 ≤ √(Real.exp (h * (a - x) / 2) ^ 2 - 1) := Real.sqrt_nonneg _
        linarith
      exact continuousOn_const.mul (ContinuousOn.log harg hne)
    have hf_deriv : ∀ x ∈ Set.Ico 0 a, HasDerivAt f (f' x) x := fun x hx => by
      have hax : 0 < a - x := sub_pos.mpr hx.2
      have harg_gt1 : 1 < Real.exp (h * (a - x) / 2) := Real.one_lt_exp_iff.mpr (by positivity)
      have hlin : HasDerivAt (fun y : ℝ => h * (a - y) / 2) (-(h / 2)) x := by
        have h1 := (hasDerivAt_id' x).const_sub a
        have h2 := (h1.const_mul h).div_const 2
        exact h2.congr_deriv (by ring)
      have hexp := hlin.exp
      have hcomp := ((hasDerivAt_arcosh harg_gt1).comp x hexp).const_mul (2 * (k : ℝ))
      refine hcomp.congr_deriv ?_
      dsimp [f']
      set u := Real.exp (h * (a - x) / 2)
      have hu : 0 < u := Real.exp_pos _
      have hu2 : u ^ 2 = Real.exp (h * (a - x)) := by
        dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hu_inv : u ^ 2 * Real.exp (-(h * (a - x))) = 1 := by
        rw [hu2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsub1 : 0 < u ^ 2 - 1 := by nlinarith [harg_gt1]
      have hsub2 : 0 < 1 - Real.exp (-(h * (a - x))) := by
        have : Real.exp (-(h * (a - x))) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        linarith
      have hsq_rel : u * √(1 - Real.exp (-(h * (a - x)))) = √(u ^ 2 - 1) := by
        calc u * √(1 - Real.exp (-(h * (a - x))))
            = √(u ^ 2) * √(1 - Real.exp (-(h * (a - x)))) := by rw [Real.sqrt_sq hu.le]
          _ = √(u ^ 2 * (1 - Real.exp (-(h * (a - x))))) := (Real.sqrt_mul (sq_nonneg u) _).symm
          _ = √(u ^ 2 - 1) := by congr 1; rw [mul_sub, mul_one, hu_inv]
      have hs1 : √(u ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub1).ne'
      have hs2 : √(1 - Real.exp (-(h * (a - x)))) ≠ 0 := (Real.sqrt_pos.mpr hsub2).ne'
      field_simp [hs1, hs2]
      nlinarith [hsq_rel]
    have hf'_anti : AntitoneOn f' (Set.Ico 0 a) := by
      intro x hx y hy hxy
      dsimp [f']
      have h1 : Real.exp (-(h * (a - x))) ≤ Real.exp (-(h * (a - y))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsub_y : 0 < 1 - Real.exp (-(h * (a - y))) := by
        have : Real.exp (-(h * (a - y))) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hy.2])
        linarith
      have hs_le : √(1 - Real.exp (-(h * (a - y)))) ≤ √(1 - Real.exp (-(h * (a - x)))) :=
        Real.sqrt_le_sqrt (by linarith)
      have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (k : ℝ) * h)
        (Real.sqrt_pos.mpr hsub_y) hs_le
      have hneg : -((k : ℝ) * h) / √(1 - Real.exp (-(h * (a - y)))) ≤
          -((k : ℝ) * h) / √(1 - Real.exp (-(h * (a - x)))) := by
        rw [neg_div, neg_div]; linarith
      exact hneg
    -- Chord lower bound: `G - (G / a) * E ≤ f E`
    have hchord : G - (G / a) * E ≤ f E := by
      rcases eq_or_lt_of_le hE0 with rfl | hE_pos
      · rw [hf0]; ring_nf; exact le_rfl
      rcases eq_or_lt_of_le hEa with rfl | hE_lt
      · rw [hfa, div_mul_cancel₀ G ha.ne', sub_self]
      have hcont1 : ContinuousOn f (Set.Icc 0 E) := hf_cont.mono (Set.Icc_subset_Icc_right hEa)
      have hcont2 : ContinuousOn f (Set.Icc E a) := hf_cont.mono (Set.Icc_subset_Icc_left hE0)
      obtain ⟨c1, hc1, hsl1⟩ := exists_hasDerivAt_eq_slope f f' hE_pos hcont1
        (fun x hx => hf_deriv x ⟨hx.1.le, hx.2.trans hE_lt⟩)
      obtain ⟨c2, hc2, hsl2⟩ := exists_hasDerivAt_eq_slope f f' hE_lt hcont2
        (fun x hx => hf_deriv x ⟨hE0.trans hx.1.le, hx.2⟩)
      have hle : f' c2 ≤ f' c1 :=
        hf'_anti ⟨hc1.1.le, hc1.2.trans hE_lt⟩ ⟨hE0.trans hc2.1.le, hc2.2⟩ (hc1.2.trans hc2.1).le
      rw [hsl1, hsl2, hf0, hfa, zero_sub, sub_zero] at hle
      rw [div_le_div_iff₀ (sub_pos.mpr hE_lt) hE_pos] at hle
      have h1 : (a - E) * G ≤ a * f E := by nlinarith
      have h2 : G - (G / a) * E = ((a - E) * G) / a := by field_simp [ha.ne']
      rw [h2, div_le_iff₀ ha]; linarith
    -- Tangent upper bound: `f E ≤ G - τ * E`
    have htan : f E ≤ G - τ * E := by
      rcases eq_or_lt_of_le hE0 with rfl | hE_pos
      · rw [hf0]; ring_nf; exact le_rfl
      have hcont1 : ContinuousOn f (Set.Icc 0 E) := hf_cont.mono (Set.Icc_subset_Icc_right hEa)
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hE_pos hcont1
        (fun x hx => hf_deriv x ⟨hx.1.le, hx.2.trans_le hEa⟩)
      have hle : f' c ≤ f' 0 :=
        hf'_anti ⟨le_rfl, ha⟩ ⟨hc.1.le, hc.2.trans_le hEa⟩ hc.1.le
      have hf'0 : f' 0 = -τ := by
        dsimp [f', τ]; rw [sub_zero, neg_div, mul_comm h a]
      rw [hsl, hf0, hf'0, sub_zero, div_le_iff₀ hE_pos] at hle
      linarith
    have hφ_nn : 0 ≤ φ := mul_nonneg (by positivity)
      (arcosh_nonneg (Real.one_le_exp (by nlinarith)))
    have hcosh_l : (1 / 2 : ℝ) * Real.exp φ ≤ Real.cosh φ := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-φ)]
    have hcosh_u : Real.cosh φ ≤ Real.exp φ := by
      rw [Real.cosh_eq]
      have : Real.exp (-φ) ≤ Real.exp φ := Real.exp_le_exp.mpr (by linarith)
      linarith
    refine ⟨hchord, htan, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hchord) (by norm_num)).trans hcosh_l
    · exact hcosh_u.trans (Real.exp_le_exp.mpr htan)
  · refine ⟨?_, ?_⟩
    · intro r p a h hr0 hr1 hp0 hp1 ha hh A_r X' q hq1
      have hAr_pos : 0 < A_r := by
        dsimp [A_r]; nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
      have h1mq : 0 < 1 - q := sub_pos.mpr hq1
      have hden_eq : 1 - 2 * r * X' + r ^ 2 = A_r * (1 - q) := by
        dsimp [A_r, X', q]
        field_simp [hAr_pos.ne']
        ring
      have hnum_eq : 1 - r * X' = (1 / 2 : ℝ) * (A_r * (1 - q)) + (1 - r ^ 2) / 2 := by
        rw [← hden_eq]; ring
      rw [hden_eq, hnum_eq]
      field_simp [hAr_pos.ne', h1mq.ne']
    · intro E a h hE ha hh
      have hden_pos : 0 < 4 * (1 - Real.exp (-(h * E))) := by
        have : Real.exp (-(h * E)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        linarith
      have hcont : ContinuousAt (fun r : ℝ =>
          4 * r * (Real.exp (a * h) - 1) * Real.exp (-(h * E)) /
            ((1 - r) ^ 2 + 4 * r * (1 - Real.exp (-(h * E))))) 1 := by
        have hc1 : ContinuousAt (fun r : ℝ => 4 * r * (Real.exp (a * h) - 1) * Real.exp (-(h * E))) 1 :=
          (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul continuousAt_const)
        have hc2 : ContinuousAt (fun r : ℝ => (1 - r) ^ 2 + 4 * r * (1 - Real.exp (-(h * E)))) 1 :=
          ((continuousAt_const.sub continuousAt_id).pow 2).add
            ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
        exact hc1.div hc2 (by norm_num; linarith)
      have hval : 4 * 1 * (Real.exp (a * h) - 1) * Real.exp (-(h * E)) /
          ((1 - 1) ^ 2 + 4 * 1 * (1 - Real.exp (-(h * E)))) =
          (Real.exp (a * h) - 1) / (Real.exp (h * E) - 1) := by
        have he1 : Real.exp (h * E) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
        have he2 : 1 - Real.exp (-(h * E)) ≠ 0 := by linarith
        have hmul : Real.exp (-(h * E)) * Real.exp (h * E) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        field_simp [he1, he2]
        have hkey : Real.exp (-(h * E)) * (Real.exp (h * E) - 1) = 1 - Real.exp (-(h * E)) := by
          linarith [hmul]
        calc 4 * (Real.exp (a * h) - 1) * Real.exp (-(h * E)) * (Real.exp (h * E) - 1)
            = 4 * (Real.exp (a * h) - 1) * (Real.exp (-(h * E)) * (Real.exp (h * E) - 1)) := by ring
          _ = 4 * (Real.exp (a * h) - 1) * (1 - Real.exp (-(h * E))) := by rw [hkey]
          _ = (Real.exp (a * h) - 1) * ((1 - 1) ^ 2 + 4 * (1 - Real.exp (-(h * E)))) := by ring
      rw [← hval]
      exact hcont.tendsto
  · intro r hr
    have h1 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * r ^ 4) r := by
      simpa using hasDerivAt_pow 5 r
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x / x)
        ((Real.cos r * r - Real.sin r * 1) / r ^ 2) r :=
      (Real.hasDerivAt_sin r).div (hasDerivAt_id' r) hr.ne'
    have h3 : HasDerivAt (fun x : ℝ => 1 - Real.sin x / x)
        (-((Real.cos r * r - Real.sin r * 1) / r ^ 2)) r := by
      simpa using h2.const_sub 1
    have hd : HasDerivAt (fun x : ℝ => x ^ 5 * (1 - Real.sin x / x))
        (r ^ 4 * (4 * (1 - Real.sin r / r) + (1 - Real.cos r))) r := by
      refine (h1.mul h3).congr_deriv ?_
      field_simp [hr.ne']; ring
    refine ⟨hd, ?_⟩
    have hsin_le : Real.sin r ≤ r := (Real.sin_lt hr).le
    have h1ms : 0 ≤ 1 - Real.sin r / r := by
      rw [sub_nonneg, div_le_one hr]; exact hsin_le
    have h1mc : 0 ≤ 1 - Real.cos r := by linarith [Real.cos_le_one r]
    positivity
  · intro j k z α hjk hz hα R
    refine ⟨?_, ?_⟩
    · dsimp [R]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0
        rw [sub_self, zero_pow hl0, zero_div, zero_mul]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos j))
    · set S := (z - 1) * (k : ℝ) * ((k : ℝ) + α)
      have hS_nn : 0 ≤ S := by
        have : 0 ≤ z - 1 := by linarith
        positivity
      have hprod_le : ∀ l ≤ j,
          ∏ i ∈ Finset.range l, (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + α + (i : ℝ))) ≤
            ((k : ℝ) * ((k : ℝ) + α)) ^ l := by
        intro l
        induction l with
        | zero => intro _; simp
        | succ l ih =>
          intro hlj
          rw [Finset.prod_range_succ, pow_succ]
          have hlj_r : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : l ≤ j)
          have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
          have hfac_nn : 0 ≤ ((j : ℝ) - (l : ℝ)) * ((j : ℝ) + α + (l : ℝ)) :=
            mul_nonneg (by linarith) (by positivity)
          have hfac_le : ((j : ℝ) - (l : ℝ)) * ((j : ℝ) + α + (l : ℝ)) ≤ (k : ℝ) * ((k : ℝ) + α) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) l]
          exact mul_le_mul (ih (by omega)) hfac_le hfac_nn (by positivity)
      have hterm_le : ∀ l ∈ Finset.range (j + 1),
          ((z - 1) ^ l / ((Nat.factorial l : ℝ) ^ 2)) *
            ∏ i ∈ Finset.range l, (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + α + (i : ℝ))) ≤
          ((√S) ^ l / (Nat.factorial l : ℝ)) ^ 2 := fun l hl => by
        have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have h1 : (z - 1) ^ l * ∏ i ∈ Finset.range l, (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + α + (i : ℝ))) ≤
            S ^ l := by
          calc (z - 1) ^ l * ∏ i ∈ Finset.range l, (((j : ℝ) - (i : ℝ)) * ((j : ℝ) + α + (i : ℝ)))
              ≤ (z - 1) ^ l * ((k : ℝ) * ((k : ℝ) + α)) ^ l :=
                mul_le_mul_of_nonneg_left (hprod_le l hlj) (pow_nonneg (by linarith) l)
            _ = S ^ l := by rw [← mul_pow]; dsimp [S]; ring_nf
        rw [div_pow, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsq : ((√S) ^ l) ^ 2 = S ^ l := by
          rw [← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt hS_nn]
        linarith
      have hsum_sq : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
          have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
          nlinarith
      calc R z
          ≤ ∑ l ∈ Finset.range (j + 1), ((√S) ^ l / (Nat.factorial l : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm_le
        _ ≤ (∑ l ∈ Finset.range (j + 1), (√S) ^ l / (Nat.factorial l : ℝ)) ^ 2 :=
            hsum_sq _ _ (fun l _ => by positivity)
        _ ≤ (Real.exp (√S)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
              (Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg S) (j + 1)) 2
        _ = Real.exp (2 * √S) := by
            rw [sq, ← Real.exp_add]; congr 1; ring

/-! ## §4. Local Cleaning, Transverse Gaussian State & Collar Separation (`gtg-cleaning.md`) -/

/-- Local erasure cleaning bounds (`docs/ym/wightman/gtg-cleaning.md` §§2, 3, 6):
1. One-slice `L¹` vs `L²` density bound: `∑ ν_x |v_x² - v_x (Pv)_x / r| ≤ √(2 (1 - r)) + (1 - r)`;
2. Transverse Gaussian canonical state exact covariance/variance & Eq. (4) quadratic cancellation;
3. Fixed-width collar Gaussian determinant `c_s > 0` and Chebyshev two-state separation Eq. (7):
   `∑ |P_x - Q_x| ≥ 2 (1 - 8 v / c_s²)`. -/
theorem cleaning_density_gaussian_and_separation {Ω : Type*} [Fintype Ω] :
    (∀ (ν v Pv : Ω → ℝ),
      (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ v x) → (∀ x, 0 ≤ Pv x) →
      ∑ x : Ω, ν x * (v x) ^ 2 = 1 → ∑ x : Ω, ν x * (Pv x) ^ 2 ≤ 1 →
      let r := ∑ x : Ω, ν x * v x * Pv x
      0 < r → r ≤ 1 →
      ∑ x : Ω, ν x * |v x ^ 2 - v x * Pv x / r| ≤ √(2 * (1 - r)) + (1 - r)) ∧
    (∀ {ω : ℝ}, 0 < ω →
      let k_sq := 2 * (Real.cosh ω - 1)
      let S0 := (2 * Real.sinh ω)⁻¹
      S0 * (Real.exp (-ω) - Real.cosh ω) = -(1 / 2 : ℝ) ∧
      S0 * (1 + Real.cosh ω ^ 2 - 2 * Real.cosh ω * Real.exp (-ω)) =
        1 + k_sq / 2 - (1 / 4 : ℝ) * S0⁻¹ ∧
      ∀ h2 ds2 hT_invS0 : ℝ,
        (1 / 2 : ℝ) * (h2 + (1 / 2 : ℝ) * ds2 - (1 / 4 : ℝ) * hT_invS0) -
          (1 / 2 : ℝ) * h2 - (1 / 4 : ℝ) * ds2 = -(1 / 8 : ℝ) * hT_invS0) ∧
    (∀ {K_s : ℝ} {m : ℕ}, 0 < K_s → K_s < 3 / 2 → 1 ≤ m →
      0 < (9 / 4 - K_s ^ 2) ^ (-(m : ℝ) / 2) - (9 / 4 : ℝ) ^ (-(m : ℝ) / 2)) ∧
    (∀ (P Q T : Ω → ℝ) {c_s v : ℝ},
      (∀ x, 0 ≤ P x) → (∀ x, 0 ≤ Q x) →
      ∑ x : Ω, P x = 1 → ∑ x : Ω, Q x = 1 →
      0 < c_s →
      ∑ x : Ω, P x * T x = c_s →
      ∑ x : Ω, P x * (T x - c_s) ^ 2 ≤ v →
      ∑ x : Ω, Q x * (T x) ^ 2 ≤ v →
      2 * (1 - 8 * v / c_s ^ 2) ≤ ∑ x : Ω, |P x - Q x|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν v Pv hν hv hPv hv2 hPv2 r hr0 hr1
    have hsplit : ∀ x : Ω, ν x * |v x ^ 2 - v x * Pv x / r| ≤
        ν x * v x * |v x - Pv x| + ((1 - r) / r) * (ν x * v x * Pv x) := fun x => by
      have hid : v x ^ 2 - v x * Pv x / r = v x * (v x - Pv x) - ((1 - r) / r) * (v x * Pv x) := by
        field_simp [hr0.ne']; ring
      rw [hid]
      have h2_nn : 0 ≤ ((1 - r) / r) * (v x * Pv x) :=
        mul_nonneg (div_nonneg (by linarith) hr0.le) (mul_nonneg (hv x) (hPv x))
      have htri : |v x * (v x - Pv x) - ((1 - r) / r) * (v x * Pv x)| ≤
          v x * |v x - Pv x| + ((1 - r) / r) * (v x * Pv x) := by
        calc |v x * (v x - Pv x) - ((1 - r) / r) * (v x * Pv x)|
            ≤ |v x * (v x - Pv x)| + |((1 - r) / r) * (v x * Pv x)| := abs_sub ..
          _ = v x * |v x - Pv x| + ((1 - r) / r) * (v x * Pv x) := by
              rw [abs_mul, abs_of_nonneg (hv x), abs_of_nonneg h2_nn]
      have hmul := mul_le_mul_of_nonneg_left htri (hν x)
      linarith
    have hcs : ∑ x : Ω, ν x * v x * |v x - Pv x| ≤ √(2 * (1 - r)) := by
      have hsq : (∑ x : Ω, (√(ν x) * v x) * (√(ν x) * |v x - Pv x|)) ^ 2 ≤
          (∑ x : Ω, (√(ν x) * v x) ^ 2) * (∑ x : Ω, (√(ν x) * |v x - Pv x|) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq ..
      have hlhs : ∑ x : Ω, (√(ν x) * v x) * (√(ν x) * |v x - Pv x|) =
          ∑ x : Ω, ν x * v x * |v x - Pv x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc (√(ν x) * v x) * (√(ν x) * |v x - Pv x|)
            = (√(ν x) * √(ν x)) * (v x * |v x - Pv x|) := by ring
          _ = ν x * v x * |v x - Pv x| := by rw [Real.mul_self_sqrt (hν x)]; ring
      have hr1_eq : ∑ x : Ω, (√(ν x) * v x) ^ 2 = 1 := by
        rw [← hv2]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hν x)]
      have hr2_le : ∑ x : Ω, (√(ν x) * |v x - Pv x|) ^ 2 ≤ 2 * (1 - r) := by
        have heq : ∑ x : Ω, (√(ν x) * |v x - Pv x|) ^ 2 =
            (∑ x : Ω, ν x * (v x) ^ 2) - 2 * r + (∑ x : Ω, ν x * (Pv x) ^ 2) := by
          have h1 : ∀ x : Ω, (√(ν x) * |v x - Pv x|) ^ 2 =
              ν x * (v x) ^ 2 - 2 * (ν x * v x * Pv x) + ν x * (Pv x) ^ 2 := fun x => by
            rw [mul_pow, Real.sq_sqrt (hν x), sq_abs]; ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        linarith
      rw [hlhs, hr1_eq, one_mul] at hsq
      have hnn : 0 ≤ ∑ x : Ω, ν x * v x * |v x - Pv x| :=
        Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hν x) (hv x)) (abs_nonneg _)
      have hsq2 : (∑ x : Ω, ν x * v x * |v x - Pv x|) ^ 2 ≤ (√(2 * (1 - r))) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; exact hsq.trans hr2_le
      nlinarith [Real.sqrt_nonneg (2 * (1 - r))]
    calc ∑ x : Ω, ν x * |v x ^ 2 - v x * Pv x / r|
        ≤ ∑ x : Ω, (ν x * v x * |v x - Pv x| + ((1 - r) / r) * (ν x * v x * Pv x)) :=
          Finset.sum_le_sum fun x _ => hsplit x
      _ = (∑ x : Ω, ν x * v x * |v x - Pv x|) + ((1 - r) / r) * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ x : Ω, ν x * v x * |v x - Pv x|) + (1 - r) := by
          rw [div_mul_cancel₀ _ hr0.ne']
      _ ≤ √(2 * (1 - r)) + (1 - r) := by linarith
  · intro ω hω k_sq S0
    have hsinh_pos : 0 < Real.sinh ω := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -ω < ω)]
    have hexp_eq : Real.exp (-ω) = Real.cosh ω - Real.sinh ω := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hpyth : Real.cosh ω ^ 2 - Real.sinh ω ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ω
    refine ⟨?_, ?_, fun _ _ _ => by ring⟩
    · dsimp [S0]
      rw [hexp_eq]
      field_simp [hsinh_pos.ne']
      ring
    · dsimp [S0, k_sq]
      rw [hexp_eq, inv_inv]
      field_simp [hsinh_pos.ne']
      nlinarith [hpyth]
  · intro K_s m hKs0 hKs1 hm
    have h1 : 0 < 9 / 4 - K_s ^ 2 := by nlinarith
    have h2 : 9 / 4 - K_s ^ 2 < 9 / 4 := by nlinarith
    have hm_neg : -((m : ℝ) / 2) < 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlt := Real.rpow_lt_rpow_of_neg h1 h2 hm_neg
    rw [show -((m : ℝ) / 2) = -(m : ℝ) / 2 by ring] at hlt
    linarith
  · intro P Q T c_s v hP hQ hsP hsQ hc_s _hmean hvar hQ2
    classical
    set A : Finset Ω := Finset.univ.filter (fun x => c_s / 2 < T x)
    set Ac : Finset Ω := Finset.univ.filter (fun x => ¬ c_s / 2 < T x)
    have hPAc : ∑ x ∈ Ac, P x ≤ 4 * v / c_s ^ 2 := by
      have h1 : (c_s / 2) ^ 2 * ∑ x ∈ Ac, P x ≤ ∑ x ∈ Ac, P x * (T x - c_s) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' : T x ≤ c_s / 2 := le_of_not_gt (Finset.mem_filter.mp hx).2
        have hsq : (c_s / 2) ^ 2 ≤ (T x - c_s) ^ 2 := by nlinarith
        nlinarith [hP x]
      have h2 : ∑ x ∈ Ac, P x * (T x - c_s) ^ 2 ≤ v :=
        (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hP x) (sq_nonneg _)).trans hvar
      rw [le_div_iff₀ (sq_pos_of_pos hc_s)]
      linarith
    have hQA : ∑ x ∈ A, Q x ≤ 4 * v / c_s ^ 2 := by
      have h1 : (c_s / 2) ^ 2 * ∑ x ∈ A, Q x ≤ ∑ x ∈ A, Q x * (T x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' : c_s / 2 < T x := (Finset.mem_filter.mp hx).2
        have hsq : (c_s / 2) ^ 2 ≤ (T x) ^ 2 := by nlinarith
        nlinarith [hQ x]
      have h2 : ∑ x ∈ A, Q x * (T x) ^ 2 ≤ v :=
        (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hQ x) (sq_nonneg _)).trans hQ2
      rw [le_div_iff₀ (sq_pos_of_pos hc_s)]
      linarith
    have hP_split : (∑ x ∈ A, P x) + (∑ x ∈ Ac, P x) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsP]
    have hQ_split : (∑ x ∈ A, Q x) + (∑ x ∈ Ac, Q x) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsQ]
    have hL1_split : ∑ x : Ω, |P x - Q x| = (∑ x ∈ A, |P x - Q x|) + (∑ x ∈ Ac, |P x - Q x|) :=
      (Finset.sum_filter_add_sum_filter_not ..).symm
    have hA_lb : (∑ x ∈ A, P x) - (∑ x ∈ A, Q x) ≤ ∑ x ∈ A, |P x - Q x| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun x _ => le_abs_self _
    have hAc_lb : (∑ x ∈ Ac, Q x) - (∑ x ∈ Ac, P x) ≤ ∑ x ∈ Ac, |P x - Q x| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun x _ => by rw [abs_sub_comm]; exact le_abs_self _
    have h8 : 2 * (4 * v / c_s ^ 2) = 8 * v / c_s ^ 2 := by ring
    linarith

/-! ## §5. Energy Filter & Mutual Information Obstruction (`gtg-energy-filter.md`) -/

/-- Compact time-filter bounds and mutual-information integral lower bound
(`docs/ym/wightman/gtg-energy-filter.md` §§2–4):
1. `√(u² + r²) ≤ u + 2` for `u ≥ 0`, `0 ≤ r ≤ 2`;
2. Dyadic sinc-block exponential decay: if `ρ^M ≤ exp(-2)` and `2^j ≤ x < 2^{j+1}`,
   then `(ρ^{M 2^j})² ≤ exp(-2 x)`;
3. Cumulative mass transfer: `F_t - F_dR ≤ (1/2) ((d R / t)² - 1) u_t F_t` with `((d R / t)² - 1) u_t ≤ 1`
   and `F_dR ≤ ν_low + F_t / 4` implies `F_t / 4 ≤ ν_low`;
4. Mutual information integral bound Eq. (6):
   `d² / (2 (v² + q)) ≤ d² · ∫ s in 0..1, 1 / ((1 + s)² (v² + s q))`. -/
theorem energy_filter_sinc_and_mutual_info :
    (∀ {u r : ℝ}, 0 ≤ u → 0 ≤ r → r ≤ 2 → √(u ^ 2 + r ^ 2) ≤ u + 2) ∧
    (∀ {ρ x : ℝ} {M j : ℕ}, 0 < ρ → ρ < 1 → ρ ^ M ≤ Real.exp (-2) →
      (2 : ℝ) ^ j ≤ x → x < (2 : ℝ) ^ (j + 1) →
      (ρ ^ (M * 2 ^ j)) ^ 2 ≤ Real.exp (-2 * x)) ∧
    (∀ {F_t F_dR ν_low α u_t : ℝ}, 0 ≤ F_t → 0 ≤ α * u_t → α * u_t ≤ 1 →
      F_t - F_dR ≤ (1 / 2 : ℝ) * (α * u_t) * F_t → F_dR ≤ ν_low + F_t / 4 →
      F_t / 4 ≤ ν_low) ∧
    (∀ {v q d : ℝ}, 0 < v → 0 ≤ q →
      d ^ 2 / (2 * (v ^ 2 + q)) ≤
        d ^ 2 * ∫ s in (0 : ℝ)..1, 1 / ((1 + s) ^ 2 * (v ^ 2 + s * q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u r hu hr0 hr2
    have hsq : u ^ 2 + r ^ 2 ≤ (u + 2) ^ 2 := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h1
  · intro ρ x M j hρ0 _hρ1 hρM _hj_le hj_gt
    have h1 : (ρ ^ (M * 2 ^ j)) ^ 2 = (ρ ^ M) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, ← pow_mul, pow_succ]
      congr 1; ring
    rw [h1]
    have h2 : (ρ ^ M) ^ (2 ^ (j + 1)) ≤ (Real.exp (-2)) ^ (2 ^ (j + 1)) :=
      pow_le_pow_left₀ (pow_nonneg hρ0.le M) hρM _
    rw [← Real.exp_natCast_mul] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    push_cast at hj_gt ⊢
    linarith
  · intro F_t F_dR ν_low α u_t hFt _h0 h1 hdiff hlow
    have hhalf : F_t / 2 ≤ F_dR := by nlinarith
    linarith
  · intro v q d hv hq
    have hden_pos : 0 < v ^ 2 + q := by positivity
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 / (v ^ 2 + q)) * (1 + s) ^ (-2 : ℤ) ≤ 1 / ((1 + s) ^ 2 * (v ^ 2 + s * q)) := fun s hs => by
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hvsq : 0 < v ^ 2 + s * q := by nlinarith [hs.1]
      have hle : v ^ 2 + s * q ≤ v ^ 2 + q := by nlinarith [hs.2]
      have hlhs : (1 / (v ^ 2 + q)) * (1 + s) ^ (-2 : ℤ) = 1 / ((1 + s) ^ 2 * (v ^ 2 + q)) := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        field_simp [hden_pos.ne', h1s.ne']
      rw [hlhs]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    have hint_l : IntervalIntegrable (fun s : ℝ => (1 / (v ^ 2 + q)) * (1 + s) ^ (-2 : ℤ))
        MeasureTheory.volume 0 1 := by
      have hc : ContinuousOn (fun s : ℝ => (1 / (v ^ 2 + q)) * ((1 + s) ^ 2)⁻¹) (Set.Icc 0 1) :=
        continuousOn_const.mul (((continuousOn_const.add continuousOn_id).pow 2).inv₀ fun s hs => by
          have : 0 < 1 + s := by linarith [hs.1]
          exact (sq_pos_of_pos this).ne')
      refine hc.congr (fun s _ => ?_) |>.intervalIntegrable_of_Icc zero_le_one
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hint_r : IntervalIntegrable (fun s : ℝ => 1 / ((1 + s) ^ 2 * (v ^ 2 + s * q)))
        MeasureTheory.volume 0 1 := by
      have hc : ContinuousOn (fun s : ℝ => 1 / ((1 + s) ^ 2 * (v ^ 2 + s * q))) (Set.Icc 0 1) :=
        continuousOn_const.div
          (((continuousOn_const.add continuousOn_id).pow 2).mul
            (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
          fun s hs => by
            have h1s : 0 < 1 + s := by linarith [hs.1]
            have hvsq : 0 < v ^ 2 + s * q := by nlinarith [hs.1]
            exact (mul_pos (sq_pos_of_pos h1s) hvsq).ne'
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_r hpt
    have heval : ∫ s in (0 : ℝ)..1, (1 / (v ^ 2 + q)) * (1 + s) ^ (-2 : ℤ) =
        1 / (2 * (v ^ 2 + q)) := by
      rw [intervalIntegral.integral_const_mul]
      have hftc : ∫ s in (0 : ℝ)..1, (1 + s) ^ (-2 : ℤ) = 1 / 2 := by
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) ((1 + s) ^ (-2 : ℤ)) s := fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have h1s : 1 + s ≠ 0 := by linarith [hs.1]
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
            simpa using (hasDerivAt_id' s).const_add 1
          have h2 := (h1.inv h1s).neg
          refine h2.congr_deriv ?_
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
          field_simp [h1s]
        have hint2 : IntervalIntegrable (fun s : ℝ => (1 + s) ^ (-2 : ℤ)) MeasureTheory.volume 0 1 := by
          have hc : ContinuousOn (fun s : ℝ => ((1 + s) ^ 2)⁻¹) (Set.Icc 0 1) :=
            ((continuousOn_const.add continuousOn_id).pow 2).inv₀ fun s hs => by
              have : 0 < 1 + s := by linarith [hs.1]
              exact (sq_pos_of_pos this).ne'
          refine hc.congr (fun s _ => ?_) |>.intervalIntegrable_of_Icc zero_le_one
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
        norm_num
      rw [hftc]; field_simp [hden_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg d)
    rw [heval] at hmul
    calc d ^ 2 / (2 * (v ^ 2 + q))
        = d ^ 2 * (1 / (2 * (v ^ 2 + q))) := by ring
      _ ≤ d ^ 2 * ∫ s in (0 : ℝ)..1, 1 / ((1 + s) ^ 2 * (v ^ 2 + s * q)) := hmul

/-! ## §6. Wilson Flow Projection, Binomial Averaging & Disjoint Axes (`gtg-flow-projection.md`) -/

/-- Wilson flow projection identities and inequalities (`docs/ym/wightman/gtg-flow-projection.md` §§1, 3, 4):
1. Variance constants Eq. (1): `(3/4) d c_A² v⁴ = (3/d) J_bar²` with `J_bar = d c_A v² / 2`;
2. Resolvent identity (§3): for idempotent `Π` (`Π * Π = Π`) and `A = Π * M * Π + (1 - Π)` with
   left inverse `A_inv * A = 1`, `T = Π * A_inv * Π` obeys `T - Π = -T * (M - 1) * Π`;
3. Binomial averaging operator Eq. (3): in a normed space, for `φ, K1, K2, K3, K4` with
   `ψ = φ - 4 K1 + 6 K2 - 4 K3 + K4`, `‖φ - ψ‖ ≤ 15 B` and `‖ψ‖ ≤ 16 B'` from term bounds;
4. Disjoint-axis Fourier mode vanishing Eq. (6):
   `0 ≤ (k_i² + k_j²) / (k_i² + k_j² + (k_a + 2 π M j')²) ≤ 1` and tends to `0` as `M → ∞` for `j' ≠ 0`;
5. Conditional-independence orthogonal projection bounds (§4):
   `‖T₁ - P T₁‖² + ‖T₂ - P T₂‖² ≤ ‖T₁ - T₂‖²` and `‖T - P T‖ ≤ 2 ‖T₁ - T‖ + ‖T₂ - T‖`. -/
theorem flow_projection_constants_and_averaging
    {R : Type*} [Ring R]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (∀ {d c_A : ℝ}, d ≠ 0 →
      let v := 1 / (128 * Real.pi ^ 2)
      let J_bar := d * c_A * v ^ 2 / 2
      (3 / 4 : ℝ) * d * c_A ^ 2 * v ^ 4 = (3 / d) * J_bar ^ 2) ∧
    (∀ (P_ex M A_inv : R),
      P_ex * P_ex = P_ex →
      A_inv * (P_ex * M * P_ex + (1 - P_ex)) = 1 →
      let T := P_ex * A_inv * P_ex
      T - P_ex = -T * (M - 1) * P_ex) ∧
    (∀ (φ K1 K2 K3 K4 : E) {B₁ B₂ : ℝ},
      ‖K1‖ ≤ B₁ → ‖K2‖ ≤ B₁ → ‖K3‖ ≤ B₁ → ‖K4‖ ≤ B₁ →
      ‖φ‖ ≤ B₂ → ‖K1‖ ≤ B₂ → ‖K2‖ ≤ B₂ → ‖K3‖ ≤ B₂ → ‖K4‖ ≤ B₂ →
      let ψ := φ - (4 : ℝ) • K1 + (6 : ℝ) • K2 - (4 : ℝ) • K3 + K4
      ‖φ - ψ‖ ≤ 15 * B₁ ∧ ‖ψ‖ ≤ 16 * B₂) ∧
    (∀ (k_i k_j k_a j' : ℝ), j' ≠ 0 →
      (∀ M : ℝ,
        0 ≤ (k_i ^ 2 + k_j ^ 2) / (k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2) ∧
        (k_i ^ 2 + k_j ^ 2) / (k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2) ≤ 1) ∧
      Tendsto (fun M : ℝ =>
        (k_i ^ 2 + k_j ^ 2) / (k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2))
        atTop (𝓝 0)) ∧
    (∀ (P : H →ₗ[ℝ] H) (T T₁ T₂ : H),
      (∀ x y : H, ⟪x - P x, P y⟫ = 0) →
      ⟪T₁ - P T₁, T₂ - P T₂⟫ = 0 →
      ‖T₁ - P T₁‖ ^ 2 + ‖T₂ - P T₂‖ ^ 2 ≤ ‖T₁ - T₂‖ ^ 2 ∧
      ‖T - P T‖ ≤ 2 * ‖T₁ - T‖ + ‖T₂ - T‖) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d c_A hd v J_bar
    dsimp [J_bar, v]; field_simp [hd]; ring
  · intro P_ex M A_inv hP hinv T
    dsimp [T]
    have hkey : P_ex * A_inv * P_ex * M * P_ex = P_ex := by
      have h1 : A_inv * (P_ex * M * P_ex) + A_inv * (1 - P_ex) = 1 := by
        simpa [mul_add] using hinv
      have h2 := congr_arg (fun X => P_ex * X * P_ex) h1
      simp only [mul_add, add_mul, mul_one] at h2
      have hzero : (1 - P_ex) * P_ex = 0 := by rw [sub_mul, one_mul, hP, sub_self]
      have h3 : P_ex * (A_inv * (1 - P_ex)) * P_ex = 0 := by
        calc P_ex * (A_inv * (1 - P_ex)) * P_ex
            = P_ex * A_inv * ((1 - P_ex) * P_ex) := by simp [mul_assoc]
          _ = 0 := by rw [hzero, mul_zero]
      rw [h3, add_zero] at h2
      simpa [mul_assoc, hP] using h2
    calc P_ex * A_inv * P_ex - P_ex
        = P_ex * A_inv * P_ex * P_ex - P_ex * A_inv * P_ex * M * P_ex := by
          rw [mul_assoc (P_ex * A_inv), hP, hkey]
      _ = -(P_ex * A_inv * P_ex) * (M - 1) * P_ex := by
          simp only [neg_mul, mul_sub, sub_mul, mul_one]; abel
  · intro φ K1 K2 K3 K4 B₁ B₂ h1 h2 h3 h4 hφ h1' h2' h3' h4' ψ
    have hdiff : φ - ψ = (4 : ℝ) • K1 - (6 : ℝ) • K2 + (4 : ℝ) • K3 - K4 := by
      dsimp [ψ]; abel
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      have t1 := norm_sub_le ((4 : ℝ) • K1 - (6 : ℝ) • K2 + (4 : ℝ) • K3) K4
      have t2 := norm_add_le ((4 : ℝ) • K1 - (6 : ℝ) • K2) ((4 : ℝ) • K3)
      have t3 := norm_sub_le ((4 : ℝ) • K1) ((6 : ℝ) • K2)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t1 t2 t3
      linarith
    · dsimp [ψ]
      have t1 := norm_add_le (φ - (4 : ℝ) • K1 + (6 : ℝ) • K2 - (4 : ℝ) • K3) K4
      have t2 := norm_sub_le (φ - (4 : ℝ) • K1 + (6 : ℝ) • K2) ((4 : ℝ) • K3)
      have t3 := norm_add_le (φ - (4 : ℝ) • K1) ((6 : ℝ) • K2)
      have t4 := norm_sub_le φ ((4 : ℝ) • K1)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t1 t2 t3 t4
      linarith
  · intro k_i k_j k_a j' hj'
    refine ⟨fun M => ⟨by positivity, ?_⟩, ?_⟩
    · by_cases h0 : k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2 = 0
      · rw [h0, div_zero]; exact zero_le_one
      · have hpos : 0 < k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm h0)
        exact (div_le_one hpos).mpr (by linarith [sq_nonneg (k_a + 2 * Real.pi * M * j')])
    · have hpi_pos : 0 < 2 * Real.pi * |j'| := by
        have := Real.pi_pos; have := abs_pos.mpr hj'; positivity
      have hden_top : Tendsto (fun M : ℝ =>
          k_i ^ 2 + k_j ^ 2 + (k_a + 2 * Real.pi * M * j') ^ 2) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ?_
        set R := max 0 ((|k_a| + √(max b 0)) / (2 * Real.pi * |j'|))
        refine ⟨R, fun M hM => ?_⟩
        have h1 : |k_a| + √(max b 0) ≤ 2 * Real.pi * M * |j'| := by
          have hR : (|k_a| + √(max b 0)) / (2 * Real.pi * |j'|) ≤ M := (le_max_right _ _).trans hM
          have := (div_le_iff₀ hpi_pos).mp hR
          linarith
        have hM_nn : 0 ≤ M := (le_max_left _ _).trans hM
        have h2 : √(max b 0) ≤ |k_a + 2 * Real.pi * M * j'| := by
          have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * M * j') (-k_a)
          rw [sub_neg_eq_add, add_comm, abs_neg] at htri
          have habs : |2 * Real.pi * M * j'| = 2 * Real.pi * M * |j'| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * M)]
          linarith
        have h3 : max b 0 ≤ (k_a + 2 * Real.pi * M * j') ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
          rwa [Real.sq_sqrt (le_max_right b 0), sq_abs] at this
        have h4 : b ≤ max b 0 := le_max_left b 0
        linarith [sq_nonneg k_i, sq_nonneg k_j]
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hden_top).const_mul (k_i ^ 2 + k_j ^ 2)
  · intro P T T₁ T₂ horth hci
    have hdec : T₁ - T₂ = ((T₁ - P T₁) - (T₂ - P T₂)) + P (T₁ - T₂) := by
      rw [map_sub]; abel
    have hcross : ⟪(T₁ - P T₁) - (T₂ - P T₂), P (T₁ - T₂)⟫ = 0 := by
      rw [inner_sub_left, horth T₁ (T₁ - T₂), horth T₂ (T₁ - T₂), sub_self]
    have hpyth1 : ‖T₁ - T₂‖ ^ 2 = ‖(T₁ - P T₁) - (T₂ - P T₂)‖ ^ 2 + ‖P (T₁ - T₂)‖ ^ 2 := by
      conv_lhs => rw [hdec]
      rw [norm_add_sq_real, hcross]; ring
    have hpyth2 : ‖(T₁ - P T₁) - (T₂ - P T₂)‖ ^ 2 = ‖T₁ - P T₁‖ ^ 2 + ‖T₂ - P T₂‖ ^ 2 := by
      rw [norm_sub_sq_real, hci]; ring
    have hbound1 : ‖T₁ - P T₁‖ ^ 2 + ‖T₂ - P T₂‖ ^ 2 ≤ ‖T₁ - T₂‖ ^ 2 := by
      nlinarith [sq_nonneg ‖P (T₁ - T₂)‖]
    refine ⟨hbound1, ?_⟩
    have hcontr : ∀ x : H, ‖x - P x‖ ≤ ‖x‖ := fun x => by
      have hx : ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 := by
        have hsp : x = (x - P x) + P x := by abel
        conv_lhs => rw [hsp]
        rw [norm_add_sq_real, horth x x]; ring
      nlinarith [norm_nonneg (x - P x), norm_nonneg x, sq_nonneg ‖P x‖]
    have hT1 : ‖T₁ - P T₁‖ ≤ ‖T₁ - T₂‖ := by
      nlinarith [sq_nonneg ‖T₂ - P T₂‖, norm_nonneg (T₁ - P T₁), norm_nonneg (T₁ - T₂)]
    have htri1 : ‖T - P T‖ ≤ ‖(T - T₁) - P (T - T₁)‖ + ‖T₁ - P T₁‖ := by
      have hsp : T - P T = ((T - T₁) - P (T - T₁)) + (T₁ - P T₁) := by
        rw [map_sub]; abel
      rw [hsp]; exact norm_add_le ..
    have htri2 : ‖T₁ - T₂‖ ≤ ‖T₁ - T‖ + ‖T₂ - T‖ := by
      have hsp : T₁ - T₂ = (T₁ - T) - (T₂ - T) := by abel
      rw [hsp]; exact norm_sub_le ..
    have hsym : ‖T - T₁‖ = ‖T₁ - T‖ := norm_sub_rev T T₁
    linarith [hcontr (T - T₁)]

end YMMassGap.GTGBridgeCircuitsFilter
