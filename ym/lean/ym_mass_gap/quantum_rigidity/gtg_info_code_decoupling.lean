module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# GTG Path Information, Coded Transfer, and Local Patch Decoupling

Formal verification of the paper calculations in:
- `docs/ym/wightman/gtg-information.md` (§2 score covariance bound `|y|² ≤ (1 + c_π/(6β))⁻¹`,
  chord TV bound `(1 - a)(b - 1)/(b - a) ≤ (√R - 1)/(√R + 1)` giving sharp constant `δ`,
  §3 short-arc log bound `-log η`, rank-one sharp constants `3/2, 24/5, 180/7`, and §4 massless
  scalar-plaquette control `|h(s)| < 3`, exact zero-mean & 4th-order Maclaurin coefficient
  `9 e⁻¹ / 24`, and `t^{10} D_n^{ctl} → 8 K`)
- `docs/ym/wightman/gtg-coded-transfer.md` (§4 normalized density perturbation `‖ρ_Q - ρ‖₁ ≤ 2 v`
  and exterior-square `4 v` bound, §6 gapless control `(1 + λ^{2T})/(1 + λ^T)² → 1/2` while
  `-D log λ → 0`)
- `docs/ym/wightman/gtg-decoupling.md` (§2 stationary modulus-chain relative entropy rate
  `h ≤ (1 - r)/r` Eq. (2), §3 chord log bound `-(1/2) ∑ log(1 - t x_i) ≤ (m b / 12)(-log(1 - t))`,
  §5 5-face Bianchi chord Cauchy `w_p ≤ 5 ∑ w_q`, and §8 qubit chain telescoping bound
  `‖c_0 f‖ ≤ k^{-1/2} + √(k q)`)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Finset Real Filter Topology

namespace YMMassGap.GTGInfoCodeDecoupling

/-! ## §1. Path Information Channel Contraction & Short-Arc Bounds (`gtg-information.md`) -/

/-- Strong data-processing sharp contraction constant from likelihood ratio interval `[a, b]`
(`docs/ym/wightman/gtg-information.md` §2):
1. Score covariance bound: if `c_π * y² ≤ 6 * β * (1 - y²)` (`c_π ≥ 0`, `β > 0`), then
   `y² ≤ (1 + c_π / (6 * β))⁻¹`;
2. Chord TV bound: for any finite probability distribution `(p_ω)` and `L : Ω → ℝ` with
   `0 < a ≤ L ω ≤ b`, `a < b`, and `∑ p_ω L_ω = 1`, we have
   `∑_ω p_ω * max (L ω - 1) 0 ≤ (1 - a) * (b - 1) / (b - a)`;
3. Cross-ratio maximization: for `0 < a ≤ 1 ≤ b` with `R = b / a ≥ 1`,
   `(1 - a) * (b - 1) / (b - a) ≤ (√R - 1) / (√R + 1)`;
   and when `R = ((1 + δ) / (1 - δ))²` (`0 ≤ δ < 1`), `(√R - 1) / (√R + 1) = δ`. -/
theorem path_info_sharp_contraction {Ω : Type*} [Fintype Ω] :
    (∀ {c β y : ℝ}, 0 ≤ c → 0 < β → c * y ^ 2 ≤ 6 * β * (1 - y ^ 2) →
      y ^ 2 ≤ (1 + c / (6 * β))⁻¹) ∧
    (∀ (p L : Ω → ℝ) {a b : ℝ}, (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 →
      ∑ ω : Ω, p ω * L ω = 1 → a < b → (∀ ω, a ≤ L ω) → (∀ ω, L ω ≤ b) →
      ∑ ω : Ω, p ω * max (L ω - 1) 0 ≤ (1 - a) * (b - 1) / (b - a)) ∧
    (∀ {a b : ℝ}, 0 < a → a ≤ 1 → 1 ≤ b → a < b →
      (1 - a) * (b - 1) / (b - a) ≤ (√(b / a) - 1) / (√(b / a) + 1)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < 1 →
      let R := ((1 + δ) / (1 - δ)) ^ 2
      (√R - 1) / (√R + 1) = δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c β y hc hβ hle
    have h6β : 0 < 6 * β := by positivity
    have hden : 0 < 1 + c / (6 * β) := by positivity
    rw [← one_div, le_div_iff₀ hden]
    have hmul : y ^ 2 * (1 + c / (6 * β)) = (6 * β * y ^ 2 + c * y ^ 2) / (6 * β) := by
      field_simp [h6β.ne']
    rw [hmul, div_le_one h6β]
    linarith
  · intro p L a b hp hpsum hmean hab hlo hhi
    have hba : 0 < b - a := sub_pos.mpr hab
    -- First deduce `a ≤ 1 ≤ b` from `∑ p L = 1`
    have ha1 : a ≤ 1 := by
      have : a = ∑ ω : Ω, p ω * a := by rw [← Finset.sum_mul, hpsum, one_mul]
      rw [this, ← hmean]; exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hlo ω) (hp ω)
    have hb1 : 1 ≤ b := by
      have : b = ∑ ω : Ω, p ω * b := by rw [← Finset.sum_mul, hpsum, one_mul]
      rw [this, ← hmean]; exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hhi ω) (hp ω)
    -- Pointwise chord bound: `max (L ω - 1) 0 ≤ ((b - 1) / (b - a)) * (L ω - a)`
    have hpt : ∀ ω : Ω, max (L ω - 1) 0 ≤ ((b - 1) / (b - a)) * (L ω - a) := fun ω => by
      apply max_le
      · rw [div_mul_eq_mul_div, le_div_iff₀ hba]
        have h1 : 0 ≤ (1 - a) * (b - L ω) := mul_nonneg (by linarith) (by linarith [hhi ω])
        nlinarith
      · exact mul_nonneg (div_nonneg (by linarith) hba.le) (by linarith [hlo ω])
    calc ∑ ω : Ω, p ω * max (L ω - 1) 0
        ≤ ∑ ω : Ω, p ω * (((b - 1) / (b - a)) * (L ω - a)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hp ω)
      _ = ((b - 1) / (b - a)) * (∑ ω : Ω, p ω * L ω - a * ∑ ω : Ω, p ω) := by
          have : ∀ ω : Ω, p ω * (((b - 1) / (b - a)) * (L ω - a)) =
              ((b - 1) / (b - a)) * (p ω * L ω - a * p ω) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (1 - a) * (b - 1) / (b - a) := by rw [hmean, hpsum]; ring
  · intro a b ha ha1 hb1 hab
    set r := √(b / a)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) ha)
    have hr_sq : r ^ 2 = b / a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
    have hb_eq : b = a * r ^ 2 := by rw [hr_sq]; field_simp [ha.ne']
    have hba : 0 < b - a := sub_pos.mpr hab
    have hr_gt1 : 1 < r := by
      have h1 : 1 < b / a := (one_lt_div ha).mpr hab
      have hsq : 1 < r ^ 2 := by linarith
      nlinarith
    rw [div_le_div_iff₀ hba (by linarith)]
    rw [hb_eq]
    -- `(1 - a)(a r² - 1)(r + 1) ≤ (r - 1)(a r² - a)` ↔ `0 ≤ (r - 1) (a r - 1)²`!
    have hfac : (r - 1) * (a * r ^ 2 - a) - (1 - a) * (a * r ^ 2 - 1) * (r + 1) =
        (r + 1) * (a * r - 1) ^ 2 := by ring
    have hnn : 0 ≤ (r + 1) * (a * r - 1) ^ 2 := by positivity
    linarith
  · intro δ hδ0 hδ1 R
    have h1m : 0 < 1 - δ := by linarith
    have hfrac : 0 < (1 + δ) / (1 - δ) := by positivity
    have hs : √R = (1 + δ) / (1 - δ) := Real.sqrt_sq hfrac.le
    rw [hs]
    have hden : (1 + δ) / (1 - δ) + 1 ≠ 0 := by positivity
    field_simp [h1m.ne', hden]
    ring

/-- Short-arc log bound, rank-one sharp constants, and massless scalar-plaquette control
(`docs/ym/wightman/gtg-information.md` §§3–4):
1. At `t = √(k / (B + k))` (`k ≥ 1`, `B > 0`, `r ≥ 1`, `a_G ≥ 0`),
   `-log (2^(-r) * exp (-B * a_G² * t² / 2) * (t / 100)^(4 * r * k))
     ≤ r * log 2 + k * (a_G² / 2 + 4 * r * log 100 + 2 * r * log (1 + B / k))`;
2. Rank-one sharp constant `k! * (3)_k^2 / (4^k * (3/2)_k)` equals `3/2`, `24/5`, `180/7` at `k = 1, 2, 3`;
3. Massless scalar-plaquette function `h(s) = cos s - (1/4) e^{3/2} cos (2 s) - (3/4) e^{-1/2}`:
   - `|h(s)| < 3` for all `s : ℝ`;
   - Gaussian mean `e^{-1/2} - (1/4) e^{3/2} e^{-2} - (3/4) e^{-1/2} = 0`;
   - Exact correlation `f(ρ) = e^{-1} (cosh ρ - (1/2) cosh (2 ρ) + (1/16) cosh (4 ρ) - 9/16)`
     satisfies `f(0) = f'(0) = f''(0) = f'''(0) = 0` and `f''''(0) = 9 e^{-1}` (so `f''''(0)/4! = 9 e^{-1}/24`);
   - Control difference `2 K (t^{-8} - (t² + 1)^{-4})` satisfies `t^{10} * 2 K (t^{-8} - (t² + 1)^{-4}) → 8 K`. -/
theorem path_info_short_arc_and_scalar_control :
    (∀ {B a_G : ℝ} {r k : ℕ}, 0 < B → 1 ≤ k →
      let t := √((k : ℝ) / (B + (k : ℝ)))
      let η := (2 : ℝ) ^ (-(r : ℝ)) * Real.exp (-B * a_G ^ 2 * t ^ 2 / 2) *
        (t / 100) ^ (4 * r * k);
      -Real.log η ≤ (r : ℝ) * Real.log 2 +
        (k : ℝ) * (a_G ^ 2 / 2 + 4 * (r : ℝ) * Real.log 100 +
          2 * (r : ℝ) * Real.log (1 + B / (k : ℝ)))) ∧
    (((1 : ℝ) * 3 ^ 2 / (4 * (3 / 2 : ℝ)) = 3 / 2) ∧
     ((2 : ℝ) * (3 * 4) ^ 2 / (4 ^ 2 * ((3 / 2 : ℝ) * (5 / 2))) = 24 / 5) ∧
     ((6 : ℝ) * (3 * 4 * 5) ^ 2 / (4 ^ 3 * ((3 / 2 : ℝ) * (5 / 2) * (7 / 2))) = 180 / 7)) ∧
    (∀ s : ℝ, |Real.cos s - (1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s) -
      (3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))| < 3) ∧
    (Real.exp (-(1 / 2 : ℝ)) - (1 / 4 : ℝ) * Real.exp (3 / 2) * Real.exp (-2) -
      (3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 0) ∧
    (let f : ℝ → ℝ := fun ρ => Real.exp (-1) * (Real.cosh ρ - (1 / 2 : ℝ) * Real.cosh (2 * ρ) +
        (1 / 16 : ℝ) * Real.cosh (4 * ρ) - 9 / 16)
     let f1 : ℝ → ℝ := fun ρ => Real.exp (-1) * (Real.sinh ρ - Real.sinh (2 * ρ) +
        (1 / 4 : ℝ) * Real.sinh (4 * ρ))
     let f2 : ℝ → ℝ := fun ρ => Real.exp (-1) * (Real.cosh ρ - 2 * Real.cosh (2 * ρ) +
        Real.cosh (4 * ρ))
     let f3 : ℝ → ℝ := fun ρ => Real.exp (-1) * (Real.sinh ρ - 4 * Real.sinh (2 * ρ) +
        4 * Real.sinh (4 * ρ))
     let f4 : ℝ → ℝ := fun ρ => Real.exp (-1) * (Real.cosh ρ - 8 * Real.cosh (2 * ρ) +
        16 * Real.cosh (4 * ρ))
     (∀ ρ, HasDerivAt f (f1 ρ) ρ ∧ HasDerivAt f1 (f2 ρ) ρ ∧ HasDerivAt f2 (f3 ρ) ρ ∧
       HasDerivAt f3 (f4 ρ) ρ) ∧
     f 0 = 0 ∧ f1 0 = 0 ∧ f2 0 = 0 ∧ f3 0 = 0 ∧ f4 0 = 9 * Real.exp (-1)) ∧
    (∀ K : ℝ, Tendsto (fun t : ℝ => t ^ 10 * (2 * K * (t ^ (-8 : ℝ) - (t ^ 2 + 1) ^ (-4 : ℝ))))
      atTop (𝓝 (8 * K))) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro B a_G r k hB hk t η
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hBk_pos : 0 < B + (k : ℝ) := by positivity
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hk_pos hBk_pos)
    have ht_sq : t ^ 2 = (k : ℝ) / (B + (k : ℝ)) := Real.sq_sqrt (div_nonneg hk_pos.le hBk_pos.le)
    have hlog_η : Real.log η = -(r : ℝ) * Real.log 2 - B * a_G ^ 2 * t ^ 2 / 2 +
        (4 * (r : ℝ) * (k : ℝ)) * (Real.log t - Real.log 100) := by
      dsimp [η]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow two_pos, Real.log_exp, Real.log_pow, Real.log_div ht_pos.ne' (by norm_num)]
      push_cast; ring
    have hlog_t : Real.log t = -(1 / 2 : ℝ) * Real.log (1 + B / (k : ℝ)) := by
      have h1 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
      have h2 : t ^ 2 = (1 + B / (k : ℝ))⁻¹ := by
        rw [ht_sq]; field_simp [hk_pos.ne', hBk_pos.ne']; ring
      rw [h2, Real.log_inv] at h1
      linarith
    have hB_le : B * t ^ 2 ≤ (k : ℝ) := by
      rw [ht_sq, mul_div_assoc', div_le_iff₀ hBk_pos]
      nlinarith
    have hterm : B * a_G ^ 2 * t ^ 2 / 2 ≤ (k : ℝ) * (a_G ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_right hB_le (div_nonneg (sq_nonneg a_G) zero_le_two)
      linarith
    rw [hlog_η, hlog_t]
    linarith
  · intro s
    -- `|cos s - (1/4) e^{3/2} cos (2s) - (3/4) e^{-1/2}| ≤ 1 + (1/4) e^{3/2} + (3/4) e^{-1/2} < 3`
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have he32 : Real.exp (3 / 2 : ℝ) < 5 := by
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 < 5 ^ 2 := by
        rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_natCast_mul]
        calc Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
          _ < 5 ^ 2 := by norm_num
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hem12 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have htri : |Real.cos s - (1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s) -
        (3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))| ≤
        |Real.cos s| + |(1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s)| +
        |(3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))| := by
      have h1 := abs_sub (Real.cos s - (1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s))
        ((3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)))
      have h2 := abs_sub (Real.cos s) ((1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s))
      linarith
    have hc1 : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
    have hc2 : |(1 / 4 : ℝ) * Real.exp (3 / 2) * Real.cos (2 * s)| ≤ (1 / 4 : ℝ) * Real.exp (3 / 2) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hc3 : |(3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))| = (3 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
      abs_of_pos (by positivity)
    linarith
  · rw [mul_assoc, ← Real.exp_add, show (3 / 2 : ℝ) + -2 = -(1 / 2 : ℝ) by norm_num]; ring
  · intro f f1 f2 f3 f4
    have hcd : ∀ (c ρ : ℝ), HasDerivAt (fun x => Real.cosh (c * x)) (c * Real.sinh (c * ρ)) ρ := fun c ρ => by
      have hl : HasDerivAt (fun x => c * x) c ρ := by simpa using (hasDerivAt_id' ρ).const_mul c
      exact ((Real.hasDerivAt_cosh (c * ρ)).comp ρ hl).congr_deriv (by ring)
    have hsd : ∀ (c ρ : ℝ), HasDerivAt (fun x => Real.sinh (c * x)) (c * Real.cosh (c * ρ)) ρ := fun c ρ => by
      have hl : HasDerivAt (fun x => c * x) c ρ := by simpa using (hasDerivAt_id' ρ).const_mul c
      exact ((Real.hasDerivAt_sinh (c * ρ)).comp ρ hl).congr_deriv (by ring)
    refine ⟨fun ρ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((((Real.hasDerivAt_cosh ρ).fun_sub ((hcd 2 ρ).const_mul (1 / 2))).fun_add
        ((hcd 4 ρ).const_mul (1 / 16))).sub_const (9 / 16)).const_mul (Real.exp (-1))).congr_deriv
        (by dsimp [f1]; ring)
    · exact ((((Real.hasDerivAt_sinh ρ).fun_sub (hsd 2 ρ)).fun_add
        ((hsd 4 ρ).const_mul (1 / 4))).const_mul (Real.exp (-1))).congr_deriv (by dsimp [f2]; ring)
    · exact ((((Real.hasDerivAt_cosh ρ).fun_sub ((hcd 2 ρ).const_mul 2)).fun_add
        (hcd 4 ρ)).const_mul (Real.exp (-1))).congr_deriv (by dsimp [f3]; ring)
    · exact ((((Real.hasDerivAt_sinh ρ).fun_sub ((hsd 2 ρ).const_mul 4)).fun_add
        ((hsd 4 ρ).const_mul 4)).const_mul (Real.exp (-1))).congr_deriv (by dsimp [f4]; ring)
    · dsimp [f]; simp; ring
    · dsimp [f1]; simp
    · dsimp [f2]; simp; ring
    · dsimp [f3]; simp
    · dsimp [f4]; simp; ring
  · intro K
    have hev : ∀ᶠ t : ℝ in atTop,
        t ^ 10 * (2 * K * (t ^ (-8 : ℝ) - (t ^ 2 + 1) ^ (-4 : ℝ))) =
          2 * K * ((4 + 6 * (t ^ 2)⁻¹ + 4 * ((t ^ 2)⁻¹) ^ 2 + ((t ^ 2)⁻¹) ^ 3) /
            (1 + (t ^ 2)⁻¹) ^ 4) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
      have ht2p1 : 0 < t ^ 2 + 1 := by positivity
      have h1u : 1 + (t ^ 2)⁻¹ ≠ 0 := by positivity
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast,
        show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht2p1.le, Real.rpow_natCast]
      field_simp [ht.ne', ht2_pos.ne', ht2p1.ne', h1u]
      ring
    rw [tendsto_congr' hev]
    have hu : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hnum : Tendsto (fun t : ℝ => 4 + 6 * (t ^ 2)⁻¹ + 4 * ((t ^ 2)⁻¹) ^ 2 + ((t ^ 2)⁻¹) ^ 3)
        atTop (𝓝 4) := by
      simpa using (((tendsto_const_nhds (x := (4 : ℝ))).add (hu.const_mul 6)).add
        ((hu.pow 2).const_mul 4)).add (hu.pow 3)
    have hden : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹) ^ 4) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu).pow 4
    have hlim := (hnum.div hden one_ne_zero).const_mul (2 * K)
    simpa [div_one, show 2 * K * 4 = 8 * K by ring] using hlim

/-! ## §2. Coded Transfer Perturbation & Gapless Control (`gtg-coded-transfer.md`) -/

/-- Coded-transfer normalized trace perturbation (`2 v`, `4 v`) and gapless two-mode control
(`docs/ym/wightman/gtg-coded-transfer.md` §§4, 6):
1. Normalized trace perturbation: in any normed space `E`, if `‖A - B‖ ≤ v * Z`, `|Z_A - Z| ≤ ‖A - B‖`,
   `‖A‖ = Z_A > 0`, `Z > 0`, then `‖Z_A⁻¹ • A - Z⁻¹ • B‖ ≤ 2 * v`;
2. Gapless control `λ_L = exp (-1 / L²)`, `T_L = L / 2`: as `L → ∞`,
   `(1 + λ_L^(2 T_L)) / (1 + λ_L^(T_L))² → 1 / 2` while `-L * log λ_L = 1 / L → 0`. -/
theorem coded_transfer_perturbation_and_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ (A B : E) {Z Z_A v : ℝ}, 0 < Z → 0 < Z_A → ‖A‖ = Z_A →
      ‖A - B‖ ≤ v * Z → |Z_A - Z| ≤ ‖A - B‖ →
      ‖Z_A⁻¹ • A - Z⁻¹ • B‖ ≤ 2 * v) ∧
    (Tendsto (fun L : ℝ => (1 + Real.exp (-1 / L ^ 2) ^ L) / (1 + Real.exp (-1 / L ^ 2) ^ (L / 2)) ^ 2)
      atTop (𝓝 (1 / 2)) ∧
     Tendsto (fun L : ℝ => -(L * Real.log (Real.exp (-1 / L ^ 2)))) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B Z Z_A v hZ hZA hAnorm hAB htr
    have hsplit : Z_A⁻¹ • A - Z⁻¹ • B = (Z_A⁻¹ - Z⁻¹) • A + Z⁻¹ • (A - B) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have htri := norm_add_le ((Z_A⁻¹ - Z⁻¹) • A) (Z⁻¹ • (A - B))
    rw [norm_smul, norm_smul, hAnorm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hZ)] at htri
    have hdiff : |Z_A⁻¹ - Z⁻¹| * Z_A = |Z_A - Z| / Z := by
      have h1 : Z_A⁻¹ - Z⁻¹ = -(Z_A - Z) / (Z_A * Z) := by field_simp [hZA.ne', hZ.ne']; ring
      rw [h1, abs_div, abs_neg, abs_of_pos (mul_pos hZA hZ)]
      field_simp [hZA.ne', hZ.ne']
    have h1 : |Z_A - Z| / Z ≤ v := (div_le_iff₀ hZ).mpr (htr.trans hAB)
    have h2 : Z⁻¹ * ‖A - B‖ ≤ v := by
      rw [← div_eq_inv_mul, div_le_iff₀ hZ]; exact hAB
    linarith
  · have hrew : ∀ᶠ L : ℝ in atTop,
        (1 + Real.exp (-1 / L ^ 2) ^ L) / (1 + Real.exp (-1 / L ^ 2) ^ (L / 2)) ^ 2 =
          (1 + Real.exp (-(L⁻¹))) / (1 + Real.exp (-(1 / 2 : ℝ) * L⁻¹)) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [← Real.exp_mul, ← Real.exp_mul]
      congr 2
      · congr 1; field_simp [hL.ne']
      · congr 2; field_simp [hL.ne']
    rw [tendsto_congr' hrew]
    have hinv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hneg : Tendsto (fun L : ℝ => -(L⁻¹)) atTop (𝓝 0) := by simpa using hinv.neg
    have hhalf : Tendsto (fun L : ℝ => -(1 / 2 : ℝ) * L⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (-(1 / 2 : ℝ))
    have he1 : Tendsto (fun L : ℝ => Real.exp (-(L⁻¹))) atTop (𝓝 1) := by
      have h : Tendsto (Real.exp ∘ fun L : ℝ => -(L⁻¹)) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hneg
      rw [Real.exp_zero] at h
      exact h
    have he2 : Tendsto (fun L : ℝ => Real.exp (-(1 / 2 : ℝ) * L⁻¹)) atTop (𝓝 1) := by
      have h : Tendsto (Real.exp ∘ fun L : ℝ => -(1 / 2 : ℝ) * L⁻¹) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hhalf
      rw [Real.exp_zero] at h
      exact h
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add he1
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add he2).pow 2
    have hlim : Tendsto (fun L : ℝ => (1 + Real.exp (-(L⁻¹))) /
        (1 + Real.exp (-(1 / 2 : ℝ) * L⁻¹)) ^ 2) atTop (𝓝 ((1 + 1 : ℝ) / (1 + 1) ^ 2)) :=
      hnum.div hden (by norm_num)
    simpa [show (1 + 1 : ℝ) / (1 + 1) ^ 2 = 1 / 2 by norm_num] using hlim
  · have hrew : ∀ᶠ L : ℝ in atTop,
        -(L * Real.log (Real.exp (-1 / L ^ 2))) = L⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [Real.log_exp]; field_simp [hL.ne']
    rw [tendsto_congr' hrew]
    exact tendsto_inv_atTop_zero

/-! ## §3. Local Patch Decoupling: Entropy Rate, Chord Log, Bianchi & Qubit Chain (`gtg-decoupling.md`) -/

/-- Local patch decoupling analytic bounds (`docs/ym/wightman/gtg-decoupling.md` §§2, 3, 5, 8):
1. Stationary modulus-chain relative entropy rate Eq. (2):
   for finite reversible `(Ω, ν, P)` with `ν_x ≥ 0`, `P_{xy} ≥ 0`, `∑_y P_{xy} = 1`, `ν_x P_{xy} = ν_y P_{yx}`,
   `v_x > 0`, `∑ ν_x v_x² = 1`, `Pv(x) = ∑_y P_{xy} v_y > 0`, `r = ∑ ν_x v_x Pv(x) > 0`:
   `(1 / r) * ∑_x ν_x v_x Pv(x) * log (v_x / Pv(x)) ≤ (1 - r) / r`;
2. Chord log bound (§3): for `0 < t < 1` and `x_i ∈ [0, 1]` with `∑_i x_i = S`,
   `-(1 / 2) * ∑_i log (1 - t * x_i) ≤ (S / 2) * (-log (1 - t))`;
3. 5-face Bianchi chord Cauchy (§5): if `0 ≤ d ≤ ∑_{q : Fin 5} d_q`, then `d² ≤ 5 ∑_{q : Fin 5} d_q²`;
4. Qubit chain telescoping bound (§8): in a Hilbert space `H`, for `k ≥ 1` and vectors `u : Fin k → H`
   with `∑_{j : Fin (k - 1)} ‖u j - u (j + 1)‖² ≤ q` and `‖(1 / k) ∑_j u j‖ ≤ k^{-1/2}`,
   we have `‖u 0‖ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) + √((k : ℝ) * q)`. -/
theorem patch_decoupling_analytic_bounds {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (∀ (ν v : Ω → ℝ) (P : Ω → Ω → ℝ),
      (∀ x, 0 ≤ ν x) → (∀ x y, 0 ≤ P x y) → (∀ x, 0 < v x) →
      (∀ x, 0 < ∑ y : Ω, P x y * v y) →
      ∑ x : Ω, ν x * (v x) ^ 2 = 1 →
      let Pv : Ω → ℝ := fun x => ∑ y : Ω, P x y * v y
      let r : ℝ := ∑ x : Ω, ν x * v x * Pv x
      0 < r →
      (1 / r) * ∑ x : Ω, ν x * v x * Pv x * Real.log (v x / Pv x) ≤ (1 - r) / r) ∧
    (∀ {t : ℝ} (x : ι → ℝ), 0 < t → t < 1 → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) →
      -(1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - t * x i) ≤
        ((∑ i : ι, x i) / 2) * (-Real.log (1 - t))) ∧
    (∀ {d : ℝ} (dq : Fin 5 → ℝ), 0 ≤ d → d ≤ ∑ q : Fin 5, dq q →
      d ^ 2 ≤ 5 * ∑ q : Fin 5, (dq q) ^ 2) ∧
    (∀ {k : ℕ} (hk : 1 ≤ k) (u : Fin k → H) {q : ℝ}, 0 ≤ q →
      (∑ j : Fin (k - 1), ‖u ⟨j.1, by omega⟩ - u ⟨j.1 + 1, by omega⟩‖ ^ 2 ≤ q) →
      ‖((k : ℝ)⁻¹) • ∑ j : Fin k, u j‖ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) →
      ‖u ⟨0, hk⟩‖ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) + √((k : ℝ) * q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν v P hν _hP hv hPv hnorm Pv r hr
    have hpt : ∀ x : Ω, ν x * v x * Pv x * Real.log (v x / Pv x) ≤
        ν x * (v x) ^ 2 - ν x * v x * Pv x := fun x => by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hv x) (hPv x))
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg (hν x) (hv x).le) (hPv x).le)
      have hPvn : Pv x ≠ 0 := (hPv x).ne'
      have hcan : ν x * v x * Pv x * (v x / Pv x - 1) = ν x * (v x) ^ 2 - ν x * v x * Pv x := by
        field_simp [hPvn]
      linarith
    have hsum : ∑ x : Ω, ν x * v x * Pv x * Real.log (v x / Pv x) ≤ 1 - r := by
      calc ∑ x : Ω, ν x * v x * Pv x * Real.log (v x / Pv x)
          ≤ ∑ x : Ω, (ν x * (v x) ^ 2 - ν x * v x * Pv x) := Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x : Ω, ν x * (v x) ^ 2) - r := Finset.sum_sub_distrib ..
        _ = 1 - r := by rw [hnorm]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hr.le
  · intro t x ht0 ht1 hx0 hx1
    -- Concavity of `u ↦ log (1 - t u)` on `[0, 1]`: `log (1 - t x) ≥ (1 - x) log 1 + x log (1 - t)`
    have hpt : ∀ i : ι, x i * Real.log (1 - t) ≤ Real.log (1 - t * x i) := fun i => by
      have hconc := strictConcaveOn_log_Ioi.concaveOn
      have h1_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
      have h1mt_mem : (1 - t : ℝ) ∈ Set.Ioi (0 : ℝ) := by show 0 < 1 - t; linarith
      have h := hconc.2 h1_mem h1mt_mem (sub_nonneg.mpr (hx1 i)) (hx0 i) (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
      have harg : (1 - x i) * 1 + x i * (1 - t) = 1 - t * x i := by ring
      rwa [harg] at h
    have hsum : (∑ i : ι, x i) * Real.log (1 - t) ≤ ∑ i : ι, Real.log (1 - t * x i) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hpt i
    linarith
  · intro d dq hd hle
    have h1 := pow_le_pow_left₀ hd hle 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) (fun _ => (1 : ℝ)) dq
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    exact h1.trans hcs
  · intro k hk u q hq hstep havg
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    -- Write `u 0 = (1/k) ∑ u_j + (1/k) ∑ (u 0 - u_j)`
    have hdecomp : u ⟨0, hk⟩ = ((k : ℝ)⁻¹ • ∑ j : Fin k, u j) +
        ((k : ℝ)⁻¹ • ∑ j : Fin k, (u ⟨0, hk⟩ - u j)) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin k, u j + (u ⟨0, hk⟩ - u j) = u ⟨0, hk⟩ := fun j => by abel
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    -- Bound every `‖u 0 - u j‖ ≤ ∑_{m < k - 1} ‖u m - u (m + 1)‖ ≤ √((k - 1) * q) ≤ √(k * q)`
    have htotal_step : ∑ m : Fin (k - 1), ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖ ≤ √((k : ℝ) * q) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k - 1)))
        (fun _ => (1 : ℝ)) (fun m => ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      have hsq : (∑ m : Fin (k - 1), ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖) ^ 2 ≤ (k : ℝ) * q := by
        calc (∑ m : Fin (k - 1), ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖) ^ 2
            ≤ ((k - 1 : ℕ) : ℝ) * ∑ m : Fin (k - 1), ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖ ^ 2 := hcs
          _ ≤ (k : ℝ) * q := mul_le_mul hkm1 hstep (Finset.sum_nonneg fun _ _ => sq_nonneg _) hk_pos.le
      have hnn : 0 ≤ ∑ m : Fin (k - 1), ‖u ⟨m.1, by omega⟩ - u ⟨m.1 + 1, by omega⟩‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hsq_r : (√((k : ℝ) * q)) ^ 2 = (k : ℝ) * q := Real.sq_sqrt (mul_nonneg hk_pos.le hq)
      nlinarith [Real.sqrt_nonneg ((k : ℝ) * q)]
    have hdiff_j : ∀ j : Fin k, ‖u ⟨0, hk⟩ - u j‖ ≤ √((k : ℝ) * q) := by
      intro ⟨j, hj⟩
      have hind : ∀ m : ℕ, (hm : m < k) →
          ‖u ⟨0, hk⟩ - u ⟨m, hm⟩‖ ≤
            ∑ i ∈ (Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < m),
              ‖u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩‖ := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have htri : ‖u ⟨0, hk⟩ - u ⟨m + 1, hm⟩‖ ≤
              ‖u ⟨0, hk⟩ - u ⟨m, by omega⟩‖ + ‖u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩‖ := by
            have : u ⟨0, hk⟩ - u ⟨m + 1, hm⟩ =
                (u ⟨0, hk⟩ - u ⟨m, by omega⟩) + (u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩) := by abel
            rw [this]; exact norm_add_le ..
          have hfilt : (Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < m + 1) =
              insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < m)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨m, by omega⟩ : Fin (k - 1)) ∉
              (Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < m) := by simp
          rw [hfilt, Finset.sum_insert hnot]
          linarith [ih (by omega)]
      have hsub : ∑ i ∈ (Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < j),
          ‖u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩‖ ≤
          ∑ i : Fin (k - 1), ‖u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩‖ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
      exact (hind j hj).trans (hsub.trans htotal_step)
    have hrem : ‖(k : ℝ)⁻¹ • ∑ j : Fin k, (u ⟨0, hk⟩ - u j)‖ ≤ √((k : ℝ) * q) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * ‖∑ j : Fin k, (u ⟨0, hk⟩ - u j)‖
          ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, ‖u ⟨0, hk⟩ - u j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hk_pos.le)
        _ ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, √((k : ℝ) * q) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiff_j j) (inv_nonneg.mpr hk_pos.le)
        _ = √((k : ℝ) * q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    calc ‖u ⟨0, hk⟩‖
        = ‖(k : ℝ)⁻¹ • ∑ j : Fin k, u j + (k : ℝ)⁻¹ • ∑ j : Fin k, (u ⟨0, hk⟩ - u j)‖ :=
          congr_arg (‖·‖) hdecomp
      _ ≤ ‖(k : ℝ)⁻¹ • ∑ j : Fin k, u j‖ + ‖(k : ℝ)⁻¹ • ∑ j : Fin k, (u ⟨0, hk⟩ - u j)‖ :=
          norm_add_le ..
      _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) + √((k : ℝ) * q) := add_le_add havg hrem

end YMMassGap.GTGInfoCodeDecoupling
