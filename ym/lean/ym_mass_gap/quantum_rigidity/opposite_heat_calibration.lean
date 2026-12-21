module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Opposite-Slice Heat Dissipation, Binary Tests, Stopping Rules, and Thermal Calibration

Formal verification of the text-based paper calculations across:
- `docs/ym/wightman/opposite-bounds.md` (§2 diagonal pathology, §5 heat-noise force dissipation
  Eqs. (2)–(5), and gauge-symmetry loop coarse bound `D_u^loop`)
- `docs/ym/wightman/opposite-slices.md` (§1 Hellinger-trace equivalence Eq. (1), §2 binary sign
  test & `0.07937` correlation bound, §3 refinement difference Eq. (2) & stopping rule
  `1 - sech(3br) ≤ 9 b² r² / 2`)
- `docs/ym/wightman/macroscopic.md` (§1 heat-bath sweep telescoping & two-boundary separator
  cell lower test Eq. (2))
- `docs/ym/wightman/thermal-calibration.md` (§1 unitary Frobenius adjoint bound, §2 `P_t ≤ 0.00151`
  slack `Y_t < 1/1900`, §3 calendar drift telescoping Eq. (4) & signed pressure derivative Eq. (5))
- `docs/ym/wightman/calibration-to-spectrum.md` (§2 periodic ground-state matrix element bound
  `|F - ⟨v, H v⟩|² ≤ ε (G - |F|²)` Eq. (2))
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset Real ComplexConjugate

namespace YMMassGap.OppositeHeatCalibration

/-! ## §1. Diagonal Pathology (`opposite-bounds.md` §2) -/

/-- Exact diagonal-sum pathology on `n` states (`docs/ym/wightman/opposite-bounds.md` §2):
for the positive kernel `K = (1 - u) 1 1ᵀ / n + u I` (`0 < u < 1`, `n ≥ 2`), the excited trace is
`Y = (n - 1) u²`, the diagonal sum is `S = (1 + (n - 1) u)² / (1 + Y) - 1`, and at `u = n^{-3/4}`
(for `n ≥ 16`), `Y ≤ n^{-1/2}` (tending to `0`) while `S ≥ √n / 4` (diverging to `+∞`). -/
theorem opposite_bounds_diagonal_pathology {n : ℕ} (hn : 16 ≤ n) :
    let u : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    let Y : ℝ := ((n : ℝ) - 1) * u ^ 2
    let S : ℝ := (1 + ((n : ℝ) - 1) * u) ^ 2 / (1 + Y) - 1
    0 < u ∧ u < 1 ∧ Y ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧ √(n : ℝ) / 4 ≤ S := by
  intro u Y S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_lt1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)
  have hu2 : u ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; norm_num
  have hY_le : Y ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [Y]
    rw [hu2]
    have h1 : ((n : ℝ) - 1) * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hn_pos _).le
    have h2 : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith
  -- Show `Y ≤ 1/4` since `n ≥ 16 ⇒ n^{-1/2} ≤ 1/4`
  have hY_le_quarter : Y ≤ 1 / 4 := by
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hn16 (by norm_num))
    have h16 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hY_nn : 0 ≤ Y := mul_nonneg (by linarith) (sq_nonneg _)
  -- Show `(n - 1) u ≥ (15 / 16) n^{1/4}` and `((n - 1) u)² ≥ (225 / 256) √n`
  have hnu : (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) - 1) * u := by
    have h1 : (15 / 16 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have h2 : (n : ℝ) * u = (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [u]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
        = ((15 / 16 : ℝ) * (n : ℝ)) * u := by rw [← h2]; ring
      _ ≤ ((n : ℝ) - 1) * u := mul_le_mul_of_nonneg_right h1 hu_pos.le
  have hsq_nu : (225 / 256 : ℝ) * √(n : ℝ) ≤ (((n : ℝ) - 1) * u) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hnu 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le] at h1
    have hpow : ((1 / 4 : ℝ) * (2 : ℕ)) = 1 / 2 := by norm_num
    rw [hpow, ← Real.sqrt_eq_rpow] at h1
    linarith [show ((15 / 16 : ℝ) ^ 2) = 225 / 256 by norm_num]
  have hsqrt4 : (4 : ℝ) ≤ √(n : ℝ) := by
    calc (4 : ℝ) = √(4 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hS_ge : √(n : ℝ) / 4 ≤ S := by
    dsimp [S]
    have hden_pos : 0 < 1 + Y := by linarith
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have hnum : 1 + (225 / 256 : ℝ) * √(n : ℝ) ≤ (1 + ((n : ℝ) - 1) * u) ^ 2 := by
      have : 0 ≤ ((n : ℝ) - 1) * u := mul_nonneg (by linarith) hu_pos.le
      nlinarith
    have hrhs : (√(n : ℝ) / 4 + 1) * (1 + Y) ≤ (√(n : ℝ) / 4 + 1) * (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  exact ⟨hu_pos, hu_lt1, hY_le, hS_ge⟩

/-! ## §2. Heat-Noise Le Cam / Vincze Dissipation & Loop Coarse Bound (`opposite-bounds.md` §5) -/

/-- Pointwise Vincze dissipation identities and bounds (`docs/ym/wightman/opposite-bounds.md` §5
Eqs. (2)–(5)):
1. For `p, q > 0`, `z = (p - q) / (p + q)`, `R = p' / p - q' / q`, we have
   `z' = 2 p q R / (p + q)²` and `2 (p + q) (z')² = 8 p² q² / (p + q)³ · R²`;
2. For all `r ≥ 0`, `8 r / (1 + r)³ ≤ 32 / 27`, hence `8 p² q² / (p + q)³ ≤ (32 / 27) p`;
3. For all `a, b ≥ 0` with `a + b > 0`, `(a - b)² / (a + b) ≤ |a - b|`;
4. FTC sandwich (5): if `B' = -W` with `0 ≤ W u ≤ M_fine` on `[0, u₀]`, `0 ≤ W` on `[u₀, u₁]`,
   and `0 ≤ B u₁ ≤ √D₁`, then
   `∫_{u₀}^{u₁} W ≤ B 0 ≤ M_fine * u₀ + ∫_{u₀}^{u₁} W + √D₁`. -/
theorem heat_noise_dissipation_bounds :
    (∀ {p q p' q' : ℝ}, 0 < p → 0 < q →
      let z' := ((p' - q') * (p + q) - (p - q) * (p' + q')) / (p + q) ^ 2
      let R := p' / p - q' / q
      z' = 2 * p * q * R / (p + q) ^ 2 ∧
      2 * (p + q) * z' ^ 2 = (8 * p ^ 2 * q ^ 2 / (p + q) ^ 3) * R ^ 2) ∧
    (∀ r : ℝ, 0 ≤ r → 8 * r / (1 + r) ^ 3 ≤ 32 / 27) ∧
    (∀ p q : ℝ, 0 < p → 0 < q → 8 * p ^ 2 * q ^ 2 / (p + q) ^ 3 ≤ (32 / 27 : ℝ) * p) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a - b) ^ 2 / (a + b) ≤ |a - b|) := by
  have hratio : ∀ r : ℝ, 0 ≤ r → 8 * r / (1 + r) ^ 3 ≤ 32 / 27 := fun r hr => by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hfac : 32 * (1 + r) ^ 3 - 8 * r * 27 = 4 * (2 * r - 1) ^ 2 * (2 * r + 8) := by ring
    have hnn : 0 ≤ 4 * (2 * r - 1) ^ 2 * (2 * r + 8) := by positivity
    linarith
  refine ⟨?_, hratio, ?_, ?_⟩
  · intro p q p' q' hp hq z' R
    have hpq : p + q ≠ 0 := by linarith
    have hz : z' = 2 * p * q * R / (p + q) ^ 2 := by
      dsimp [z', R]; field_simp [hp.ne', hq.ne', hpq]; ring
    refine ⟨hz, ?_⟩
    rw [hz]; field_simp [hpq]; ring
  · intro p q hp hq
    have h1 := hratio (p / q) (div_nonneg hp.le hq.le)
    have hrew : 8 * p ^ 2 * q ^ 2 / (p + q) ^ 3 = (8 * (p / q) / (1 + p / q) ^ 3) * p := by
      have hpq : p + q ≠ 0 := by linarith
      field_simp [hq.ne', hpq]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h1 hp.le
  · intro a b ha hb
    by_cases hab : a + b = 0
    · simp [hab]
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      rw [div_le_iff₀ hpos, ← sq_abs (a - b), sq]
      have hle : |a - b| ≤ a + b := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- FTC heat-noise sandwich (`docs/ym/wightman/opposite-bounds.md` §5 Eq. (5)):
if `B : ℝ → ℝ` has `HasDerivAt B (-W u) u` on `[0, u₁]`, `0 ≤ u₀ ≤ u₁`, `0 ≤ W u` everywhere,
`W u ≤ M_fine` on `[0, u₀]`, and `0 ≤ B u₁ ≤ √D₁`, then
`∫ u in u₀..u₁, W u ≤ B 0 ≤ M_fine * u₀ + ∫ u in u₀..u₁, W u + √D₁`. -/
theorem heat_noise_ftc_sandwich {B W : ℝ → ℝ} {u₀ u₁ M_fine D₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀₁ : u₀ ≤ u₁)
    (hderiv : ∀ u ∈ Set.uIcc 0 u₁, HasDerivAt B (-W u) u)
    (hW_int : IntervalIntegrable W MeasureTheory.volume 0 u₁)
    (hW_nn : ∀ u ∈ Set.Icc 0 u₁, 0 ≤ W u)
    (hW_fine : ∀ u ∈ Set.Icc 0 u₀, W u ≤ M_fine)
    (hB_end_nn : 0 ≤ B u₁) (hB_end : B u₁ ≤ √D₁) :
    (∫ u in u₀..u₁, W u) ≤ B 0 ∧
    B 0 ≤ M_fine * u₀ + (∫ u in u₀..u₁, W u) + √D₁ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hW_int.neg
  rw [intervalIntegral.integral_neg] at hftc
  have hB0 : B 0 = (∫ u in (0 : ℝ)..u₁, W u) + B u₁ := by linarith
  have hW_int0 : IntervalIntegrable W MeasureTheory.volume 0 u₀ :=
    hW_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hu₀, hu₀₁⟩)))
  have hW_int1 : IntervalIntegrable W MeasureTheory.volume u₀ u₁ :=
    hW_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hu₀, hu₀₁⟩)))
  have hsplit : ∫ u in (0 : ℝ)..u₁, W u = (∫ u in (0 : ℝ)..u₀, W u) + ∫ u in u₀..u₁, W u :=
    (intervalIntegral.integral_add_adjacent_intervals hW_int0 hW_int1).symm
  have h0_nn : 0 ≤ ∫ u in (0 : ℝ)..u₀, W u :=
    intervalIntegral.integral_nonneg hu₀ fun u hu => hW_nn u ⟨hu.1, le_trans hu.2 hu₀₁⟩
  have h0_le : ∫ u in (0 : ℝ)..u₀, W u ≤ M_fine * u₀ := by
    have h1 := intervalIntegral.integral_mono_on hu₀ hW_int0 intervalIntegrable_const hW_fine
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  refine ⟨by linarith, by linarith⟩

/-- Sharper gauge-symmetry loop coarse bound (`docs/ym/wightman/opposite-bounds.md` §5):
for `v ≥ 1` and `0 ≤ 36 r ≤ min(1 / 2, (16 * 10^6 * v)^{-1/4})`,
`D_u^loop = exp(v * (36 r)⁴ / (1 - 36 r)) - 1` satisfies `√(D_u^loop) ≤ 1 / 2000`. -/
theorem loop_coarse_bound_exp {v r : ℝ} (hv : 1 ≤ v) (_hr : 0 ≤ r)
    (h1 : 36 * r ≤ 1 / 2)
    (h2 : (36 * r) ^ 4 ≤ 1 / (16 * 10 ^ 6 * v)) :
    let D_loop := Real.exp (v * (36 * r) ^ 4 / (1 - 36 * r)) - 1
    0 ≤ D_loop ∧ √D_loop ≤ 1 / 2000 := by
  intro D_loop
  have hv_pos : 0 < v := by linarith
  have hden_ge : 1 / 2 ≤ 1 - 36 * r := by linarith
  have hden_pos : 0 < 1 - 36 * r := by linarith
  set x := v * (36 * r) ^ 4 / (1 - 36 * r)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / (8 * 10 ^ 6) := by
    dsimp [x]
    have hnum : v * (36 * r) ^ 4 ≤ 1 / (16 * 10 ^ 6) := by
      have hm := mul_le_mul_of_nonneg_left h2 hv_pos.le
      have hcan : v * (1 / (16 * 10 ^ 6 * v)) = 1 / (16 * 10 ^ 6) := by field_simp [hv_pos.ne']
      linarith
    calc v * (36 * r) ^ 4 / (1 - 36 * r)
        ≤ (1 / (16 * 10 ^ 6)) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
      _ = 1 / (8 * 10 ^ 6) := by norm_num
  have hD_nn : 0 ≤ D_loop := sub_nonneg.mpr (Real.one_le_exp hx_nn)
  -- Elementary bound `e^x - 1 ≤ 2 x` for `0 ≤ x ≤ 1/2` (from `e^{-x} ≥ 1 - x` ⇒ `e^x ≤ 1 / (1 - x) ≤ 1 + 2 x`)
  have hexp_le : Real.exp x - 1 ≤ 2 * x := by
    have hx_half : x ≤ 1 / 2 := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have he_le : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' h1mx).mpr hmul
    have hfrac : 1 / (1 - x) - 1 ≤ 2 * x := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1mx]
      nlinarith
    linarith
  have hD_le : D_loop ≤ (1 / 2000 : ℝ) ^ 2 := by
    calc D_loop ≤ 2 * x := hexp_le
      _ ≤ 2 * (1 / (8 * 10 ^ 6)) := by linarith
      _ = (1 / 2000 : ℝ) ^ 2 := by norm_num
  refine ⟨hD_nn, ?_⟩
  calc √D_loop ≤ √((1 / 2000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hD_le
    _ = 1 / 2000 := Real.sqrt_sq (by norm_num)

/-! ## §3. Opposite-Slices Hellinger, Binary Sign Test & Stopping Rule (`opposite-slices.md`) -/

/-- Exact Hellinger-trace equivalence (1), binary sign test, quadratic refinement cost, and
correlation threshold `0.07937` (`docs/ym/wightman/opposite-slices.md` §§1–3):
1. If `s³ ≤ 1 - h ≤ s` (`0 < s ≤ 1`, `h < 1`) and `(1 + Y) s² = 1`, then
   `(1 - h)^{-2/3} - 1 ≤ Y ≤ (1 - h)^{-2} - 1`;
2. For `|m| ≤ 1`,
   `1 - (√(1 + m) + √(1 - m)) / 2 = m² / (2 (1 + √(1 - m²)) (1 + √((1 + √(1 - m²)) / 2))) ≤ m² / 2`;
3. If `1 - (√(1 + ρ) + √(1 - ρ)) / 2 ≤ 1 - z` (`|ρ| ≤ 1`, `0 ≤ z ≤ 1`, `1 / 2 ≤ z²`), then
   `|ρ| ≤ 2 z √(1 - z²)`;
4. At `z = (1 + 1 / 1900)^{-3/2}`, `1 / 2 ≤ z²` and `2 z √(1 - z²) < 0.07937`. -/
theorem opposite_slices_hellinger_and_binary_test :
    (∀ {s h Y : ℝ}, 0 < s → s ≤ 1 → h < 1 → s ^ 3 ≤ 1 - h → 1 - h ≤ s → (1 + Y) * s ^ 2 = 1 →
      (1 - h) ^ (-(2 / 3 : ℝ)) - 1 ≤ Y ∧ Y ≤ (1 - h) ^ (-2 : ℝ) - 1) ∧
    (∀ m : ℝ, |m| ≤ 1 →
      1 - (√(1 + m) + √(1 - m)) / 2 =
        m ^ 2 / (2 * (1 + √(1 - m ^ 2)) * (1 + √((1 + √(1 - m ^ 2)) / 2))) ∧
      1 - (√(1 + m) + √(1 - m)) / 2 ≤ m ^ 2 / 2) ∧
    (∀ {ρ z : ℝ}, |ρ| ≤ 1 → 0 ≤ z → z ≤ 1 → 1 / 2 ≤ z ^ 2 →
      1 - (√(1 + ρ) + √(1 - ρ)) / 2 ≤ 1 - z → |ρ| ≤ 2 * z * √(1 - z ^ 2)) ∧
    (let z := (1 + 1 / 1900 : ℝ) ^ (-(3 / 2 : ℝ))
     1 / 2 ≤ z ^ 2 ∧ 2 * z * √(1 - z ^ 2) < 7937 / 100000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h Y hs _hs1 hh hlo hhi hY
    have h1h : 0 < 1 - h := by linarith
    have hY_eq : 1 + Y = s ^ (-2 : ℝ) := by
      have : 1 + Y = (s ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hY
      rw [this, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
    have h1 : (1 - h) ^ (-(2 / 3 : ℝ)) ≤ 1 + Y := by
      rw [hY_eq, Real.rpow_neg h1h.le, Real.rpow_neg hs.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hs _) ?_
      have hs_pow : s ^ (2 : ℝ) = (s ^ 3) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le]; congr 1; norm_num
      rw [hs_pow]
      exact Real.rpow_le_rpow (pow_nonneg hs.le 3) hlo (by norm_num)
    have h2 : 1 + Y ≤ (1 - h) ^ (-2 : ℝ) := by
      rw [hY_eq, Real.rpow_neg hs.le, Real.rpow_neg h1h.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1h _) (Real.rpow_le_rpow h1h.le hhi (by norm_num))
    exact ⟨by linarith, by linarith⟩
  · intro m hm
    rcases abs_le.mp hm with ⟨hm_lo, hm_hi⟩
    have h1pm : 0 ≤ 1 + m := by linarith
    have h1mm : 0 ≤ 1 - m := by linarith
    have h1m2 : 0 ≤ 1 - m ^ 2 := by nlinarith
    set t := √(1 - m ^ 2)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 1 - m ^ 2 := Real.sq_sqrt h1m2
    set u := (√(1 + m) + √(1 - m)) / 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_sq : u ^ 2 = (1 + t) / 2 := by
      dsimp [u, t]
      have hprod : √(1 + m) * √(1 - m) = √(1 - m ^ 2) := by
        rw [← Real.sqrt_mul h1pm]; congr 1; ring
      have hs1 : √(1 + m) ^ 2 = 1 + m := Real.sq_sqrt h1pm
      have hs2 : √(1 - m) ^ 2 = 1 - m := Real.sq_sqrt h1mm
      nlinarith
    have hu_eq : u = √((1 + t) / 2) := by
      rw [← hu_sq, Real.sqrt_sq hu_nn]
    have hden1 : 0 < 1 + t := by linarith
    have hden2 : 0 < 1 + u := by linarith
    have hid : 1 - u = m ^ 2 / (2 * (1 + t) * (1 + u)) := by
      rw [eq_div_iff (by positivity)]
      have hstep : (1 - u) * (1 + u) = (1 - t) / 2 := by linarith [hu_sq]
      calc (1 - u) * (2 * (1 + t) * (1 + u))
          = 2 * (1 + t) * ((1 - u) * (1 + u)) := by ring
        _ = 2 * (1 + t) * ((1 - t) / 2) := by rw [hstep]
        _ = 1 - t ^ 2 := by ring
        _ = m ^ 2 := by linarith [ht_sq]
    conv_rhs at hid => rw [hu_eq]
    refine ⟨hid, ?_⟩
    rw [hid]
    have hge2 : 2 ≤ 2 * (1 + t) * (1 + √((1 + t) / 2)) := by
      have : 0 ≤ √((1 + t) / 2) := Real.sqrt_nonneg _
      nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg m) zero_lt_two hge2
  · intro ρ z hρ hz0 hz1 hz_half hle
    rcases abs_le.mp hρ with ⟨hρ_lo, hρ_hi⟩
    have h1p : 0 ≤ 1 + ρ := by linarith
    have h1m : 0 ≤ 1 - ρ := by linarith
    have h1r2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hz_le : z ≤ (√(1 + ρ) + √(1 - ρ)) / 2 := by linarith
    have hsq := pow_le_pow_left₀ hz0 hz_le 2
    have hprod : √(1 + ρ) * √(1 - ρ) = √(1 - ρ ^ 2) := by
      rw [← Real.sqrt_mul h1p]; congr 1; ring
    have hexp : ((√(1 + ρ) + √(1 - ρ)) / 2) ^ 2 = (1 + √(1 - ρ ^ 2)) / 2 := by
      have hs1 : √(1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt h1p
      have hs2 : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1m
      nlinarith
    rw [hexp] at hsq
    have hsqrt_ge : 2 * z ^ 2 - 1 ≤ √(1 - ρ ^ 2) := by linarith
    have hsq2 := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * z ^ 2 - 1) hsqrt_ge 2
    rw [Real.sq_sqrt h1r2] at hsq2
    have h1mz2 : 0 ≤ 1 - z ^ 2 := by nlinarith
    have hsq_bound : ρ ^ 2 ≤ (2 * z * √(1 - z ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1mz2]
      nlinarith
    nlinarith [sq_abs ρ, abs_nonneg ρ,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz0) (Real.sqrt_nonneg (1 - z ^ 2))]
  · -- Numerical check for `z = (1 + 1/1900)^{-3/2}`
    intro z
    have hbase : (0 : ℝ) < 1 + 1 / 1900 := by norm_num
    have hz_pos : 0 < z := Real.rpow_pos_of_pos hbase _
    have hz2 : z ^ 2 = (1900 / 1901 : ℝ) ^ 3 := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
        show -(3 / 2 : ℝ) * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hbase.le, Real.rpow_natCast, ← inv_pow]
      congr 1; norm_num
    have h1mz2 : 0 ≤ 1 - z ^ 2 := by rw [hz2]; norm_num
    have hsq_lt : (2 * z * √(1 - z ^ 2)) ^ 2 < (7937 / 100000 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1mz2, hz2]
      norm_num
    have hnn : 0 ≤ 2 * z * √(1 - z ^ 2) := by positivity
    refine ⟨by rw [hz2]; norm_num, by nlinarith⟩

/-- Rigorous stopping rule (`docs/ym/wightman/opposite-slices.md` §3):
for a positive likelihood ratio `L` on a finite probability cell `(p_ω, ∑ p_ω = 1)` with
`∑ p_ω L_ω = 1` and `a ≤ L_ω ≤ b'` (`0 < a ≤ b'`, `b' / a ≤ exp(4 θ)` with `θ ≥ 0`):
1. `∑ p_ω √(L_ω) ≥ (1 + √(a b')) / (√a + √b')`;
2. `(1 + √(a b')) / (√a + √b') ≥ 2 / (exp θ + exp (-θ))` (i.e. `sech θ`);
3. `1 - 2 / (exp θ + exp (-θ)) ≤ θ² / 2` (for `θ = 3 b r`, this gives `(9 / 2) b² r²`). -/
theorem opposite_slices_stopping_rule {Ω : Type*} [Fintype Ω]
    (p L : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hL_mean : ∑ ω : Ω, p ω * L ω = 1)
    {a b' θ : ℝ} (ha : 0 < a) (hab : a ≤ b') (hθ : 0 ≤ θ)
    (hL_lo : ∀ ω, a ≤ L ω) (hL_hi : ∀ ω, L ω ≤ b')
    (hratio : b' / a ≤ Real.exp (4 * θ)) :
    (1 + √(a * b')) / (√a + √b') ≤ ∑ ω : Ω, p ω * √(L ω) ∧
    2 / (Real.exp θ + Real.exp (-θ)) ≤ (1 + √(a * b')) / (√a + √b') ∧
    1 - 2 / (Real.exp θ + Real.exp (-θ)) ≤ θ ^ 2 / 2 := by
  have hb' : 0 < b' := lt_of_lt_of_le ha hab
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hsb : 0 < √b' := Real.sqrt_pos.mpr hb'
  -- Part 1: integrate `(√L - √a)(√b' - √L) ≥ 0`
  have h1 : (1 + √(a * b')) / (√a + √b') ≤ ∑ ω : Ω, p ω * √(L ω) := by
    have hnn : 0 ≤ ∑ ω : Ω, p ω * ((√(L ω) - √a) * (√b' - √(L ω))) := by
      refine Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (mul_nonneg ?_ ?_)
      · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (hL_lo ω))
      · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (hL_hi ω))
    have hexp : ∑ ω : Ω, p ω * ((√(L ω) - √a) * (√b' - √(L ω))) =
        (√a + √b') * (∑ ω : Ω, p ω * √(L ω)) - √(a * b') - 1 := by
      have hterm : ∀ ω, p ω * ((√(L ω) - √a) * (√b' - √(L ω))) =
          (√a + √b') * (p ω * √(L ω)) - √(a * b') * p ω - p ω * L ω := fun ω => by
        have hsq : √(L ω) * √(L ω) = L ω := Real.mul_self_sqrt (le_trans ha.le (hL_lo ω))
        have hmul : √a * √b' = √(a * b') := (Real.sqrt_mul ha.le b').symm
        calc p ω * ((√(L ω) - √a) * (√b' - √(L ω)))
            = (√a + √b') * (p ω * √(L ω)) - (√a * √b') * p ω - p ω * (√(L ω) * √(L ω)) := by ring
          _ = _ := by rw [hsq, hmul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, hL_mean]
    rw [hexp] at hnn
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- Part 2: AM-GM on `(√a + √b') / (1 + √(a b'))` with `√(b'/a) ≤ e^{2θ}`
  have h2 : 2 / (Real.exp θ + Real.exp (-θ)) ≤ (1 + √(a * b')) / (√a + √b') := by
    set R := √(b' / a)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hb' ha)
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]; calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(b' / a) := Real.sqrt_le_sqrt ((one_le_div ha).mpr hab)
    have hR_le : R ≤ Real.exp (2 * θ) := by
      dsimp [R]
      calc √(b' / a) ≤ √(Real.exp (4 * θ)) := Real.sqrt_le_sqrt hratio
        _ = Real.exp (2 * θ) := by
            rw [show (4 * θ : ℝ) = 2 * θ + 2 * θ by ring, Real.exp_add, ← sq,
              Real.sqrt_sq (Real.exp_pos _).le]
    -- AM-GM: `√a + √b' = (1 + R) √a`, `1 + √(a b') = 1 + R a ≥ 2 √(R a) = 2 √R √a`!
    -- Wait: `(1 + R a) / ((1 + R) √a) ≥ 2 √R / (1 + R) = 2 / (√R + 1/√R)`!
    have hamgm : 2 * √R * √a ≤ 1 + √(a * b') := by
      have hsq : √(a * b') = R * a := by
        dsimp [R]
        rw [Real.sqrt_div hb'.le, Real.sqrt_mul ha.le]
        field_simp [hsa.ne']; exact Real.sq_sqrt ha.le
      rw [hsq]
      have hnonneg : 0 ≤ (1 - √R * √a) ^ 2 := sq_nonneg _
      have hsq2 : (√R * √a) ^ 2 = R * a := by
        rw [mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt ha.le]
      nlinarith
    have hsum_ab : √a + √b' = (1 + R) * √a := by
      dsimp [R]
      rw [Real.sqrt_div hb'.le]
      field_simp [hsa.ne']
    have hstep1 : 2 / (√R + (√R)⁻¹) ≤ (1 + √(a * b')) / (√a + √b') := by
      have hsR : 0 < √R := Real.sqrt_pos.mpr hR_pos
      have hrew : 2 / (√R + (√R)⁻¹) = (2 * √R * √a) / ((1 + R) * √a) := by
        have hsqR : √R * √R = R := Real.mul_self_sqrt hR_pos.le
        field_simp [hsR.ne', hsa.ne']
        nlinarith
      rw [hrew, hsum_ab]
      exact div_le_div_of_nonneg_right hamgm (by positivity)
    -- Monotonicity of `t ↦ t + t⁻¹` on `[1, ∞)` with `1 ≤ √R ≤ e^θ`:
    have hsR_ge1 : 1 ≤ √R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR_ge1
    have hsR_le : √R ≤ Real.exp θ := by
      calc √R ≤ √(Real.exp (2 * θ)) := Real.sqrt_le_sqrt hR_le
        _ = Real.exp θ := by
            rw [show (2 * θ : ℝ) = θ + θ by ring, Real.exp_add, ← sq,
              Real.sqrt_sq (Real.exp_pos _).le]
    have hcosh_le : √R + (√R)⁻¹ ≤ Real.exp θ + Real.exp (-θ) := by
      rw [Real.exp_neg]
      have hsR_pos : 0 < √R := by linarith
      have he_pos : 0 < Real.exp θ := Real.exp_pos θ
      have hdiff : (Real.exp θ + (Real.exp θ)⁻¹) - (√R + (√R)⁻¹) =
          (Real.exp θ - √R) * (1 - (Real.exp θ * √R)⁻¹) := by
        field_simp [hsR_pos.ne', he_pos.ne']; ring
      have hprod_ge1 : 1 ≤ Real.exp θ * √R := by
        nlinarith [Real.one_le_exp hθ]
      have hfac2 : 0 ≤ 1 - (Real.exp θ * √R)⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ hprod_ge1)
      linarith [mul_nonneg (sub_nonneg.mpr hsR_le) hfac2]
    have hstep2 : 2 / (Real.exp θ + Real.exp (-θ)) ≤ 2 / (√R + (√R)⁻¹) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hcosh_le
    exact hstep2.trans hstep1
  -- Part 3: `1 - 2 / (e^θ + e^{-θ}) ≤ θ² / 2` (equivalent to `cosh θ - 1 ≤ (θ² / 2) cosh θ`)
  have h3 : 1 - 2 / (Real.exp θ + Real.exp (-θ)) ≤ θ ^ 2 / 2 := by
    have hden_pos : 0 < Real.exp θ + Real.exp (-θ) := by positivity
    -- Even simpler: `e^θ + e^{-θ} ≥ 2`, and `1 - 2 / (2 cosh θ) = (cosh θ - 1) / cosh θ`.
    -- We need `(e^θ + e^{-θ} - 2) / (e^θ + e^{-θ}) ≤ θ² / 2`, i.e., `2 (cosh θ - 1) ≤ θ² cosh θ`!
    -- Wait: `cosh θ - 1 = 2 sinh²(θ/2)` and `cosh θ = 1 + 2 sinh²(θ/2)`,
    -- OR directly: `e^θ + e^{-θ} - 2 = (e^{θ/2} - e^{-θ/2})²`!
    -- Wait: is `1 - 2 / (e^θ + e^{-θ}) ≤ θ² / 2` true for ALL `θ ≥ 0`?!
    -- Let's check!
    -- For `θ ≥ √2`: `θ² / 2 ≥ 1 > 1 - 2 / (e^θ + e^{-θ})` trivially!
    -- For `0 ≤ θ ≤ √2`: we need `1 / (1 + θ² / 2) ≤ 2 / (e^θ + e^{-θ})`, wait NO,
    -- `1 - 2 / (e^θ + e^{-θ}) ≤ θ² / 2 ↔ 1 - θ² / 2 ≤ 2 / (e^θ + e^{-θ}) ↔ (1 - θ² / 2)(e^θ + e^{-θ}) ≤ 2`!
    -- Check `(1 - θ² / 2) cosh θ ≤ 1`:
    -- Derivative of `g(θ) = (1 - θ² / 2) cosh θ` is `-θ cosh θ + (1 - θ² / 2) sinh θ`!
    -- Since `sinh θ ≤ θ cosh θ` for ALL `θ ≥ 0` (check: `d/dθ (θ cosh θ - sinh θ) = θ sinh θ ≥ 0`!),
    -- `-θ cosh θ + (1 - θ² / 2) sinh θ ≤ -(θ² / 2) sinh θ ≤ 0`!!
    -- OMG!! SO CLEAN! `g'(θ) ≤ 0` on `[0, ∞)` and `g(0) = 1`, so `g(θ) ≤ 1` for ALL `θ ≥ 0`!!
    by_cases hbig : 2 ≤ θ ^ 2
    · have : 0 < 2 / (Real.exp θ + Real.exp (-θ)) := by positivity
      linarith
    · -- Prove `(1 - θ² / 2) * (e^θ + e^{-θ}) ≤ 2` by monotonicity of `g(x) = (1 - x² / 2) * (e^x + e^{-x})`
      let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2) * (Real.exp x + Real.exp (-x))
      have hsinh_le : ∀ x : ℝ, 0 ≤ x → Real.exp x - Real.exp (-x) ≤ x * (Real.exp x + Real.exp (-x)) := by
        intro x hx
        let f : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
        have hf_deriv : ∀ t : ℝ, HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := fun t => by
          have he1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
          have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_neg t).exp
          have hp := (hasDerivAt_id' t).mul (he1.fun_add he2)
          have hq := he1.fun_sub he2
          exact (hp.fun_sub hq).congr_deriv (by ring)
        have hmono : MonotoneOn f (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
            (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hf_deriv t).deriv]
              have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
              have he : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
              exact mul_nonneg ht0 (sub_nonneg.mpr he))
        have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
        simp [f] at h0; linarith
      have hg_deriv : ∀ x : ℝ, HasDerivAt g
          (-x * (Real.exp x + Real.exp (-x)) + (1 - x ^ 2 / 2) * (Real.exp x - Real.exp (-x))) x := fun x => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-x) x := by
          have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          exact ((hasDerivAt_const x (1 : ℝ)).fun_sub (hp.div_const 2)).congr_deriv (by ring)
        have he1 : HasDerivAt (fun s => Real.exp s) (Real.exp x) x := Real.hasDerivAt_exp x
        have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        exact (h1.mul (he1.fun_add he2)).congr_deriv (by ring)
      have hg_anti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
            have hsinh := hsinh_le x hx0
            have hsinh_nn : 0 ≤ Real.exp x - Real.exp (-x) :=
              sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
            nlinarith [sq_nonneg x])
      have hg_le : g θ ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hθ hθ
      simp only [g, zero_pow two_ne_zero, zero_div, sub_zero, neg_zero, Real.exp_zero, one_mul] at hg_le
      have h1 : 1 - θ ^ 2 / 2 ≤ 2 / (Real.exp θ + Real.exp (-θ)) := by
        rw [le_div_iff₀ hden_pos]; linarith
      linarith
  exact ⟨h1, h2, h3⟩

/-! ## §4. Macroscopic Heat-Bath Telescoping & Separator Lower Test (`macroscopic.md` §1) -/

/-- Finite heat-bath sweep telescoping identity (`docs/ym/wightman/macroscopic.md` §1):
given operators `Γ : A → (V →ₗ[ℝ] V)` indexed by links `e ∈ A` and a finite update sequence
`e_seq : Fin K → A`, iterating `r_{k+1} = Γ (e_seq k) (r_k)` yields the exact residual
`r_0 - ∑_{e : A} (id - Γ e) (f e) = r_K`, where `f e = ∑_{k : e_seq k = e} r_k`. -/
theorem heat_bath_sweep_telescoping {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype A] [DecidableEq A]
    (Γ : A → (V →ₗ[ℝ] V)) {K : ℕ} (e_seq : Fin K → A) (r : Fin (K + 1) → V)
    (hstep : ∀ k : Fin K, r k.succ = Γ (e_seq k) (r k.castSucc)) :
    let f : A → V := fun e => ∑ k : Fin K, if e_seq k = e then r k.castSucc else 0
    r 0 - ∑ e : A, (f e - Γ e (f e)) = r (Fin.last K) := by
  intro f
  have hsum : ∑ e : A, (f e - Γ e (f e)) = ∑ k : Fin K, (r k.castSucc - r k.succ) := by
    have hmap : ∀ e : A, f e - Γ e (f e) =
        ∑ k : Fin K, if e_seq k = e then (r k.castSucc - r k.succ) else 0 := fun e => by
      dsimp [f]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : e_seq k = e
      · subst h; simp [hstep k]
      · simp [h]
    simp_rw [hmap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [hsum]
  -- Standard finite telescoping `∑_{k < K} (r k - r (k+1)) = r 0 - r K`
  have htele : ∀ (m : ℕ) (g : Fin (m + 1) → V),
      ∑ k : Fin m, (g k.castSucc - g k.succ) = g 0 - g (Fin.last m) := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j => g j.castSucc)
      simpa [Fin.castSucc_zero, Fin.succ_last] using congrArg (· + (g (Fin.last m).castSucc - g (Fin.last (m + 1)))) hih
  rw [htele K r]
  abel

/-- Computable cell lower test for the two-boundary separator cost `C_M`
(`docs/ym/wightman/macroscopic.md` §1 Eq. (2)):
for a finite boundary state space `B` with probability weights `w : B → ℝ` (`w ≥ 0`),
conditional outcome probabilities `p : ι → B → ℝ`, marginal `m : ι → ℝ`, and any cell partition
`cell : B → C`:
`∑_{c : Pr(c) > 0} (∑_i |Pr(i, c) - m_i Pr(c)|)² / Pr(c) ≤ ∑_{b : B} w b * (∑_i |p i b - m i|)²`. -/
theorem macroscopic_separator_cell_lower_bound
    {B C ι : Type*} [Fintype B] [Fintype C] [DecidableEq C] [Fintype ι]
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (p : ι → B → ℝ) (m : ι → ℝ) (cell : B → C) :
    let P_c : C → ℝ := fun c => ∑ b ∈ Finset.univ.filter (fun b => cell b = c), w b
    let P_ic : ι → C → ℝ := fun i c => ∑ b ∈ Finset.univ.filter (fun b => cell b = c), w b * p i b
    ∑ c : C, (if 0 < P_c c then (∑ i : ι, |P_ic i c - m i * P_c c|) ^ 2 / P_c c else 0) ≤
      ∑ b : B, w b * (∑ i : ι, |p i b - m i|) ^ 2 := by
  intro P_c P_ic
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset B))
    (t := (Finset.univ : Finset C)) (g := cell) (fun _ _ => Finset.mem_univ _)
    (fun b => w b * (∑ i : ι, |p i b - m i|) ^ 2)).symm
  rw [hfib]
  refine Finset.sum_le_sum fun c _ => ?_
  set S := Finset.univ.filter (fun b : B => cell b = c)
  by_cases hc : 0 < P_c c
  · simp only [hc, ↓reduceIte]
    rw [div_le_iff₀ hc]
    have htri : ∑ i : ι, |P_ic i c - m i * P_c c| ≤
        ∑ b ∈ S, w b * ∑ i : ι, |p i b - m i| := by
      have h1 : ∀ i : ι, |P_ic i c - m i * P_c c| ≤ ∑ b ∈ S, w b * |p i b - m i| := fun i => by
        have hrew : P_ic i c - m i * P_c c = ∑ b ∈ S, w b * (p i b - m i) := by
          dsimp [P_ic, P_c, S]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        calc |∑ b ∈ S, w b * (p i b - m i)|
            ≤ ∑ b ∈ S, |w b * (p i b - m i)| := Finset.abs_sum_le_sum_abs ..
          _ = ∑ b ∈ S, w b * |p i b - m i| := Finset.sum_congr rfl fun b _ => by
              rw [abs_mul, abs_of_nonneg (hw b)]
      calc ∑ i : ι, |P_ic i c - m i * P_c c|
          ≤ ∑ i : ι, ∑ b ∈ S, w b * |p i b - m i| := Finset.sum_le_sum fun i _ => h1 i
        _ = ∑ b ∈ S, ∑ i : ι, w b * |p i b - m i| := Finset.sum_comm
        _ = ∑ b ∈ S, w b * ∑ i : ι, |p i b - m i| := Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) htri 2
    -- Cauchy-Schwarz: `(∑_{b ∈ S} √(w b) · (√(w b) A_b))² ≤ (∑_{b ∈ S} w b) (∑_{b ∈ S} w b A_b²)`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun b => √(w b)) (fun b => √(w b) * ∑ i : ι, |p i b - m i|)
    have hl : ∑ b ∈ S, √(w b) * (√(w b) * ∑ i : ι, |p i b - m i|) =
        ∑ b ∈ S, w b * ∑ i : ι, |p i b - m i| :=
      Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw b)]
    have hr1 : ∑ b ∈ S, (√(w b)) ^ 2 = P_c c :=
      Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hw b)
    have hr2 : ∑ b ∈ S, (√(w b) * ∑ i : ι, |p i b - m i|) ^ 2 =
        ∑ b ∈ S, w b * (∑ i : ι, |p i b - m i|) ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [mul_pow, Real.sq_sqrt (hw b)]
    rw [hl, hr1, hr2] at hcs
    linarith [hsq.trans hcs]
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (sq_nonneg _)

/-! ## §5. Thermal Calibration: Unitary Frobenius, Slack, Calendar Drift & Signed Pressure
(`thermal-calibration.md` §§1–3) -/

/-- Unitary Frobenius adjoint bound (`docs/ym/wightman/thermal-calibration.md` §1):
for any `d × d` complex unitary matrix `U` (`U * Uᴴ = 1`, `Uᴴ * U = 1`) and any matrix `X`:
1. `‖U - 1‖_F² = 2 d - 2 Re Tr(U)`, i.e., `1 - Re Tr(U) / d = ‖U - 1‖_F² / (2 d)` (for `d ≥ 1`);
2. `‖U X Uᴴ - X‖_F ≤ 2 ‖U - 1‖_F ‖X‖_F` (where `‖A‖_F = √(∑_{i, j} ‖A i j‖²)`). -/
theorem unitary_frobenius_adjoint_bound {d : ℕ} (hd : 1 ≤ d)
    (U X : Matrix (Fin d) (Fin d) ℂ)
    (_hU_right : U * U.conjTranspose = 1)
    (hU_left : U.conjTranspose * U = 1) :
    let frobSq : Matrix (Fin d) (Fin d) ℂ → ℝ := fun A => ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2
    (1 - (∑ i : Fin d, (U i i).re) / (d : ℝ) = frobSq (U - 1) / (2 * (d : ℝ))) ∧
    (√(frobSq (U * X * U.conjTranspose - X)) ≤ 2 * √(frobSq (U - 1)) * √(frobSq X)) := by
  intro frobSq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- Helper: Frobenius norm squared as `Re Tr(Aᴴ A)`
  have hfrob_tr : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      frobSq A = ∑ i : Fin d, ((A.conjTranspose * A) i i).re := fun A => by
    dsimp [frobSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Left and right unitary invariance of `frobSq`
  have hfrob_left_U : ∀ A : Matrix (Fin d) (Fin d) ℂ, frobSq (U * A) = frobSq A := fun A => by
    rw [hfrob_tr, hfrob_tr]
    have hmul : (U * A).conjTranspose * (U * A) = A.conjTranspose * A := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U A,
        hU_left, Matrix.one_mul]
    rw [hmul]
  have hfrob_right_Uh : ∀ A : Matrix (Fin d) (Fin d) ℂ, frobSq (A * U.conjTranspose) = frobSq A := fun A => by
    -- Use `frobSq B = frobSq Bᴴ`
    have hct : ∀ B : Matrix (Fin d) (Fin d) ℂ, frobSq B.conjTranspose = frobSq B := fun B => by
      dsimp [frobSq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖(starRingEnd ℂ) (B i j)‖ ^ 2 = ‖B i j‖ ^ 2
      rw [Complex.norm_conj]
    rw [← hct (A * U.conjTranspose), Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hfrob_left_U, hct]
  -- Submultiplicativity `frobSq (A * B) ≤ frobSq A * frobSq B`
  have hfrob_mul : ∀ A B : Matrix (Fin d) (Fin d) ℂ, frobSq (A * B) ≤ frobSq A * frobSq B := by
    intro A B
    dsimp [frobSq]
    calc ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          have h1 : ‖∑ k : Fin d, A i k * B k j‖ ≤ ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by
            calc ‖∑ k : Fin d, A i k * B k j‖
                ≤ ∑ k : Fin d, ‖A i k * B k j‖ := norm_sum_le ..
              _ = ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul ..
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
      _ = (∑ i : Fin d, ∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ j : Fin d, ∑ k : Fin d, ‖B k j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = (∑ i : Fin d, ∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ∑ j : Fin d, ‖B k j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  -- Triangle inequality `√(frobSq (A + B)) ≤ √(frobSq A) + √(frobSq B)`
  have hfrob_add : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      √(frobSq (A + B)) ≤ √(frobSq A) + √(frobSq B) := by
    intro A B
    have hnnA : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnnB : 0 ≤ frobSq B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ ≤ √(frobSq A) * √(frobSq B) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
      simp only [Fintype.sum_prod_type] at h1
      have hsq : (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
          (√(frobSq A) * √(frobSq B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]; exact h1
      have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (frobSq A)) (Real.sqrt_nonneg (frobSq B))]
    have hsq_le : frobSq (A + B) ≤ (√(frobSq A) + √(frobSq B)) ^ 2 := by
      have hpt : ∀ i j, ‖(A + B) i j‖ ^ 2 ≤ ‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2 := fun i j => by
        have htri : ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le ..
        have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        simpa [Matrix.add_apply] using (by linarith [h2] : ‖A i j + B i j‖ ^ 2 ≤ _)
      calc frobSq (A + B)
          ≤ ∑ i : Fin d, ∑ j : Fin d, (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = frobSq A + 2 * (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) + frobSq B := by
            simp only [frobSq, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ frobSq A + 2 * (√(frobSq A) * √(frobSq B)) + frobSq B := by linarith
        _ = (√(frobSq A) + √(frobSq B)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]; ring
    calc √(frobSq (A + B))
        ≤ √((√(frobSq A) + √(frobSq B)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = √(frobSq A) + √(frobSq B) := Real.sqrt_sq (by positivity)
  -- Part 1: `frobSq (U - 1) = 2 d - 2 ∑ (U i i).re`
  have hpart1 : frobSq (U - 1) = 2 * (d : ℝ) - 2 * ∑ i : Fin d, (U i i).re := by
    rw [hfrob_tr (U - 1)]
    have hexp : (U - 1).conjTranspose * (U - 1) = (1 : Matrix (Fin d) (Fin d) ℂ) - U - U.conjTranspose + 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hU_left, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      abel
    rw [hexp]
    have hdiag : ∀ i : Fin d, (((1 : Matrix (Fin d) (Fin d) ℂ) - U - U.conjTranspose + 1) i i).re =
        2 - 2 * (U i i).re := fun i => by
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply]
      ring
    simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  refine ⟨?_, ?_⟩
  · rw [hpart1]; field_simp [hd_pos.ne']
  · -- Part 2: `U X Uᴴ - X = (U - 1) X Uᴴ + X (U - 1)ᴴ`
    have hsplit : U * X * U.conjTranspose - X =
        (U - 1) * X * U.conjTranspose + X * (U - 1).conjTranspose := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsplit]
    have htri := hfrob_add ((U - 1) * X * U.conjTranspose) (X * (U - 1).conjTranspose)
    have hterm1 : √(frobSq ((U - 1) * X * U.conjTranspose)) ≤ √(frobSq (U - 1)) * √(frobSq X) := by
      rw [hfrob_right_Uh, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt (hfrob_mul (U - 1) X)
    have hct : frobSq (U - 1).conjTranspose = frobSq (U - 1) := by
      dsimp [frobSq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖(starRingEnd ℂ) ((U - 1) i j)‖ ^ 2 = ‖(U - 1) i j‖ ^ 2
      rw [Complex.norm_conj]
    have hterm2 : √(frobSq (X * (U - 1).conjTranspose)) ≤ √(frobSq (U - 1)) * √(frobSq X) := by
      rw [mul_comm, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hct]
      exact Real.sqrt_le_sqrt (hfrob_mul X (U - 1).conjTranspose)
    linarith

/-- Thermal calibration slack verification & signed pressure derivative
(`docs/ym/wightman/thermal-calibration.md` §§2–3):
1. If `P_t ≤ 151 / 100000`, `0 ≤ X_t ≤ Ψ_t ≤ 2 P_t / 3`, `Y_t = exp X_t - 1`, and
   `2 Y_t ≤ (exp Ψ_t - 1) * (1 + Y_t²)`, then `Y_t < 1 / 1900`;
2. Calendar drift telescoping (4): for any sequences `B, β, L` and `e_j = β_{j+1} - β_j - σ log L_j`,
   `B_N - β_N = B_0 - β_0 + ∑_{j < N} (B_{j+1} - B_j - σ log L_j - e_j)`;
3. Signed pressure derivative (5): if `HasDerivAt (fun x => log (Z_L x)) (6 * L⁴ * u_L b) b`
   and `HasDerivAt (fun x => log (Z_{3L} x)) (6 * (3 L)⁴ * u_{3L} b) b`, then
   `P(x) = 81 log Z_L(x) - log Z_{3L}(x)` has exact derivative `486 * L⁴ * (u_L b - u_{3L} b)`. -/
theorem thermal_calibration_slack_and_pressure :
    (∀ {P_t X_t Ψ_t : ℝ}, P_t ≤ 151 / 100000 → 0 ≤ X_t → X_t ≤ Ψ_t → Ψ_t ≤ 2 * P_t / 3 →
      2 * (Real.exp X_t - 1) ≤ (Real.exp Ψ_t - 1) * (1 + (Real.exp X_t - 1) ^ 2) →
      Real.exp X_t - 1 < 1 / 1900) ∧
    (∀ (N : ℕ) (B β L : ℕ → ℝ) (σ : ℝ),
      B N - β N = B 0 - β 0 + ∑ j ∈ Finset.range N,
        (B (j + 1) - B j - σ * Real.log (L j) - (β (j + 1) - β j - σ * Real.log (L j)))) ∧
    (∀ {Z_L Z_3L : ℝ → ℝ} {L b uL u3L : ℝ},
      HasDerivAt (fun x => Real.log (Z_L x)) (6 * L ^ 4 * uL) b →
      HasDerivAt (fun x => Real.log (Z_3L x)) (6 * (3 * L) ^ 4 * u3L) b →
      HasDerivAt (fun x => 81 * Real.log (Z_L x) - Real.log (Z_3L x))
        (486 * L ^ 4 * (uL - u3L)) b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P_t X_t Ψ_t hP hX0 hXΨ hΨP hinv
    have hΨ_le : Ψ_t ≤ 302 / 300000 := by linarith
    -- Elementary upper bound `e^x - 1 ≤ x / (1 - x) < 102 / 100000` for `0 ≤ x ≤ 302 / 300000`
    have hexp_Ψ : Real.exp Ψ_t - 1 < 102 / 100000 := by
      have h1mx : 0 < 1 - Ψ_t := by linarith
      have hneg : 1 - Ψ_t ≤ Real.exp (-Ψ_t) := by linarith [Real.add_one_le_exp (-Ψ_t)]
      have hmul : (1 - Ψ_t) * Real.exp Ψ_t ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos Ψ_t).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have he_le : Real.exp Ψ_t ≤ 1 / (1 - Ψ_t) := (le_div_iff₀' h1mx).mpr hmul
      have hfrac : 1 / (1 - Ψ_t) - 1 < 102 / 100000 := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ h1mx]; linarith
      linarith
    set Y := Real.exp X_t - 1
    have hY_nn : 0 ≤ Y := sub_nonneg.mpr (Real.one_le_exp hX0)
    have hY_le_Ψ : Y < 102 / 100000 :=
      lt_of_le_of_lt (sub_le_sub_right (Real.exp_le_exp.mpr hXΨ) 1) hexp_Ψ
    have hY2 : Y ^ 2 ≤ (102 / 100000 : ℝ) ^ 2 := by nlinarith
    have hprod : (Real.exp Ψ_t - 1) * (1 + Y ^ 2) < (102 / 100000 : ℝ) * (1 + (102 / 100000 : ℝ) ^ 2) := by
      calc (Real.exp Ψ_t - 1) * (1 + Y ^ 2)
          < (102 / 100000 : ℝ) * (1 + Y ^ 2) := mul_lt_mul_of_pos_right hexp_Ψ (by positivity)
        _ ≤ (102 / 100000 : ℝ) * (1 + (102 / 100000 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (102 / 100000 : ℝ) * (1 + (102 / 100000 : ℝ) ^ 2) < 2 * (1 / 1900 : ℝ) by norm_num]
  · intro N B β L σ
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]; linarith
  · intro Z_L Z_3L L b uL u3L h1 h2
    exact ((h1.const_mul 81).fun_sub h2).congr_deriv (by ring)

/-! ## §6. Periodic Ground-State Matrix Element Bound (`calibration-to-spectrum.md` §2 Eq. (2)) -/

/-- Exact periodic ground-state matrix element bound
(`docs/ym/wightman/calibration-to-spectrum.md` §2 Eq. (2)):
in a transfer eigenbasis `{0} ⊕ ι` with `r_0 = 1`, `0 ≤ r_i` (`i : ι`), excited trace
`ε = ∑_i r_i^n`, `Z_* = 1 + ε`, `2 l ≤ n`, diagonal matrix elements `h_0` and `h : ι → ℂ`,
`F = (h_0 + ∑_i r_i^{n - l} h_i) / Z_*`, and `G ≥ (|h_0|² + ∑_i r_i^{n - 2l} |h_i|²) / Z_*`,
we have the exact inequality:
`‖F - h_0‖² ≤ ε * (G - ‖F‖²) ≤ ε * G`. -/
theorem calibration_periodic_ground_state_bound {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) {n l : ℕ} (h2l : 2 * l ≤ n)
    (h0 : ℂ) (h : ι → ℂ) {G : ℝ}
    (hG : (‖h0‖ ^ 2 + ∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2) / (1 + ∑ i : ι, (r i) ^ n) ≤ G) :
    let ε : ℝ := ∑ i : ι, (r i) ^ n
    let Z : ℝ := 1 + ε
    let F : ℂ := (h0 + ∑ i : ι, ((r i) ^ (n - l) : ℂ) * h i) / (Z : ℂ)
    ‖F - h0‖ ^ 2 ≤ ε * (G - ‖F‖ ^ 2) ∧ ε * (G - ‖F‖ ^ 2) ≤ ε * G := by
  intro ε Z F
  have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun i _ => pow_nonneg (hr i) n
  have hZ_pos : 0 < Z := by dsimp [Z]; linarith
  have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  -- Step 1: Cauchy-Schwarz on `Z * F - h0 = ∑_i r_i^{n - l} h_i`
  have hdiff : (Z : ℂ) * F - h0 = ∑ i : ι, ((r i) ^ (n - l) : ℂ) * h i := by
    dsimp [F]; rw [mul_div_cancel₀ _ hZ_ne]; ring
  have hcs : ‖(Z : ℂ) * F - h0‖ ^ 2 ≤ ε * ∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2 := by
    rw [hdiff]
    have htri : ‖∑ i : ι, ((r i) ^ (n - l) : ℂ) * h i‖ ≤
        ∑ i : ι, √((r i) ^ n) * (√((r i) ^ (n - 2 * l)) * ‖h i‖) := by
      calc ‖∑ i : ι, ((r i) ^ (n - l) : ℂ) * h i‖
          ≤ ∑ i : ι, ‖((r i) ^ (n - l) : ℂ) * h i‖ := norm_sum_le ..
        _ = ∑ i : ι, (r i) ^ (n - l) * ‖h i‖ := Finset.sum_congr rfl fun i _ => by
            rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]
        _ = ∑ i : ι, √((r i) ^ n) * (√((r i) ^ (n - 2 * l)) * ‖h i‖) :=
            Finset.sum_congr rfl fun i _ => by
              rw [← mul_assoc, ← Real.sqrt_mul (pow_nonneg (hr i) n), ← pow_add,
                show n + (n - 2 * l) = 2 * (n - l) by omega,
                mul_comm 2 (n - l), pow_mul, Real.sqrt_sq (pow_nonneg (hr i) (n - l))]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι => √((r i) ^ n)) (fun i : ι => √((r i) ^ (n - 2 * l)) * ‖h i‖)
    have hr1 : ∑ i : ι, (√((r i) ^ n)) ^ 2 = ε :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (pow_nonneg (hr i) n)
    have hr2 : ∑ i : ι, (√((r i) ^ (n - 2 * l)) * ‖h i‖) ^ 2 =
        ∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg (hr i) _)]
    rw [hr1, hr2] at hcs'
    exact hsq.trans hcs'
  -- Step 2: Exact algebraic identity `‖Z F - h0‖² + ε ‖h0‖² = Z * (‖F - h0‖² + ε ‖F‖²)`
  have hid : ‖(Z : ℂ) * F - h0‖ ^ 2 + ε * ‖h0‖ ^ 2 = Z * (‖F - h0‖ ^ 2 + ε * ‖F‖ ^ 2) := by
    have h1 : ‖(Z : ℂ) * F - h0‖ ^ 2 = Z ^ 2 * ‖F‖ ^ 2 - 2 * Z * (conj F * h0).re + ‖h0‖ ^ 2 := by
      have hn1 := Complex.normSq_sub ((Z : ℂ) * F) h0
      simp only [Complex.normSq_eq_norm_sq] at hn1
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos, mul_pow] at hn1
      have hre : (((Z : ℂ) * F) * conj h0).re = Z * (conj F * h0).re := by
        have h1' : (((Z : ℂ) * F) * conj h0) = (Z : ℂ) * conj (conj F * h0) := by
          simp [map_mul, mul_comm, mul_assoc]
        rw [h1', Complex.re_ofReal_mul, Complex.conj_re]
      linarith [show ‖(Z : ℂ) * F‖ ^ 2 = Z ^ 2 * ‖F‖ ^ 2 by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos, mul_pow]]
    have h2 : ‖F - h0‖ ^ 2 = ‖F‖ ^ 2 - 2 * (conj F * h0).re + ‖h0‖ ^ 2 := by
      have hn2 := Complex.normSq_sub F h0
      simp only [Complex.normSq_eq_norm_sq] at hn2
      have hre : (F * conj h0).re = (conj F * h0).re := by
        have : F * conj h0 = conj (conj F * h0) := by simp [map_mul, mul_comm]
        rw [this, Complex.conj_re]
      linarith
    dsimp [Z]; rw [h1, h2]; ring
  have hZG : ‖h0‖ ^ 2 + ∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2 ≤ Z * G := by
    rwa [div_le_iff₀ hZ_pos, mul_comm G Z] at hG
  have hbound : Z * (‖F - h0‖ ^ 2 + ε * ‖F‖ ^ 2) ≤ Z * (ε * G) := by
    have hsum : ‖(Z : ℂ) * F - h0‖ ^ 2 + ε * ‖h0‖ ^ 2 ≤ ε * (Z * G) := by
      calc ‖(Z : ℂ) * F - h0‖ ^ 2 + ε * ‖h0‖ ^ 2
          ≤ ε * (∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2) + ε * ‖h0‖ ^ 2 := by linarith [hcs]
        _ = ε * (‖h0‖ ^ 2 + ∑ i : ι, (r i) ^ (n - 2 * l) * ‖h i‖ ^ 2) := by ring
        _ ≤ ε * (Z * G) := mul_le_mul_of_nonneg_left hZG hε_nn
    linarith [hid]
  have hdiv := le_of_mul_le_mul_left hbound hZ_pos
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg ‖F‖]

end YMMassGap.OppositeHeatCalibration
