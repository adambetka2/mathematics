import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Yang–Mills Bending-Series Identities & Inequalities (Part 2):
# Matrix Valley, Patch Cost, Plaquette Motion, Vacuum Geometry, Quantum Rigidity,
# Quantum Tests, Quantum Threshold, Radius, Soft Stress & Thin Loops

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
thirteen `docs/ym/bending/*.md` notes:
- `docs/ym/bending/matrix-valley.md` §§3–4 & `patch-cost.md` §§2–3:
  angular-momentum barrier `(1 + r/5)² (L₁ u / u - 10/3) = r (1/5 - 8 r/45 + r²/25) > 0`,
  exact singlet gap certificate `4.38195 - 81855873/19827520 > 0.2535`, singular-value deficit
  `x² / √(x² + δ²) ≥ x - δ`, and dual surface inequality `‖y‖² ≤ C² r ⟨y, K₀ y⟩`;
- `docs/ym/bending/plaquette-motion.md`, `uniform-band.md`, `vacuum-geometry.md`,
  `self-interaction.md`, & `wilson-time-limit.md`:
  strong-coupling shifts `7/60`, `-1/84`, `-71/420`, difference `2/7`, hidden-response sum `1/84`,
  12-regular quadratic form identity, `2×2` feedback matrix spectral bound `λ_max(M)`,
  leading feedback constants `1/12` & `1/27`, and least angular cost `√d / (1 - d)`;
- `docs/ym/bending/quantum-rigidity.md` §§3–5 & `quantum-tests.md` §§1, 2, 6:
  conservation feedback `A(t) ≥ c + (t/T)(A(T) - c)` from `L ≤ c`, canonical massless scalar
  cancellation `L = A = 1`, two-mass equal-weight variance `(x₂ - x₁)² / 4`, and dyadic overlap
  telescoping `2^{-N} r(2^N T) ≥ r(T) + 2 log η`;
- `docs/ym/bending/quantum-threshold.md` §§3, 5 & `radius.md` §§1–2:
  log-quadratic bound `z - 1 - log z ≥ (z - 1)² / 8` on `(0, 2]`, duality & mass conversion,
  exact spherical Bessel derivative telescoping `K_L'(s) = 3 N(N+1)(N+2) j_N(s) j_{N+1}(s) / s²`,
  and monotonicity integrand positivity;
- `docs/ym/bending/soft-stress.md` §§2–3 & `thin-loops.md` §§1, 3, 4, 6:
  antitone Chebyshev covariance nonnegativity, finite-difference error `e_h(s) ≥ 0` and
  monotonicity `e_h'(s) ≤ 0` for `h τ² ≤ 1`, Casimir contraction `(1 + c/A)^{-1/2}`, and
  great-circle lower bound `2 (1 - cos(u/2)) ≥ u² / π²`.
-/

namespace YMMassGap.BendingMatrixRigidityBand

open BigOperators

/-! ## §1. Matrix Valley & Patch Cost (`matrix-valley.md`, `patch-cost.md`) -/

/-- Matrix-valley angular-momentum barrier and singlet gap certificate (`matrix-valley.md` §§3–4),
plus patch-cost singular-value deficit and dual surface inequality (`patch-cost.md` §§2–3):
1. With `w(r) = 2 / r - (2/3) r / (1 + r/5)`:
   `HasDerivAt w (-2 / r² - 50 / (3 (5 + r)²)) r`,
   `(1 + r/5)² (-w'(r) - w(r)² + 2/r² + r - 10/3) = r (1/5 - 8 r/45 + r²/25) > 0` for all `r > 0`;
2. Exact singlet gap certificate:
   `(1/2) min(2 · 2.3380 + 4.0879, 2.3380 + 20/3) = 4.38195`,
   `((4/3)(2532141/4) + (1/(8 (4/3)²)) · 6185970) / 309805 = 81855873 / 19827520`, and
   `0.2535 < 4.38195 - 81855873 / 19827520`;
3. For `x ≥ 0, δ > 0`: `x - δ ≤ x² / √(x² + δ²)`;
4. Dual surface bound: `y⁴ ≤ K z Jz`, `z ≤ C r y`, `Jz ≤ C y` (`y > 0`) imply `y² ≤ C² r K`. -/
theorem matrix_valley_and_patch_cost :
    (∀ {r : ℝ}, 0 < r →
      let w := fun s : ℝ => 2 / s - (2 / 3) * s / (1 + s / 5)
      let w' := fun s : ℝ => -2 / s ^ 2 - 50 / (3 * (5 + s) ^ 2)
      HasDerivAt w (w' r) r ∧
      (1 + r / 5) ^ 2 * (-w' r - (w r) ^ 2 + 2 / r ^ 2 + r - 10 / 3) =
        r * (1 / 5 - 8 * r / 45 + r ^ 2 / 25) ∧
      0 < r * (1 / 5 - 8 * r / 45 + r ^ 2 / 25)) ∧
    (((1 / 2 : ℝ) * min (2 * (2338 / 1000) + 40879 / 10000) (2338 / 1000 + 20 / 3) = 438195 / 100000) ∧
     (((4 / 3 : ℝ) * (2532141 / 4) + (8 * (4 / 3) ^ 2)⁻¹ * 6185970) / 309805 = 81855873 / 19827520) ∧
     ((2535 / 10000 : ℝ) < 438195 / 100000 - 81855873 / 19827520)) ∧
    (∀ {x δ : ℝ}, 0 ≤ x → 0 < δ → x - δ ≤ x ^ 2 / √(x ^ 2 + δ ^ 2)) ∧
    (∀ {y K z Jz C r : ℝ}, 0 < y → 0 ≤ K → 0 ≤ z → 0 ≤ Jz → 0 < C → 0 < r →
      y ^ 4 ≤ K * z * Jz → z ≤ C * r * y → Jz ≤ C * y → y ^ 2 ≤ C ^ 2 * r * K) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro r hr w w'
    have h5r : 0 < 5 + r := by linarith
    have h1r : 0 < 1 + r / 5 := by linarith
    have hd : HasDerivAt w (w' r) r := by
      have h1 : HasDerivAt (fun s : ℝ => 2 / s) (-2 / r ^ 2) r := by
        have := (hasDerivAt_inv hr.ne').const_mul (2 : ℝ)
        simpa [div_eq_mul_inv] using this
      have h2 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s / (1 + s / 5))
          (50 / (3 * (5 + r) ^ 2)) r := by
        have hnum : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s) (2 / 3) r := by
          simpa using (hasDerivAt_id r).const_mul (2 / 3 : ℝ)
        have hden : HasDerivAt (fun s : ℝ => 1 + s / 5) (1 / 5) r := by
          have := ((hasDerivAt_id r).div_const (5 : ℝ)).const_add (1 : ℝ)
          simpa [one_div] using this
        have hdiv := hnum.div hden h1r.ne'
        convert hdiv using 1
        field_simp [h5r.ne', h1r.ne']; ring
      dsimp [w, w']
      exact h1.sub h2
    have hid : (1 + r / 5) ^ 2 * (-w' r - (w r) ^ 2 + 2 / r ^ 2 + r - 10 / 3) =
        r * (1 / 5 - 8 * r / 45 + r ^ 2 / 25) := by
      dsimp [w, w']
      field_simp [hr.ne', h5r.ne', h1r.ne']
      ring
    have hpos : 0 < r * (1 / 5 - 8 * r / 45 + r ^ 2 / 25) := by
      have hq : 1 / 5 - 8 * r / 45 + r ^ 2 / 25 = (r / 5 - 4 / 9) ^ 2 + 1 / 405 := by ring
      rw [hq]
      have : 0 < (r / 5 - 4 / 9) ^ 2 + 1 / 405 := by positivity
      exact mul_pos hr this
    exact ⟨hd, hid, hpos⟩
  · intro x δ hx hδ
    have hden : 0 < √(x ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    by_cases hle : x ≤ δ
    · have : x - δ ≤ 0 := by linarith
      exact this.trans (by positivity)
    · push Not at hle
      rw [le_div_iff₀ hden]
      have hsq : ((x - δ) * √(x ^ 2 + δ ^ 2)) ^ 2 ≤ (x ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdiff : (x ^ 2) ^ 2 - (x - δ) ^ 2 * (x ^ 2 + δ ^ 2) =
            δ * (2 * x ^ 2 * (x - δ) + δ ^ 2 * (2 * x - δ)) := by ring
        have hnn : 0 ≤ δ * (2 * x ^ 2 * (x - δ) + δ ^ 2 * (2 * x - δ)) := by
          have h1 : 0 < x - δ := by linarith
          have h2 : 0 < 2 * x - δ := by linarith
          positivity
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by nlinarith), Real.sqrt_sq (sq_nonneg x)] at hrt
  · intro y K z Jz C r hy hK hz hJz hC hr hy4 hz_le hJz_le
    have hprod : z * Jz ≤ C ^ 2 * r * y ^ 2 := by
      have h1 := mul_le_mul hz_le hJz_le hJz (by positivity)
      linarith
    have hK_prod : K * (z * Jz) ≤ K * (C ^ 2 * r * y ^ 2) := mul_le_mul_of_nonneg_left hprod hK
    have hy4' : y ^ 4 ≤ C ^ 2 * r * K * y ^ 2 := by linarith
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    nlinarith

/-! ## §2. Plaquette Motion, Vacuum Geometry & Uniform Band
(`plaquette-motion.md`, `uniform-band.md`, `vacuum-geometry.md`, `self-interaction.md`, `wilson-time-limit.md`) -/

/-- Exact strong-coupling shifts (`plaquette-motion.md` §§2–4, `uniform-band.md`),
`2×2` feedback matrix spectral bound (`vacuum-geometry.md` §§3–4), and least angular cost
(`self-interaction.md`, `wilson-time-limit.md`):
1. `(1/4)(1/3 - 1/5) + 1/12 = 7/60`, `-(1/4)((1/4)/(3/2) + (3/4)/(7/2)) + 1/12 = -1/84`,
   `7/60 - 24/84 = -71/420`, `7/60 - (-71/420) = 2/7`, hidden-response sum `1/84`,
   and the 12-regular quadratic form identity;
2. For `C_B > 0, C_F > 0, χ ≥ 0`, with `tr = C_B + C_F + C_B χ`, `det = C_B C_F`,
   `λ_max = (tr + √(tr² - 4 det)) / 2`:
   `C_B (x + √χ y)² + C_F y² ≤ λ_max (x² + y²)` for all `x, y : ℝ`;
   plus leading feedback constants `12 (4/9)(1/64) = 1/12` and `(4/9)(1/12) = 1/27`;
3. For `0 < d < μ < 1`: `√d / (1 - d) ≤ μ / (2 √((μ - d)(1 - μ)))`, attained at
   `μ = 2 d / (1 + d)`; and `4 · (3/2) = 6`. -/
theorem plaquette_motion_vacuum_geometry_and_uniform_band :
    (((1 / 4 : ℝ) * (1 / 3 - 1 / 5) + 1 / 12 = 7 / 60) ∧
     (-(1 / 4 : ℝ) * ((1 / 4) / (3 / 2) + (3 / 4) / (7 / 2)) + 1 / 12 = -1 / 84) ∧
     ((7 / 60 : ℝ) - 24 / 84 = -71 / 420) ∧
     ((7 / 60 : ℝ) - (-71 / 420) = 2 / 7) ∧
     (((6 - 9 / 2 : ℝ) ^ 2 / (9 * (3 / 2))) * (1 / 16) +
       ((6 - 13 / 2 : ℝ) ^ 2 / (9 * (7 / 2))) * (3 / 16) = 1 / 84) ∧
     (∀ S_diag S_cross : ℝ,
        (7 / 60) * S_diag - (1 / 84) * (12 * S_diag + 2 * S_cross) =
          -(71 / 420) * S_diag + (1 / 84) * (12 * S_diag - 2 * S_cross))) ∧
    ((∀ {C_B C_F χ : ℝ} (x y : ℝ), 0 < C_B → 0 < C_F → 0 ≤ χ →
        let tr := C_B + C_F + C_B * χ
        let det := C_B * C_F
        let lam := (tr + √(tr ^ 2 - 4 * det)) / 2
        C_B * (x + √χ * y) ^ 2 + C_F * y ^ 2 ≤ lam * (x ^ 2 + y ^ 2)) ∧
     ((12 : ℝ) * (4 / 9) * (1 / 64) = 1 / 12 ∧ (4 / 9 : ℝ) * (1 / 12) = 1 / 27)) ∧
    ((∀ {d μ : ℝ}, 0 < d → d < μ → μ < 1 →
        √d / (1 - d) ≤ μ / (2 * √((μ - d) * (1 - μ)))) ∧
     (∀ {d : ℝ}, 0 < d → d < 1 →
        let μ := 2 * d / (1 + d)
        d < μ ∧ μ < 1 ∧ √d / (1 - d) = μ / (2 * √((μ - d) * (1 - μ)))) ∧
     ((4 : ℝ) * (3 / 2) = 6)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ => by ring⟩,
    ⟨?_, ⟨by norm_num, by norm_num⟩⟩, ⟨?_, ?_, by norm_num⟩⟩
  · intro C_B C_F χ x y hCB hCF hχ tr det lam
    have hdisc_eq : tr ^ 2 - 4 * det = (C_B + C_B * χ - C_F) ^ 2 + 4 * C_B * C_F * χ := by
      dsimp [tr, det]; ring
    have hdisc_nn : 0 ≤ tr ^ 2 - 4 * det := by rw [hdisc_eq]; positivity
    have hrt_sq : (√(tr ^ 2 - 4 * det)) ^ 2 = tr ^ 2 - 4 * det := Real.sq_sqrt hdisc_nn
    by_cases hχ0 : χ = 0
    · subst hχ0
      have hlam_eq : lam = (C_B + C_F + |C_B - C_F|) / 2 := by
        dsimp [lam, tr, det]
        rw [show (C_B + C_F + C_B * 0) ^ 2 - 4 * (C_B * C_F) = (C_B - C_F) ^ 2 by ring,
          Real.sqrt_sq_eq_abs]; ring
      have hCB_le : C_B ≤ lam := by
        rw [hlam_eq]; linarith [le_abs_self (C_B - C_F)]
      have hCF_le : C_F ≤ lam := by
        rw [hlam_eq]; linarith [neg_le_abs (C_B - C_F)]
      rw [Real.sqrt_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg x, sq_nonneg y]
    · have hχpos : 0 < χ := lt_of_le_of_ne hχ (Ne.symm hχ0)
      have hchar : (lam - C_B) * (lam - C_F - C_B * χ) = C_B ^ 2 * χ := by
        dsimp [lam]
        have h1 : (tr + √(tr ^ 2 - 4 * det) - 2 * C_B) *
            (tr + √(tr ^ 2 - 4 * det) - 2 * C_F - 2 * C_B * χ) = 4 * C_B ^ 2 * χ := by
          dsimp [tr, det] at hrt_sq ⊢
          nlinarith [hrt_sq]
        linarith
      have hlam_gt : C_B < lam := by
        dsimp [lam]
        have hsq_lt : (C_B - C_F - C_B * χ) ^ 2 < tr ^ 2 - 4 * det := by
          dsimp [tr, det]
          have hdiff : (C_B + C_F + C_B * χ) ^ 2 - 4 * (C_B * C_F) - (C_B - C_F - C_B * χ) ^ 2 =
              4 * C_B ^ 2 * χ := by ring
          have hpos : 0 < 4 * C_B ^ 2 * χ := by positivity
          linarith
        have hrt_gt : |C_B - C_F - C_B * χ| < √(tr ^ 2 - 4 * det) := by
          have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
          rwa [Real.sqrt_sq_eq_abs] at this
        have hle := le_abs_self (C_B - C_F - C_B * χ)
        dsimp [tr]; linarith
      have ha_pos : 0 < lam - C_B := sub_pos.mpr hlam_gt
      have hdiff : (lam - C_B) * (lam * (x ^ 2 + y ^ 2) - (C_B * (x + √χ * y) ^ 2 + C_F * y ^ 2)) =
          ((lam - C_B) * x - C_B * √χ * y) ^ 2 := by
        have hsqχ : (√χ) ^ 2 = χ := Real.sq_sqrt hχ
        have hpol :
            (lam - C_B) * (lam * (x ^ 2 + y ^ 2) - (C_B * (x + √χ * y) ^ 2 + C_F * y ^ 2)) -
              ((lam - C_B) * x - C_B * √χ * y) ^ 2 =
            y ^ 2 * ((lam - C_B) * (lam - C_F - C_B * (√χ) ^ 2) - C_B ^ 2 * (√χ) ^ 2) := by ring
        rw [hsqχ, hchar, sub_self, mul_zero] at hpol
        linarith
      have hnn : 0 ≤ (lam - C_B) * (lam * (x ^ 2 + y ^ 2) - (C_B * (x + √χ * y) ^ 2 + C_F * y ^ 2)) := by
        rw [hdiff]; exact sq_nonneg _
      nlinarith
  · intro d μ hd hdμ hμ1
    have hμ : 0 < μ := hd.trans hdμ
    have h1md : 0 < 1 - d := by linarith
    have hprod : 0 < (μ - d) * (1 - μ) := mul_pos (by linarith) (by linarith)
    have hsq : (√d / (1 - d)) ^ 2 ≤ (μ / (2 * √((μ - d) * (1 - μ)))) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hd.le, mul_pow, Real.sq_sqrt hprod.le]
      rw [div_le_div_iff₀ (sq_pos_of_pos h1md) (by positivity)]
      nlinarith [sq_nonneg ((1 + d) * μ - 2 * d)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
  · intro d hd hd1 μ
    have h1pd : 0 < 1 + d := by linarith
    have h1md : 0 < 1 - d := by linarith
    have hdμ : d < μ := by
      dsimp [μ]; rw [lt_div_iff₀ h1pd]; nlinarith
    have hμ1 : μ < 1 := by
      dsimp [μ]; rw [div_lt_one h1pd]; linarith
    refine ⟨hdμ, hμ1, ?_⟩
    have hprod : (μ - d) * (1 - μ) = d * ((1 - d) / (1 + d)) ^ 2 := by
      dsimp [μ]; field_simp [h1pd.ne']; ring
    rw [hprod, Real.sqrt_mul hd.le, Real.sqrt_sq (by positivity)]
    dsimp [μ]
    field_simp [h1pd.ne', h1md.ne', (Real.sqrt_pos.mpr hd).ne']
    rw [Real.sq_sqrt hd.le]

/-! ## §3. Quantum Rigidity Conservation & Tests (`quantum-rigidity.md`, `quantum-tests.md`) -/

/-- Conservation feedback linear growth (`quantum-rigidity.md` §§3–5), canonical massless scalar
cancellation, two-mass variance, and dyadic overlap telescoping (`quantum-tests.md` §§1, 2, 6):
1. If `A : ℝ → ℝ` has derivative `A'` on `[T, t]` (`0 < T ≤ t`) satisfying
   `s * A' s ≥ A s - c`, then `c + (t / T) * (A T - c) ≤ A t`;
2. Canonical massless scalar (`D = 6 h², C = -6 h², X = 24 h²`, `h > 0`, `Y = 8`) yields
   `A = 1, B = 3, Q = 3, L = 1 = A`;
3. Equal-weight two-mass variance: `(1/2)(x₁ - (x₁ + x₂)/2)² + (1/2)(x₂ - (x₁ + x₂)/2)² = (x₂ - x₁)²/4`;
4. Dyadic overlap telescoping: for `b n = r n - r (n + 1) / 2`,
   `∑_{n < N} 2^{-n} b n = r 0 - 2^{-N} r N`, and if `b n ≤ -log η` (`0 < η ≤ 1`), then
   `r 0 + 2 log η ≤ 2^{-N} r N`. -/
theorem quantum_rigidity_conservation_and_tests :
    (∀ {A A' : ℝ → ℝ} {T t c : ℝ}, 0 < T → T ≤ t →
      (∀ s ∈ Set.Icc T t, HasDerivAt A (A' s) s) →
      (∀ s ∈ Set.Icc T t, A s - c ≤ s * A' s) →
      c + (t / T) * (A T - c) ≤ A t) ∧
    (∀ {h : ℝ}, 0 < h →
      let D := 6 * h ^ 2
      let C := -6 * h ^ 2
      let X := 24 * h ^ 2
      let A := -C / D
      let B := 8 - 4 - A
      let Q := (D * X - C ^ 2) / D ^ 2
      let L := Q - A * (B - 1)
      A = 1 ∧ B = 3 ∧ Q = 3 ∧ L = 1) ∧
    (∀ x₁ x₂ : ℝ,
      (1 / 2) * (x₁ - (x₁ + x₂) / 2) ^ 2 + (1 / 2) * (x₂ - (x₁ + x₂) / 2) ^ 2 =
        (x₂ - x₁) ^ 2 / 4) ∧
    (∀ (r : ℕ → ℝ) (N : ℕ),
      (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * (r n - r (n + 1) / 2)) =
        r 0 - (2 : ℝ)⁻¹ ^ N * r N ∧
      (∀ {η : ℝ}, 0 < η → η ≤ 1 →
        (∀ n, r n - r (n + 1) / 2 ≤ -Real.log η) →
        r 0 + 2 * Real.log η ≤ (2 : ℝ)⁻¹ ^ N * r N)) := by
  refine ⟨?_, ?_, fun _ _ => by ring, ?_⟩
  · intro A A' T t c hT hTt hderiv hineq
    let g := fun s : ℝ => (A s - c) / s
    have hmono : MonotoneOn g (Set.Icc T t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc T t) ?_ ?_ ?_
      · intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hT hs.1
        exact (((hderiv s hs).sub_const c).div (hasDerivAt_id s) hs_pos.ne').continuousAt.continuousWithinAt
      · intro s hs
        have hs_cc : s ∈ Set.Icc T t := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le hT hs_cc.1
        exact (((hderiv s hs_cc).sub_const c).div (hasDerivAt_id s) hs_pos.ne').differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_cc : s ∈ Set.Icc T t := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le hT hs_cc.1
        have hg : HasDerivAt g ((A' s * s - (A s - c) * 1) / s ^ 2) s := by
          convert ((hderiv s hs_cc).sub_const c).div (hasDerivAt_id s) hs_pos.ne' using 1
          · ext u; simp [g, Pi.div_apply]
          · simp [id]
        rw [hg.deriv]
        have h1 : 0 ≤ A' s * s - (A s - c) * 1 := by linarith [hineq s hs_cc]
        exact div_nonneg h1 (sq_nonneg s)
    have hle : g T ≤ g t := hmono ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
    dsimp [g] at hle
    have ht : 0 < t := lt_of_lt_of_le hT hTt
    have hmul := mul_le_mul_of_nonneg_right hle ht.le
    have hrew : (A t - c) / t * t = A t - c := div_mul_cancel₀ _ ht.ne'
    have hrew2 : (A T - c) / T * t = (t / T) * (A T - c) := by ring
    linarith
  · intro h hh D C X A B Q L
    have hA : A = 1 := by dsimp [A, C, D]; field_simp [hh.ne']
    have hB : B = 3 := by dsimp [B]; rw [hA]; norm_num
    have hQ : Q = 3 := by dsimp [Q, D, X, C]; field_simp [hh.ne']; ring
    have hL : L = 1 := by dsimp [L]; rw [hQ, hA, hB]; norm_num
    exact ⟨hA, hB, hQ, hL⟩
  · intro r N
    have htele : (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * (r n - r (n + 1) / 2)) =
        r 0 - (2 : ℝ)⁻¹ ^ N * r N := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    refine ⟨htele, ?_⟩
    intro η hη0 hη1 hb
    have hlog_nn : 0 ≤ -Real.log η := by
      have : Real.log η ≤ 0 := Real.log_nonpos hη0.le hη1
      linarith
    have hsum_le : (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * (r n - r (n + 1) / 2)) ≤
        (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n) * (-Real.log η) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hb n) (by positivity)
    have hgeo : (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n) ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hrew : ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ N) := by ring
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      linarith
    have hprod : (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n) * (-Real.log η) ≤ 2 * (-Real.log η) :=
      mul_le_mul_of_nonneg_right hgeo hlog_nn
    linarith

/-! ## §4. Quantum Threshold & Radius Calibration (`quantum-threshold.md`, `radius.md`) -/

/-- Log-quadratic Lanczos bound & duality (`quantum-threshold.md` §§3, 5), and exact spherical
Bessel derivative telescoping & monotonicity (`radius.md` §§1–2):
1. For `0 < z ≤ 2`: `(z - 1)² / 8 ≤ z - 1 - log z`;
2. Duality & mass threshold: `0 ≤ ε < 1`, `0 < d < 1`, `1 ≤ ε + norm_Dh (1 - ε) / d` implies
   `d ≤ norm_Dh`; and `e^{-m τ} ≤ √(1 - d)` (`τ > 0`) implies `-log(1 - d) / (2 τ) ≤ m`;
3. Exact spherical Bessel telescoping (`radius.md` §1 Eq. (3)): for any family `j : ℕ → ℝ → ℝ`
   satisfying `HasDerivAt (j n) (n j_n(s) / s - j_{n+1}(s)) s` and
   `(2 n + 1) j_n(s) / s = j_{n-1}(s) + j_{n+1}(s)` for `1 ≤ n ≤ N` (`s > 0`), the polynomial
   residual `K_N(u) = 1 - (3/2) ∑_{n=1}^N n(n+1)(2n+1) j_n(u)² / u²` has exact derivative
   `K_N'(s) = 3 N (N + 1) (N + 2) j_N(s) j_{N+1}(s) / s²`;
4. Monotonicity integrand positivity: `0 < ((N + 2)/s) w - w' / (2 R)` for `s, R, w > 0, w' ≤ 0`. -/
theorem quantum_threshold_and_radius_identities :
    (∀ {z : ℝ}, 0 < z → z ≤ 2 → (z - 1) ^ 2 / 8 ≤ z - 1 - Real.log z) ∧
    ((∀ {ε d norm_Dh : ℝ}, 0 ≤ ε → ε < 1 → 0 < d → d < 1 →
        1 ≤ ε + norm_Dh * (1 - ε) / d → d ≤ norm_Dh) ∧
     (∀ {d m τ : ℝ}, 0 < d → d < 1 → 0 < τ → Real.exp (-m * τ) ≤ √(1 - d) →
        -Real.log (1 - d) / (2 * τ) ≤ m)) ∧
    (∀ (j : ℕ → ℝ → ℝ) (N : ℕ) {s : ℝ}, 1 ≤ N → 0 < s →
      (∀ n ∈ Finset.Icc 1 N, HasDerivAt (j n) ((n : ℝ) * j n s / s - j (n + 1) s) s) →
      (∀ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) + 1) * j n s / s = j (n - 1) s + j (n + 1) s) →
      HasDerivAt
        (fun u : ℝ => 1 - (3 / 2) *
          ∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (j n u) ^ 2 / u ^ 2)
        (3 * (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * j N s * j (N + 1) s / s ^ 2) s) ∧
    (∀ (N : ℕ) {s R w w' : ℝ}, 0 < s → 0 < R → 0 < w → w' ≤ 0 →
      0 < ((N : ℝ) + 2) / s * w - w' / (2 * R)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz0 hz2
    let g := fun t : ℝ => t - 1 - Real.log t - (t - 1) ^ 2 / 8
    have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g ((t - 1) * (4 - t) / (4 * t)) t := fun t ht => by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
      have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 8) ((t - 1) / 4) t := by
        have hp := (h1.pow 2).div_const (8 : ℝ)
        convert hp using 1; ring
      dsimp [g]
      convert (h1.sub h2).sub h3 using 1
      field_simp [ht.ne']
    have hg1 : g 1 = 0 := by dsimp [g]; simp
    rcases le_or_gt z 1 with hle | hgt
    · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro t ht; exact (hg_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht; exact (hg_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg_deriv t ht'.1).deriv]
          have hnum : (t - 1) * (4 - t) ≤ 0 := by nlinarith [ht'.1, ht'.2]
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [ht'.1])
      have := hanti ⟨hz0, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
      dsimp [g] at this hg1; linarith
    · have hmono : MonotoneOn g (Set.Icc 1 2) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
        · intro t ht; exact (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        · intro t ht; exact (hg_deriv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg_deriv t (by linarith [ht'.1])).deriv]
          have hnum : 0 ≤ (t - 1) * (4 - t) := by nlinarith [ht'.1, ht'.2]
          exact div_nonneg hnum (by linarith [ht'.1])
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hz2⟩ hgt.le
      dsimp [g] at this hg1; linarith
  · intro ε d norm_Dh hε0 hε1 hd0 hd1 hle
    have h1 : 1 - ε ≤ norm_Dh * (1 - ε) / d := by linarith
    rw [le_div_iff₀ hd0] at h1
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    nlinarith
  · intro d m τ hd0 hd1 hτ hle
    have h1md : 0 < 1 - d := sub_pos.mpr hd1
    have hsq : Real.exp (-2 * m * τ) ≤ 1 - d := by
      have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      rw [Real.sq_sqrt h1md.le, ← Real.exp_natCast_mul] at h1
      convert h1 using 2; ring
    have hlog := Real.log_le_log (Real.exp_pos _) hsq
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro j N s hN hs hderiv hrec
    -- Differentiate each summand and telescope!
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        HasDerivAt
          (fun u : ℝ => (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (j n u) ^ 2 / u ^ 2)
          ((2 / s ^ 2) *
            (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * j (n - 1) s * j n s -
              (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * j n s * j (n + 1) s)) s := fun n hn => by
      have hd_j := hderiv n hn
      have hr_j := hrec n hn
      have hnum : HasDerivAt
          (fun u : ℝ => (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (j n u) ^ 2)
          ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
            (2 * j n s * ((n : ℝ) * j n s / s - j (n + 1) s))) s := by
        have := (hd_j.pow 2).const_mul ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1))
        convert this using 1; ring
      have hden : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hdiv := hnum.div hden (pow_ne_zero 2 hs.ne')
      have hmul : (2 * (n : ℝ) + 1) * j n s = s * (j (n - 1) s + j (n + 1) s) := by
        rw [div_eq_iff hs.ne'] at hr_j; linarith
      have hderiv_eq :
          ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
              (2 * j n s * ((n : ℝ) * j n s / s - j (n + 1) s)) * s ^ 2 -
            (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * j n s ^ 2 * (2 * s)) / (s ^ 2) ^ 2 =
          (2 / s ^ 2) *
            (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * j (n - 1) s * j n s -
              (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * j n s * j (n + 1) s) := by
        have hstep :
            ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
                (2 * j n s * ((n : ℝ) * j n s / s - j (n + 1) s)) * s ^ 2 -
              (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * j n s ^ 2 * (2 * s)) / (s ^ 2) ^ 2 =
            (2 / s ^ 3) * (n : ℝ) * ((n : ℝ) + 1) * j n s *
              (((n : ℝ) - 1) * ((2 * (n : ℝ) + 1) * j n s) - (2 * (n : ℝ) + 1) * s * j (n + 1) s) := by
          field_simp [hs.ne']; ring
        rw [hstep, hmul]
        field_simp [hs.ne']; ring
      rw [hderiv_eq] at hdiv
      exact hdiv
    have hsum_d : HasDerivAt
        (fun u : ℝ => ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (j n u) ^ 2 / u ^ 2)
        (∑ n ∈ Finset.Icc 1 N,
          (2 / s ^ 2) *
            (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * j (n - 1) s * j n s -
              (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * j n s * j (n + 1) s)) s := by
      convert HasDerivAt.sum hterm using 1
      ext u; simp
    have htele : ∀ M : ℕ, 1 ≤ M →
        (∑ n ∈ Finset.Icc 1 M,
          (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * j (n - 1) s * j n s -
            (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * j n s * j (n + 1) s)) =
        -((M : ℝ) * ((M : ℝ) + 1) * ((M : ℝ) + 2) * j M s * j (M + 1) s) := by
      intro M hM
      induction M with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hk1]
          simp only [Nat.add_sub_cancel]
          push_cast; ring
    have hsum_val : (∑ n ∈ Finset.Icc 1 N,
          (2 / s ^ 2) *
            (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * j (n - 1) s * j n s -
              (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * j n s * j (n + 1) s)) =
        -(2 / s ^ 2) * ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * j N s * j (N + 1) s) := by
      rw [← Finset.mul_sum, htele N hN]; ring
    have hfin := (hsum_d.const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)
    convert hfin using 1
    rw [hsum_val]; ring
  · intro N s R w w' hs hR hw hw'
    have h1 : 0 < ((N : ℝ) + 2) / s * w := by positivity
    have h2 : w' / (2 * R) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw' (by positivity)
    linarith

/-! ## §5. Soft Stress & Thin Loops (`soft-stress.md`, `thin-loops.md`) -/

/-- Soft-stress covariance monotonicity & finite-difference kernel monotonicity
(`soft-stress.md` §§2–3) and thin-loops Casimir contraction & great-circle lower bound
(`thin-loops.md` §§1, 3, 4, 6):
1. Antitone Chebyshev covariance: for nonnegative weights `w` and `s, a : Fin m → ℝ` with
   `s i ≤ s j → a j ≤ a i`, `0 ≤ ∑ i, ∑ j, w i * w j * (s i - s j) * (a j - a i)`;
2. Finite-difference error `e_h(s) = 1 / (2 s) + (τ² / 4) (h² / (1 - e^{-h s})² - 1 / s²)`
   (`s > 0, h > 0, τ ≥ 0`) satisfies `0 ≤ e_h(s)`, exact derivative
   `e_h'(s) = (-s + τ² (1 - (h s / (1 - e^{-h s}))³ e^{-h s})) / (2 s³)`, and `e_h'(s) ≤ 0`
   whenever `h τ² ≤ 1`;
3. For `n ≥ 1`, `c_n = n (n + 2) / 4`: `(n + 1)² / (1 + c_n)² ≤ 16 / (n + 1)²`;
4. Casimir contraction: `c > 0, A > 0, 0 ≤ y2, c y2 ≤ A (1 - y2)` implies `y2 ≤ (1 + c / A)⁻¹`;
5. Great-circle bound: for `0 ≤ u ≤ π`, `u² / π² ≤ 2 (1 - cos(u / 2))`. -/
theorem soft_stress_and_thin_loops :
    (∀ {m : ℕ} (w s a : Fin m → ℝ), (∀ i, 0 ≤ w i) → (∀ i j, s i ≤ s j → a j ≤ a i) →
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * w j * (s i - s j) * (a j - a i)) ∧
    (∀ {h τ s : ℝ}, 0 < h → 0 ≤ τ → 0 < s →
      let e_h := fun u : ℝ =>
        1 / (2 * u) + (τ ^ 2 / 4) * (h ^ 2 / (1 - Real.exp (-(h * u))) ^ 2 - 1 / u ^ 2)
      let e_h' := fun u : ℝ =>
        (-u + τ ^ 2 * (1 - (h * u / (1 - Real.exp (-(h * u)))) ^ 3 * Real.exp (-(h * u)))) /
          (2 * u ^ 3)
      0 ≤ e_h s ∧ HasDerivAt e_h (e_h' s) s ∧ (h * τ ^ 2 ≤ 1 → e_h' s ≤ 0)) ∧
    (∀ n : ℕ, 1 ≤ n →
      let c_n : ℝ := (n : ℝ) * ((n : ℝ) + 2) / 4
      ((n : ℝ) + 1) ^ 2 / (1 + c_n) ^ 2 ≤ 16 / ((n : ℝ) + 1) ^ 2) ∧
    (∀ {c A y2 : ℝ}, 0 < c → 0 < A → 0 ≤ y2 → c * y2 ≤ A * (1 - y2) →
      y2 ≤ (1 + c / A)⁻¹) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ Real.pi →
      u ^ 2 / Real.pi ^ 2 ≤ 2 * (1 - Real.cos (u / 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m w s a hw hanti
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hprod : 0 ≤ (s i - s j) * (a j - a i) := by
      rcases le_total (s i) (s j) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hanti i j hle))
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hanti j i hle))
    have hww : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    nlinarith
  · intro h τ s hh hτ hs e_h e_h'
    have hhs : 0 < h * s := mul_pos hh hs
    have hq_pos : 0 < 1 - Real.exp (-(h * s)) := by
      have : Real.exp (-(h * s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hq_le : 1 - Real.exp (-(h * s)) ≤ h * s := by
      linarith [Real.add_one_le_exp (-(h * s))]
    have hfrac : 1 / s ≤ h / (1 - Real.exp (-(h * s))) := by
      rw [div_le_div_iff₀ hs hq_pos]; linarith
    have hnn : 0 ≤ e_h s := by
      dsimp [e_h]
      have hsq : 1 / s ^ 2 ≤ h ^ 2 / (1 - Real.exp (-(h * s))) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hfrac 2
        simpa [div_pow] using this
      have h1 : 0 ≤ 1 / (2 * s) := by positivity
      have h2 : 0 ≤ (τ ^ 2 / 4) * (h ^ 2 / (1 - Real.exp (-(h * s))) ^ 2 - 1 / s ^ 2) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
      linarith
    have hderiv : HasDerivAt e_h (e_h' s) s := by
      have h1 : HasDerivAt (fun u : ℝ => 1 / (2 * u)) (-1 / (2 * s ^ 2)) s := by
        have := (hasDerivAt_inv hs.ne').const_mul (1 / 2 : ℝ)
        convert this using 1
        · ext u; rw [one_div, one_div, mul_inv]
        · field_simp [hs.ne']
      have h2 : HasDerivAt (fun u : ℝ => 1 / u ^ 2) (-2 / s ^ 3) s := by
        have := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')
        convert this using 1 <;> [ext u; skip]
        · simp [one_div]
        · field_simp [hs.ne']; ring
      have hq : HasDerivAt (fun u : ℝ => 1 - Real.exp (-(h * u))) (h * Real.exp (-(h * s))) s := by
        have hlin : HasDerivAt (fun u : ℝ => -(h * u)) (-h) s := by
          convert (hasDerivAt_id s).const_mul (-h) using 1
          · ext u; simp [id]
          · ring
        have := (hlin.exp).const_sub (1 : ℝ)
        convert this using 1; ring
      have h3 : HasDerivAt (fun u : ℝ => h ^ 2 / (1 - Real.exp (-(h * u))) ^ 2)
          (-2 * h ^ 3 * Real.exp (-(h * s)) / (1 - Real.exp (-(h * s))) ^ 3) s := by
        have hq2 : HasDerivAt (fun u : ℝ => (1 - Real.exp (-(h * u))) ^ 2)
            (2 * (1 - Real.exp (-(h * s))) * (h * Real.exp (-(h * s)))) s := by
          convert hq.pow 2 using 1; ring
        have hdiv := (hasDerivAt_const s (h ^ 2)).div hq2 (pow_ne_zero 2 hq_pos.ne')
        convert hdiv using 1
        field_simp [hq_pos.ne']; ring
      dsimp [e_h, e_h']
      convert h1.add ((h3.sub h2).const_mul (τ ^ 2 / 4)) using 1
      field_simp [hs.ne', hq_pos.ne']; ring
    refine ⟨hnn, hderiv, ?_⟩
    intro hht
    dsimp [e_h']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hge1 : 1 ≤ h * s / (1 - Real.exp (-(h * s))) := (one_le_div hq_pos).mpr hq_le
    have hge1_3 : 1 ≤ (h * s / (1 - Real.exp (-(h * s)))) ^ 3 := one_le_pow₀ hge1
    have hmul : Real.exp (-(h * s)) ≤ (h * s / (1 - Real.exp (-(h * s)))) ^ 3 * Real.exp (-(h * s)) := by
      simpa using mul_le_mul_of_nonneg_right hge1_3 (Real.exp_pos _).le
    have hbr : 1 - (h * s / (1 - Real.exp (-(h * s)))) ^ 3 * Real.exp (-(h * s)) ≤ h * s := by
      linarith
    have hτbr : τ ^ 2 * (1 - (h * s / (1 - Real.exp (-(h * s)))) ^ 3 * Real.exp (-(h * s))) ≤
        τ ^ 2 * (h * s) := mul_le_mul_of_nonneg_left hbr (sq_nonneg τ)
    nlinarith
  · intro n _ c_n
    dsimp [c_n]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 1 + (n : ℝ) * ((n : ℝ) + 2) / 4 := by positivity
    rw [div_le_div_iff₀ (sq_pos_of_pos h2) (sq_pos_of_pos h1)]
    have hrew : 16 * (1 + (n : ℝ) * ((n : ℝ) + 2) / 4) ^ 2 = ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) ^ 2 := by
      ring
    rw [hrew]
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  · intro c A y2 hc hA hy2 hle
    have h1 : (A + c) * y2 ≤ A := by linarith
    have hpos : 0 < 1 + c / A := by positivity
    rw [← one_div, le_div_iff₀ hpos]
    have hrew : y2 * (1 + c / A) = (A + c) * y2 / A := by field_simp [hA.ne']
    rw [hrew, div_le_one hA]; exact h1
  · intro u hu0 huπ
    have hcos : 2 * (1 - Real.cos (u / 2)) = 4 * Real.sin (u / 4) ^ 2 := by
      have h := Real.cos_two_mul (u / 4)
      rw [show 2 * (u / 4) = u / 2 by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (u / 4)
      nlinarith
    rw [hcos]
    have hsin : (2 / Real.pi) * (u / 4) ≤ Real.sin (u / 4) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    have hrew : 4 * ((2 / Real.pi) * (u / 4)) ^ 2 = u ^ 2 / Real.pi ^ 2 := by
      field_simp [Real.pi_pos.ne']; ring
    linarith

end YMMassGap.BendingMatrixRigidityBand
