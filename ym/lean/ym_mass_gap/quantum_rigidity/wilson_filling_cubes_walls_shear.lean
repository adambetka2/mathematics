import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Yang–Mills Identities & Inequalities: Wilson Filling, Second Stiffness,
# Glued Cubes, Orientation Moments, Walls, Shear, Rotation, Row, and Blocked Color

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
nine core Yang–Mills notes:
- `docs/ym/wilson-filling.md` §8: SU(2) 8-spin cell strict sign `Q ≥ 4 D / (3 (6 β + 4)) ≥ 2 D / (15 β)`,
  `β² V ≥ D / 4830`, and wall-stiffness reduction `β (F - S_wall) ≤ (β m_β - 1/9660) E_in`;
- `docs/ym/wilson-second.md` §§1, 4–5: group constant `g_π = b_π/100 + C_A/1280` (`29/800` for SU(2)),
  second-stiffness lower bound from `D_4 - D_1 > q/50` and `J_4 - J_1 > q/160`, exact 8-vertex
  star-graph Laplacian Moore–Penrose pseudoinverse `192 G = 32 I - 4 P - 3 J`, and `1 - λ⁴ ≤ 4 (1 - λ)`;
- `docs/ym/glued-cubes.md` §§3, 7 & `docs/ym/orientation-moments.md` §§4–6:
  linear Bianchi off-diagonal cancellation `-2 ∑ t_p ‖n_p‖²`, cubic 12-term sum `= 8 |t|²`,
  spectral band weight `E³ - l² E - E⁵ / L²`, and Bochner kernel bounds `1/x ≤ (1 - e^{-x})⁻¹ ≤ 1 + 1/x`;
- `docs/ym/walls.md` §§1, 3–5: wall fraction `(9b² - 6b + 1)/(4b³)`, Birkhoff–Hilbert TV contraction
  `(1 - l)(H - 1)/(H - l) ≤ (√r - 1)/(√r + 1) = tanh((log r)/4)`, Fejér–Chebyshev kernel bound
  `(1 - cos² u) p_d(u)² ≤ (2d - 1)^{-2}`, and clipping bound `max(|x| - C, 0) ≤ x² / (4 C)`;
- `docs/ym/shear.md` §§4, 7–8, `docs/ym/rotation.md` §§4–5, `docs/ym/row.md` §3, &
  `docs/ym/blocked-color.md` §1: dyadic sum `15/16`, strong-coupling disk `v / (1 - 400 v) < 1/32`,
  rank-one cut inequality, 4D shear Frobenius split `1 - 2 ∑ c_i²`, sharp polarization ceiling
  `√(6 (1 - 2 w²)) + w ≤ √(13/2)`, numerical target `1/(λ (16 K)²) > 10⁻¹²`, single-row crossing
  bounds `θ/z ≤ t ≤ 1/(z v)` and `1/(2 z_*) ≤ t ≤ 2/z_*`, and blocked-color defect ratio bounds.
-/

namespace YMMassGap.WilsonFillingCubesWallsShear

open BigOperators
open scoped RealInnerProductSpace

/-! ## §1. Wilson Filling & Second Stiffness Decrease (`wilson-filling.md`, `wilson-second.md`) -/

/-- SU(2) 8-spin cell strict sign (`docs/ym/wilson-filling.md` §8) and second strict stiffness
decrease (`docs/ym/wilson-second.md` §§1, 4–5):
1. For `β ≥ 1`, `D > 0`, `Q ≥ 4 D / (3 (6 β + 4))`, `V ≥ Q² / (84 D + 14 β Q)`:
   `2 D / (15 β) ≤ Q`, `D / 4830 ≤ β² V`, and `β (F - S_wall) ≤ β m_β D - (β² / 2) V` implies
   `β (F - S_wall) ≤ (β m_β - 1 / 9660) D`;
2. With `g_π = b_π / 100 + C_A / 1280`: at `(b_π, C_A) = (3, 8)` we have `g_π = 29 / 800`, and
   `D_4 - D_1 > q / 50`, `J_4 - J_1 > q / 160` imply `(b_π / 2)(D_4 - D_1) + (C_A / 8)(J_4 - J_1) > g_π q`;
3. Exact 8-vertex star-graph Laplacian pseudoinverse in any ring `M`: if `P² = 2 P`, `P J = 2 J`,
   `J P = 2 J`, `J² = 8 J`, then for `L = 6 + P - J` and `G192 = 32 - 4 P - 3 J`:
   `L * G192 = 192 - 24 J`, `G192 * L = 192 - 24 J`, `G192 * J = 0`, and `J * G192 = 0`;
4. Low-band slice difference: `1 - λ⁴ ≤ 4 (1 - λ)` for `0 ≤ λ ≤ 1`. -/
theorem wilson_filling_and_second_stiffness
    {M : Type*} [Ring M] :
    (∀ {β D Q V F S_wall m_β : ℝ}, 1 ≤ β → 0 < D →
      4 * D / (3 * (6 * β + 4)) ≤ Q → Q ^ 2 / (84 * D + 14 * β * Q) ≤ V →
      β * (F - S_wall) ≤ β * m_β * D - (β ^ 2 / 2) * V →
      2 * D / (15 * β) ≤ Q ∧ D / 4830 ≤ β ^ 2 * V ∧
      β * (F - S_wall) ≤ (β * m_β - 1 / 9660) * D) ∧
    (((3 : ℝ) / 100 + 8 / 1280 = 29 / 800) ∧
     (∀ {b_π C_A q D4 D1 J4 J1 : ℝ}, 0 < b_π → 0 < C_A → 0 < q →
        q / 50 < D4 - D1 → q / 160 < J4 - J1 →
        (b_π / 100 + C_A / 1280) * q < (b_π / 2) * (D4 - D1) + (C_A / 8) * (J4 - J1))) ∧
    (∀ (P J : M), P * P = 2 * P → P * J = 2 * J → J * P = 2 * J → J * J = 8 * J →
      let L : M := 6 + P - J
      let G192 : M := 32 - 4 * P - 3 * J
      L * G192 = 192 - 24 * J ∧ G192 * L = 192 - 24 * J ∧
      G192 * J = 0 ∧ J * G192 = 0) ∧
    (∀ {lam : ℝ}, 0 ≤ lam → lam ≤ 1 → 1 - lam ^ 4 ≤ 4 * (1 - lam)) := by
  refine ⟨?_, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro β D Q V F S_wall m_β hβ hD hQ hV hF
    have hβpos : 0 < β := by linarith
    have h64 : 0 < 6 * β + 4 := by linarith
    have hQ_lb : 2 * D / (15 * β) ≤ Q := by
      have h1 : 2 * D / (15 * β) ≤ 4 * D / (3 * (6 * β + 4)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans hQ
    have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_lb
    set q₀ := 2 * D / (15 * β)
    have hq₀_pos : 0 < q₀ := by positivity
    have hmono : q₀ ^ 2 / (84 * D + 14 * β * q₀) ≤ Q ^ 2 / (84 * D + 14 * β * Q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : Q ^ 2 * (84 * D + 14 * β * q₀) - q₀ ^ 2 * (84 * D + 14 * β * Q) =
          (Q - q₀) * (84 * D * (Q + q₀) + 14 * β * Q * q₀) := by ring
      have hnn : 0 ≤ (Q - q₀) * (84 * D * (Q + q₀) + 14 * β * Q * q₀) :=
        mul_nonneg (sub_nonneg.mpr hQ_lb) (by positivity)
      linarith
    have heval : β ^ 2 * (q₀ ^ 2 / (84 * D + 14 * β * q₀)) = D / 4830 := by
      dsimp [q₀]
      have hden : 84 * D + 14 * β * (2 * D / (15 * β)) = 1288 * D / 15 := by
        field_simp [hβpos.ne']; ring
      rw [hden]
      field_simp [hβpos.ne', hD.ne']
      ring
    have hV_lb : D / 4830 ≤ β ^ 2 * V := by
      have h1 := mul_le_mul_of_nonneg_left (hmono.trans hV) (sq_nonneg β)
      linarith
    refine ⟨hQ_lb, hV_lb, ?_⟩
    linarith
  · intro b_π C_A q D4 D1 J4 J1 hb hCA hq hD hJ
    nlinarith
  · intro P J hPP hPJ hJP hJJ L G192
    dsimp [L, G192]
    have h32_6 : (32 : ℤ) • (6 : M) = 192 := by rw [zsmul_eq_mul]; norm_num
    have h6_32 : (6 : ℤ) • (32 : M) = 192 := by rw [zsmul_eq_mul]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (6 + P - J) * (32 - 4 * P - 3 * J)
          = 192 + 8 * P - 50 * J - 4 * (P * P) - 3 * (P * J) + 4 * (J * P) + 3 * (J * J) := by
            noncomm_ring; rw [h32_6]; abel
        _ = 192 - 24 * J := by
            rw [hPP, hPJ, hJP, hJJ]; noncomm_ring
    · calc (32 - 4 * P - 3 * J) * (6 + P - J)
          = 192 + 8 * P - 50 * J - 4 * (P * P) + 4 * (P * J) - 3 * (J * P) + 3 * (J * J) := by
            noncomm_ring; rw [h6_32]; abel
        _ = 192 - 24 * J := by
            rw [hPP, hPJ, hJP, hJJ]; noncomm_ring
    · calc (32 - 4 * P - 3 * J) * J
          = 32 * J - 4 * (P * J) - 3 * (J * J) := by noncomm_ring
        _ = 0 := by rw [hPJ, hJJ]; noncomm_ring
    · calc J * (32 - 4 * P - 3 * J)
          = 32 * J - 4 * (J * P) - 3 * (J * J) := by noncomm_ring
        _ = 0 := by rw [hJP, hJJ]; noncomm_ring
  · intro lam h0 h1
    have hfac : 4 * (1 - lam) - (1 - lam ^ 4) = (1 - lam) * (3 - lam - lam ^ 2 - lam ^ 3) := by ring
    have h2 : lam ^ 2 ≤ 1 := by nlinarith
    have h3 : lam ^ 3 ≤ 1 := by nlinarith
    have hnn : 0 ≤ (1 - lam) * (3 - lam - lam ^ 2 - lam ^ 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-! ## §2. Glued Cubes & Orientation Moments (`glued-cubes.md`, `orientation-moments.md`) -/

/-- Linear Bianchi off-diagonal cancellation (`glued-cubes.md` §3), cubic 12-term sum identity
(`glued-cubes.md` §7), spectral band weight bounds (`orientation-moments.md` §§4–6), and
continuous-time Bochner kernel inequality:
1. In any real inner product space `H`, if `∑ p : Fin k, n p = 0`, then
   `∑ p, ∑ q, (t p + t q) ⟪n p, n q⟫ = 0` and
   `∑ p, ∑ q ∈ univ.erase p, (t p + t q) ⟪n p, n q⟫ = -2 ∑ p, t p ‖n p‖²`;
2. For `t : Fin 3 → ℝ`, the 12-term cubic sum `∑_{i<j, σ,η=±1} (σ t_i + η t_j)² = 8 (t₀² + t₁² + t₂²)`;
3. For `0 < l < L`, `E ≥ 0`, `w(E) = E³ - l² E - E⁵ / L²` satisfies `w(E) ≤ 0` outside `(l, L)`
   and `w(E) ≤ L³` on `[l, L]`;
4. For `x > 0`, `1 / x ≤ (1 - e^{-x})⁻¹ ≤ 1 + 1 / x`. -/
theorem glued_cubes_and_orientation_moments
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (∀ {k : ℕ} (n : Fin k → H) (t : Fin k → ℝ), (∑ p : Fin k, n p) = 0 →
      (∑ p : Fin k, ∑ q : Fin k, (t p + t q) * ⟪n p, n q⟫) = 0 ∧
      (∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, (t p + t q) * ⟪n p, n q⟫) =
        -2 * ∑ p : Fin k, t p * ‖n p‖ ^ 2) ∧
    (∀ t : Fin 3 → ℝ,
      ((t 0 + t 1) ^ 2 + (t 0 - t 1) ^ 2 + (-t 0 + t 1) ^ 2 + (-t 0 - t 1) ^ 2) +
      ((t 0 + t 2) ^ 2 + (t 0 - t 2) ^ 2 + (-t 0 + t 2) ^ 2 + (-t 0 - t 2) ^ 2) +
      ((t 1 + t 2) ^ 2 + (t 1 - t 2) ^ 2 + (-t 1 + t 2) ^ 2 + (-t 1 - t 2) ^ 2) =
        8 * (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2)) ∧
    (∀ {l L E : ℝ}, 0 < l → l < L → 0 ≤ E →
      let w := E ^ 3 - l ^ 2 * E - E ^ 5 / L ^ 2
      (E ≤ l → w ≤ 0) ∧ (L ≤ E → w ≤ 0) ∧ (l ≤ E → E ≤ L → w ≤ L ^ 3)) ∧
    (∀ {x : ℝ}, 0 < x →
      1 / x ≤ (1 - Real.exp (-x))⁻¹ ∧ (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x) := by
  refine ⟨?_, fun _ => by ring, ?_, ?_⟩
  · intro k n t hsum
    have h1 : (∑ p : Fin k, ∑ q : Fin k, t p * ⟪n p, n q⟫) = 0 := by
      have : ∀ p : Fin k, (∑ q : Fin k, t p * ⟪n p, n q⟫) = 0 := fun p => by
        rw [← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero]
      simp [this]
    have h2 : (∑ p : Fin k, ∑ q : Fin k, t q * ⟪n p, n q⟫) = 0 := by
      rw [Finset.sum_comm]
      have : ∀ q : Fin k, (∑ p : Fin k, t q * ⟪n p, n q⟫) = 0 := fun q => by
        rw [← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left, mul_zero]
      simp [this]
    have htot : (∑ p : Fin k, ∑ q : Fin k, (t p + t q) * ⟪n p, n q⟫) = 0 := by
      have : ∀ p : Fin k, ∑ q : Fin k, (t p + t q) * ⟪n p, n q⟫ =
          (∑ q : Fin k, t p * ⟪n p, n q⟫) + (∑ q : Fin k, t q * ⟪n p, n q⟫) := fun p => by
        simp_rw [add_mul, Finset.sum_add_distrib]
      simp_rw [this, Finset.sum_add_distrib, h1, h2, add_zero]
    refine ⟨htot, ?_⟩
    have hsplit : ∀ p : Fin k,
        (∑ q : Fin k, (t p + t q) * ⟪n p, n q⟫) =
        2 * (t p * ‖n p‖ ^ 2) + ∑ q ∈ Finset.univ.erase p, (t p + t q) * ⟪n p, n q⟫ := fun p => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), real_inner_self_eq_norm_sq]
      ring
    have hsum_split : (∑ p : Fin k, ∑ q : Fin k, (t p + t q) * ⟪n p, n q⟫) =
        2 * (∑ p : Fin k, t p * ‖n p‖ ^ 2) +
        ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, (t p + t q) * ⟪n p, n q⟫ := by
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · intro l L E hl hlt hE w
    have hL : 0 < L := hl.trans hlt
    refine ⟨?_, ?_, ?_⟩
    · intro hEl
      have hsq : E ^ 2 ≤ l ^ 2 := by nlinarith
      have h1 : E ^ 3 - l ^ 2 * E ≤ 0 := by
        rw [show E ^ 3 - l ^ 2 * E = E * (E ^ 2 - l ^ 2) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hE (sub_nonpos.mpr hsq)
      have h2 : 0 ≤ E ^ 5 / L ^ 2 := by positivity
      dsimp [w]; linarith
    · intro hLE
      have h1 : E ^ 3 ≤ E ^ 5 / L ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hL)]
        have : E ^ 2 ≥ L ^ 2 := by nlinarith
        nlinarith [pow_nonneg hE 3]
      have h2 : 0 ≤ l ^ 2 * E := by positivity
      dsimp [w]; linarith
    · intro _ hEL
      have h1 : E ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hE hEL 3
      have h2 : 0 ≤ l ^ 2 * E + E ^ 5 / L ^ 2 := by positivity
      dsimp [w]; linarith
  · intro x hx
    have hpos : 0 < 1 - Real.exp (-x) := by
      have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_le_inv₀ hx hpos]
      linarith [Real.add_one_le_exp (-x)]
    · rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne']]
      rw [← one_div, div_le_div_iff₀ hpos hx]
      have h1 : (x + 1) * Real.exp (-x) ≤ 1 := by
        have hexp : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-x)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      nlinarith

/-! ## §3. Walls Fraction, Birkhoff–Hilbert Contraction, Fejér–Chebyshev & Clipping (`walls.md`) -/

/-- Exact wall identities and inequalities (`docs/ym/walls.md` §§1, 3–5):
1. Wall fraction identity: `(9 b² - 6 b + 1) / (4 b³) = 1 - (3 b (b - 1)² + (b - 1)³) / (4 b³)`;
2. Birkhoff–Hilbert TV contraction: for `0 < l ≤ 1 ≤ H` with `l < H` and `r = H / l`:
   `(1 - l)(H - 1)/(H - l) ≤ (√r - 1)/(√r + 1) = tanh((log r)/4)`;
3. Fejér–Chebyshev kernel bound: for `1 ≤ d`, `sin u ≠ 0`,
   `(1 - cos² u) (sin((2d - 1) u) / ((2d - 1) sin u))² ≤ 1 / (2d - 1)²`;
4. Quadratic clipping bound: `max (|x| - C) 0 ≤ x² / (4 C)` for all `C > 0` and `x : ℝ`. -/
theorem walls_fraction_birkhoff_and_fejer :
    (∀ {b : ℝ}, b ≠ 0 →
      (9 * b ^ 2 - 6 * b + 1) / (4 * b ^ 3) =
        1 - (3 * b * (b - 1) ^ 2 + (b - 1) ^ 3) / (4 * b ^ 3)) ∧
    (∀ {l H : ℝ}, 0 < l → l ≤ 1 → 1 ≤ H → l < H →
      let r := H / l
      (1 - l) * (H - 1) / (H - l) ≤ (√r - 1) / (√r + 1) ∧
      (√r - 1) / (√r + 1) = Real.tanh (Real.log r / 4)) ∧
    (∀ (d : ℕ) (u : ℝ), 1 ≤ d → Real.sin u ≠ 0 →
      (1 - Real.cos u ^ 2) *
        (Real.sin ((2 * (d : ℝ) - 1) * u) / ((2 * (d : ℝ) - 1) * Real.sin u)) ^ 2 ≤
        1 / (2 * (d : ℝ) - 1) ^ 2) ∧
    (∀ {C : ℝ} (x : ℝ), 0 < C → max (|x| - C) 0 ≤ x ^ 2 / (4 * C)) := by
  refine ⟨fun hb => by field_simp [hb]; ring, ?_, ?_, ?_⟩
  · intro l H hl hl1 h1H hlH r
    have hH : 0 < H := hl.trans hlH
    have hr : 0 < r := div_pos hH hl
    have hsqrt_r : √r = √H / √l := Real.sqrt_div hH.le l
    have hsr_pos : 0 < √r := Real.sqrt_pos.mpr hr
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (sub_pos.mpr hlH) (by linarith)]
      rw [hsqrt_r]
      set a := √H
      set b := √l
      have hsl : 0 < b := Real.sqrt_pos.mpr hl
      have hsH : 0 < a := Real.sqrt_pos.mpr hH
      have hHsq : a ^ 2 = H := Real.sq_sqrt hH.le
      have hlsq : b ^ 2 = l := Real.sq_sqrt hl.le
      have hdiff : (a / b - 1) * (H - l) - (1 - l) * (H - 1) * (a / b + 1) =
          ((a + b) / b) * (1 - a * b) ^ 2 := by
        field_simp [hsl.ne']
        rw [← hHsq, ← hlsq]; ring
      have hnn : 0 ≤ ((a + b) / b) * (1 - a * b) ^ 2 := by positivity
      linarith
    · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (Real.log r / 4) * Real.exp (Real.log r / 4) = √r := by
        rw [← Real.exp_add, show Real.log r / 4 + Real.log r / 4 = Real.log r / 2 by ring]
        have hsq : Real.exp (Real.log r / 2) ^ 2 = r := by
          rw [sq, ← Real.exp_add, show Real.log r / 2 + Real.log r / 2 = Real.log r by ring,
            Real.exp_log hr]
        exact (calc √r = √(Real.exp (Real.log r / 2) ^ 2) := by rw [hsq]
          _ = Real.exp (Real.log r / 2) := Real.sqrt_sq (Real.exp_pos _).le).symm
      have h2 : Real.exp (Real.log r / 4) * Real.exp (-(Real.log r / 4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp (Real.log r / 4) := Real.exp_pos _
      have hden1 : Real.exp (Real.log r / 4) + Real.exp (-(Real.log r / 4)) ≠ 0 := by positivity
      have hden2 : √r + 1 ≠ 0 := by linarith
      field_simp [hden1, hden2]
      nlinarith [h1, h2]
  · intro d u hd hsin
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hsc : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    rw [hsc]
    have hsimp : Real.sin u ^ 2 *
        (Real.sin ((2 * (d : ℝ) - 1) * u) / ((2 * (d : ℝ) - 1) * Real.sin u)) ^ 2 =
        Real.sin ((2 * (d : ℝ) - 1) * u) ^ 2 / (2 * (d : ℝ) - 1) ^ 2 := by
      field_simp [hd_pos.ne', hsin]
    rw [hsimp]
    exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
  · intro C x hC
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hsq : 0 ≤ (|x| - 2 * C) ^ 2 := sq_nonneg _
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith

/-! ## §4. Shear, Rotation, Single Row & Blocked Color (`shear.md`, `rotation.md`, `row.md`, `blocked-color.md`) -/

/-- Shear strong-coupling & rank-one cut (`shear.md` §§4, 7–8), rotation polarization split &
target (`rotation.md` §§4–5), single-row crossing (`row.md` §3), and blocked-color defect
(`blocked-color.md` §1):
1. `∑_{j=0}^3 2^j / 16 = 15/16`, `X₂ ≤ X₀ → X₀ ≤ 2 X₀ - X₂`, strong-coupling disk
   `v = (e^{10⁻⁴} - 1)(32/31)²¹` satisfies `400 v < 1` and `v / (1 - 400 v) < 1 / 32`, and rank-one
   cut `(∑ λ_i²)(∑ g_i)² / (∑ λ_i g_i)² ≥ (∑ λ_i²) / M²` for `0 ≤ λ_i ≤ M`, `0 ≤ g_i`;
2. For orthonormal `p, q ∈ ℝ⁴`: `∑ c_i = 0`, `∑_{i<k} a_{ik}² = 1 - 2 ∑ c_i²`, sharp polarization
   ceiling `√(6 (1 - 2 w²)) + w ≤ √(13/2)` (`2 w² ≤ 1`), and numerical target
   `10⁻¹² < 1 / (λ (16 K)²)` for `K = 8⁴ (4 π² / 3)`, `λ = (3 / (2 π)) √(13/2)`;
3. Single-row crossing: `θ + v = 1`, `max 1 (z t) ≤ f`, `v f ≤ 1`, `θ f ≤ z t` (`z > 0`) imply
   `θ / z ≤ t`, `v > 0 → t ≤ 1 / (z v)`, and at `θ = v = 1/2`: `1 / (2 z) ≤ t ≤ 2 / z`;
   plus log-odds crossover `log((3/4)/(1/4)) - log((1/4)/(3/4)) = log 9`;
4. Blocked color: for `k ≥ 2`, `c_k = 1 - 1 / k² > 0`, and `|τ - (1 - a)| ≤ q (1 - a)` (`0 ≤ a < 1`)
   implies `1 - q ≤ τ / (1 - a) ≤ 1 + q`. -/
theorem shear_rotation_row_and_blocked_color :
    ((∑ j ∈ Finset.range 4, (2 : ℝ) ^ j / 16) = 15 / 16 ∧
     (∀ {X₀ X₂ : ℝ}, X₂ ≤ X₀ → X₀ ≤ 2 * X₀ - X₂) ∧
     (let v := (Real.exp (1 / 10000 : ℝ) - 1) * (32 / 31) ^ 21
      400 * v < 1 ∧ v / (1 - 400 * v) < 1 / 32) ∧
     (∀ {m : ℕ} (lam g : Fin m → ℝ) {M : ℝ}, 0 < M →
        (∀ i, 0 ≤ lam i) → (∀ i, lam i ≤ M) → (∀ i, 0 ≤ g i) →
        0 < ∑ i, lam i * g i →
        (∑ i, lam i ^ 2) / M ^ 2 ≤
          (∑ i, lam i ^ 2) * (∑ i, g i) ^ 2 / (∑ i, lam i * g i) ^ 2)) ∧
    ((∀ (p q : Fin 4 → ℝ),
        (∑ i : Fin 4, p i ^ 2) = 1 → (∑ i : Fin 4, q i ^ 2) = 1 →
        (∑ i : Fin 4, p i * q i) = 0 →
        (∑ i : Fin 4, p i * q i) = 0 ∧
        (∑ i : Fin 4, ∑ k : Fin 4,
          if i < k then (p i * q k + p k * q i) ^ 2 else 0) =
          1 - 2 * ∑ i : Fin 4, (p i * q i) ^ 2) ∧
     (∀ {w : ℝ}, 2 * w ^ 2 ≤ 1 → √(6 * (1 - 2 * w ^ 2)) + w ≤ √(13 / 2)) ∧
     (let K : ℝ := 8 ^ 4 * (4 * Real.pi ^ 2 / 3)
      let lam : ℝ := (3 / (2 * Real.pi)) * √(13 / 2)
      (1 / 10 ^ 12 : ℝ) < 1 / (lam * (16 * K) ^ 2))) ∧
    ((∀ {z t f θ v : ℝ}, 0 < z → 0 ≤ t → 0 < f → 0 ≤ θ → 0 ≤ v →
        θ + v = 1 → max 1 (z * t) ≤ f → v * f ≤ 1 → θ * f ≤ z * t →
        θ / z ≤ t ∧ (0 < v → t ≤ 1 / (z * v))) ∧
     (∀ {z t f : ℝ}, 0 < z → 0 ≤ t → 0 < f → max 1 (z * t) ≤ f →
        (1 / 2) * f ≤ 1 → (1 / 2) * f ≤ z * t → 1 / (2 * z) ≤ t ∧ t ≤ 2 / z) ∧
     (Real.log ((3 / 4 : ℝ) / (1 / 4)) - Real.log ((1 / 4 : ℝ) / (3 / 4)) = Real.log 9)) ∧
    ((∀ k : ℕ, 2 ≤ k → (0 : ℝ) < 1 - 1 / (k : ℝ) ^ 2) ∧
     (∀ {τ a q : ℝ}, 0 ≤ a → a < 1 → |τ - (1 - a)| ≤ q * (1 - a) →
        1 - q ≤ τ / (1 - a) ∧ τ / (1 - a) ≤ 1 + q)) := by
  refine ⟨⟨?_, fun h => by linarith, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [Finset.sum_range_succ]; norm_num
  · dsimp only
    have hexp : Real.exp (1 / 10000 : ℝ) ≤ 1 + 1 / 10000 + (1 / 10000) ^ 2 * (5 / 4) := by
      have hb := Real.exp_bound (by norm_num : |(1 / 10000 : ℝ)| ≤ 1) (by norm_num : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have h1 := (abs_sub_le_iff.mp hb).1
      norm_num at h1 ⊢; linarith
    have hu_nn : 0 ≤ Real.exp (1 / 10000 : ℝ) - 1 := by
      linarith [Real.add_one_le_exp (1 / 10000 : ℝ)]
    have hu_ub : Real.exp (1 / 10000 : ℝ) - 1 ≤ 2 / 10000 := by linarith
    have hpow : ((32 / 31 : ℝ) ^ 21) ≤ 2 := by norm_num
    have hv_ub : (Real.exp (1 / 10000 : ℝ) - 1) * (32 / 31) ^ 21 ≤ 4 / 10000 := by nlinarith
    have hv_nn : 0 ≤ (Real.exp (1 / 10000 : ℝ) - 1) * (32 / 31) ^ 21 := by positivity
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · intro m lam g M hM hlam0 hlamM hg0 hpos
    have hsum_le : ∑ i, lam i * g i ≤ M * ∑ i, g i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlamM i) (hg0 i)
    have hsq_le : (∑ i, lam i * g i) ^ 2 ≤ M ^ 2 * (∑ i, g i) ^ 2 := by
      have := pow_le_pow_left₀ hpos.le hsum_le 2
      rwa [mul_pow] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos hM) (sq_pos_of_pos hpos)]
    have hS_nn : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · intro p q hp hq hpq
    refine ⟨hpq, ?_⟩
    simp only [Fin.sum_univ_four] at hp hq hpq ⊢
    simp only [Fin.isValue, show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
      show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
      show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide, ↓reduceIte]
    nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3)]
  · intro w hw
    have hnn : 0 ≤ 1 - 2 * w ^ 2 := by linarith
    by_cases hw0 : w ≤ 0
    · have h1 : √(6 * (1 - 2 * w ^ 2)) ≤ √(13 / 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w])
      linarith
    · push Not at hw0
      have hsq_rt : (√(6 * (1 - 2 * w ^ 2))) ^ 2 = 6 * (1 - 2 * w ^ 2) :=
        Real.sq_sqrt (by linarith)
      have hcross : 2 * w * √(6 * (1 - 2 * w ^ 2)) ≤ 1 / 2 + 11 * w ^ 2 := by
        have h1 : (2 * w * √(6 * (1 - 2 * w ^ 2))) ^ 2 ≤ (1 / 2 + 11 * w ^ 2) ^ 2 := by
          have : (2 * w * √(6 * (1 - 2 * w ^ 2))) ^ 2 = 24 * w ^ 2 * (1 - 2 * w ^ 2) := by
            rw [mul_pow, hsq_rt]; ring
          rw [this]
          nlinarith [sq_nonneg (13 * w ^ 2 - 1 / 2)]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
        exact h2
      have htot : (√(6 * (1 - 2 * w ^ 2)) + w) ^ 2 ≤ 13 / 2 := by
        have : (√(6 * (1 - 2 * w ^ 2)) + w) ^ 2 = 6 * (1 - 2 * w ^ 2) + 2 * w * √(6 * (1 - 2 * w ^ 2)) + w ^ 2 := by
          nlinarith [hsq_rt]
        linarith
      have h3 := Real.sqrt_le_sqrt htot
      rwa [Real.sqrt_sq (by positivity)] at h3
  · dsimp only
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hrt_lt : √(13 / 2 : ℝ) < 2.55 := by
      have h1 : (13 / 2 : ℝ) < (2.55 : ℝ) ^ 2 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hprod_pos : 0 < (3 / (2 * Real.pi) * √(13 / 2)) * (16 * (8 ^ 4 * (4 * Real.pi ^ 2 / 3))) ^ 2 := by
      positivity
    rw [one_div_lt_one_div (by positivity) hprod_pos]
    have hsimpl : (3 / (2 * Real.pi) * √(13 / 2)) * (16 * (8 ^ 4 * (4 * Real.pi ^ 2 / 3))) ^ 2 =
        ((2 : ℝ) ^ 35 / 3) * Real.pi ^ 3 * √(13 / 2) := by
      field_simp [hpi_pos.ne']; ring
    rw [hsimpl]
    have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi_lt hpi_pos.le (by norm_num)
    have hstep : ((2 : ℝ) ^ 35 / 3) * Real.pi ^ 3 * √(13 / 2) <
        ((2 : ℝ) ^ 35 / 3) * (3.15 : ℝ) ^ 3 * 2.55 := by
      have h1 : ((2 : ℝ) ^ 35 / 3) * Real.pi ^ 3 < ((2 : ℝ) ^ 35 / 3) * (3.15 : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left hpi3 (by positivity)
      exact mul_lt_mul'' h1 hrt_lt (by positivity) (by positivity)
    linarith [show ((2 : ℝ) ^ 35 / 3) * (3.15 : ℝ) ^ 3 * 2.55 < 10 ^ 12 by norm_num]
  · intro z t f θ v hz ht hf hθ hv hsum hmax hvf hθf
    have hf1 : 1 ≤ f := (le_max_left 1 (z * t)).trans hmax
    have hfzt : z * t ≤ f := (le_max_right 1 (z * t)).trans hmax
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hz]
      have : θ * 1 ≤ θ * f := mul_le_mul_of_nonneg_left hf1 hθ
      linarith
    · intro hvpos
      rw [le_div_iff₀ (mul_pos hz hvpos)]
      have : v * (z * t) ≤ v * f := mul_le_mul_of_nonneg_left hfzt hv
      linarith
  · intro z t f hz ht hf hmax hvf hθf
    have hf1 : 1 ≤ f := (le_max_left 1 (z * t)).trans hmax
    have hfzt : z * t ≤ f := (le_max_right 1 (z * t)).trans hmax
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ hz]; linarith
  · rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  · intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  · intro τ a q ha ha1 habs
    have h1ma : 0 < 1 - a := sub_pos.mpr ha1
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h1ma]; nlinarith
    · rw [div_le_iff₀ h1ma]; nlinarith

end YMMassGap.WilsonFillingCubesWallsShear
