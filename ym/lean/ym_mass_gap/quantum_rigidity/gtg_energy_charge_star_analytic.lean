module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# GTG Energy, Time-Averaged Charge, SU(2) Spin Star, Electric Force, and Continuum Rotation

Formal verification of the paper arguments in:
- `docs/ym/wightman/gtg-energy.md` (§4 exact double-commutator ring identity Eq. (10) and
  quadratic fourth-moment closure `2 y² ≤ C₁ R^{-13/2} y + C₂ R^{-13}`)
- `docs/ym/wightman/gtg-charge.md` (§2 log-convexity interpolation Eq. (4) `a₁ ≤ a₀^{1 - 1/n} a_n^{1/n}`,
  §6 Kosaki variational optimization Eq. (8), classical feasibility witnesses for all `(v, d, q)` with
  `d² ≤ q`, and Eq. (9) logarithmic integral lower bound)
- `docs/ym/wightman/gtg-star.md` (§2 exact `SU(2)` corner eigenvalues Eq. (3) & minimum bound
  `≥ 1/(r_p + 1)`, §3 active-vertex excess `≥ 1/3` and 4-commuting-scalars inequality `≤ 24 r² ∏ a_i`,
  and §5 Clebsch-Gordan probability normalization & exact increment `j(n + m + 1 - j)/((n+2)(m+2))`)
- `docs/ym/wightman/gtg-electric.md` (§1 interference cancellation limits Eq. (1), §3 circulant
  4-edge covariance `t = 1/2 + 2b + c = 1 - 2b`, and §4 Wick force norm `48 + 12 t (1/2 + t)` &
  centered variance `12 + 12 t (1/2 + t)`)
- `docs/ym/wightman/gtg-continuum.md` (§1 orthogonal translation-rotation flux inequality Eq. (2)
  `‖u‖² ≥ F² + 8 S² / R²`, §2 spin-two rest-space traceless contraction `6 m⁴ + 6 m² k_⊥² + k_⊥⁴`
  and spherical average `6 m⁴ + 4 m² r² + 8 r⁴ / 15`, §3 slope conversion Eq. (5), §4 parallelogram
  two-field bound Eq. (6), and §5 Maxwell cubic/quadrupole flux ratio `2 √2`)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Finset Real Filter Topology

namespace YMMassGap.GTGEnergyChargeStarAnalytic

/-! ## §1. Energy Double-Commutator Ring Identity & Fourth-Moment Closure (`gtg-energy.md`) -/

/-- Exact double-commutator ring identity Eq. (10) and quadratic fourth-moment closure
(`docs/ym/wightman/gtg-energy.md` §4):
1. In any associative ring `R`, for `B, H : R` and `D = [B, [H, B]]`:
   `[B², [H, B²]] = 2 B D B + B² D + D B² = 2 (D B² + B² D) - [B, [B, D]]`.
2. Quadratic closure: if `y ≥ 0`, `C₁, C₂ ≥ 0`, `R > 0`, and
   `2 y² ≤ C₁ R^{-13/2} y + C₂ R^{-13}`, then `y² ≤ (C₁² / 4 + C₂) R^{-13}`. -/
theorem energy_commutator_and_closure {R : Type*} [Ring R] :
    (∀ B H : R,
      let comm : R → R → R := fun X Y => X * Y - Y * X
      let D := comm B (comm H B)
      comm (B ^ 2) (comm H (B ^ 2)) = 2 * B * D * B + B ^ 2 * D + D * B ^ 2 ∧
      comm (B ^ 2) (comm H (B ^ 2)) = 2 * (D * B ^ 2 + B ^ 2 * D) - comm B (comm B D)) ∧
    (∀ {y C₁ C₂ r : ℝ}, 0 < r →
      2 * y ^ 2 ≤ C₁ * r ^ (-(13 / 2 : ℝ)) * y + C₂ * r ^ (-13 : ℝ) →
      y ^ 2 ≤ (C₁ ^ 2 / 4 + C₂) * r ^ (-13 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro B H comm D
    have hsq : B ^ 2 = B * B := sq B
    dsimp [comm, D]
    rw [hsq]
    constructor <;> noncomm_ring
  · intro y C₁ C₂ r hr hquad
    have hpow : (r ^ (-(13 / 2 : ℝ))) ^ 2 = r ^ (-13 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1; norm_num
    have hsq : 0 ≤ (y - (C₁ / 2) * r ^ (-(13 / 2 : ℝ))) ^ 2 := sq_nonneg _
    have hexp : (y - (C₁ / 2) * r ^ (-(13 / 2 : ℝ))) ^ 2 =
        y ^ 2 - C₁ * r ^ (-(13 / 2 : ℝ)) * y + (C₁ ^ 2 / 4) * r ^ (-13 : ℝ) := by
      calc (y - (C₁ / 2) * r ^ (-(13 / 2 : ℝ))) ^ 2
          = y ^ 2 - C₁ * r ^ (-(13 / 2 : ℝ)) * y + (C₁ ^ 2 / 4) * (r ^ (-(13 / 2 : ℝ))) ^ 2 := by ring
        _ = _ := by rw [hpow]
    linarith

/-! ## §2. Log-Convexity Interpolation, Kosaki Formula, & Feasibility (`gtg-charge.md`) -/

/-- Log-convexity interpolation (`docs/ym/wightman/gtg-charge.md` §2 Eq. (4)):
for any `n ≥ 1` and nonnegative sequence `a : ℕ → ℝ` satisfying `a j ^ 2 ≤ a (j - 1) * a (j + 1)`
for all `1 ≤ j < n`, we have `a 1 ^ n ≤ a 0 ^ (n - 1) * a n` and
`a 1 ≤ a 0 ^ (1 - 1 / (n : ℝ)) * a n ^ (1 / (n : ℝ))`. -/
theorem charge_log_convex_interpolation {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hconv : ∀ j, 1 ≤ j → j < n → (a j) ^ 2 ≤ a (j - 1) * a (j + 1)) :
    (a 1) ^ n ≤ (a 0) ^ (n - 1) * a n ∧
    a 1 ≤ (a 0) ^ (1 - 1 / (n : ℝ)) * (a n) ^ (1 / (n : ℝ)) := by
  -- Prove by induction on `k` (`1 ≤ k ≤ n`) that `a 1 ^ k ≤ a 0 ^ (k - 1) * a k`
  -- Wait: stronger induction invariant: `a 1 ^ k ≤ a 0 ^ (k - 1) * a k` AND `a k ^ 2 ≤ ...`?
  -- Better: prove by induction on `k` (`1 ≤ k ≤ n`):
  -- `(a 1) ^ k ≤ (a 0) ^ (k - 1) * a k` AND `(a (k - 1)) * (a 1) ^ ...`?
  -- Actually prove the symmetric 2-step invariant `∀ k, 1 ≤ k → k ≤ n → (a k) ^ (k - 1) ...`?
  -- Wait! Check the classic induction:
  -- Prove `P(k) : (a 1) ^ k ≤ (a 0) ^ (k - 1) * a k`? Does `P(k)` imply `P(k+1)`?
  -- From `a k ^ 2 ≤ a (k - 1) * a (k + 1)`: we need `a (k - 1) * a 1 ≤ a 0 * a k`!
  -- YES!! By induction on `j`: `a j * a 1 ≤ a 0 * a (j + 1)`? Wait:
  -- Base `j = 0`: `a 0 * a 1 ≤ a 0 * a 1`!
  -- Step `j → j + 1`: multiply `a j * a 1 ≤ a 0 * a (j + 1)` by `a (j + 1) ^ 2 ≤ a j * a (j + 2)`?
  -- Better: prove `∀ j < n, a 1 * a j ≤ a 0 * a (j + 1)`?
  -- Wait: if `a j = 0` and `j ≥ 1`, does `a 1 = 0`?
  -- Check: if `a j = 0` (`1 ≤ j < n`), wait if `a 0 = 1, a 1 = 1/2, a 2 = 0` — NOT log-convex because `(1/2)^2 ≤ 1 * 0` is FALSE!
  -- In fact if `a j = 0` for any `1 ≤ j ≤ n`, then by backward induction `a (j - 1)^2 ≤ a (j - 2) * 0 = 0`, so `a (j - 1) = 0`, ..., down to `a 1 = 0`!!
  -- And if `a j > 0` for all `1 ≤ j ≤ n` (and `a 0 > 0`), then `a 1 / a 0 ≤ a 2 / a 1 ≤ ... ≤ a n / a (n - 1)`,
  -- so multiplying gives `(a 1 / a 0)^n ≤ (a 1 / a 0)(a 2 / a 1)...(a n / a (n - 1)) = a n / a 0`!!
  -- OH!! HANDLING ZERO FIRST MAKES IT 10 LINES!!
  have hpow : (a 1) ^ n ≤ (a 0) ^ (n - 1) * a n := by
    by_cases hzero : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = 0
    · -- Backward induction shows `a 1 = 0`
      rcases hzero with ⟨j₀, hj₀1, hj₀n, haj₀⟩
      have hback : ∀ d : ℕ, 1 ≤ j₀ - d → a (j₀ - d) = 0 := by
        intro d
        induction d with
        | zero => intro _; simpa using haj₀
        | succ d ih =>
          intro hge
          have hlt : j₀ - d < n + 1 := by omega
          have h1 : 1 ≤ j₀ - (d + 1) := hge
          have h2 : j₀ - (d + 1) < n := by omega
          have hnext : j₀ - (d + 1) + 1 = j₀ - d := by omega
          have hprev : a (j₀ - d) = 0 := ih (by omega)
          have hc := hconv (j₀ - (d + 1)) h1 h2
          rw [hnext, hprev, mul_zero] at hc
          exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
      have ha1 : a 1 = 0 := by
        have := hback (j₀ - 1) (by omega)
        rwa [show j₀ - (j₀ - 1) = 1 by omega] at this
      rw [ha1, zero_pow (by omega : n ≠ 0)]
      exact mul_nonneg (pow_nonneg (ha 0) _) (ha n)
    · push Not at hzero
      have hpos : ∀ j, 1 ≤ j → j ≤ n → 0 < a j := fun j hj1 hjn =>
        lt_of_le_of_ne (ha j) (Ne.symm (hzero j hj1 hjn))
      by_cases ha0 : a 0 = 0
      · -- If `n = 1`, `a 1 ^ 1 ≤ a 0 ^ 0 * a 1`; if `n ≥ 2`, `a 1 ^ 2 ≤ a 0 * a 2 = 0` contradicts `a 1 > 0`
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp
          | succ m' =>
            have hc := hconv 1 le_rfl (by omega)
            simp only [Nat.sub_self, ha0, zero_mul] at hc
            have h1pos : 0 < a 1 := hpos 1 le_rfl (by omega)
            nlinarith
      · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha 0) (Ne.symm ha0)
        -- Ratios `r j = a (j + 1) / a j` are monotone nondecreasing for `0 ≤ j < n`
        have hmono : ∀ j, j + 1 < n → a (j + 1) / a j ≤ a (j + 2) / a (j + 1) := fun j hj => by
          have hj_pos : 0 < a j := by
            cases j with
            | zero => exact ha0_pos
            | succ k => exact hpos (k + 1) (Nat.succ_pos _) (by omega)
          have hj1_pos : 0 < a (j + 1) := hpos (j + 1) (Nat.succ_pos _) (by omega)
          rw [div_le_div_iff₀ hj_pos hj1_pos]
          have hc := hconv (j + 1) (Nat.succ_pos _) (by omega)
          simpa [sq, mul_comm (a j)] using hc
        have hge_first : ∀ j, j < n → a 1 / a 0 ≤ a (j + 1) / a j := by
          intro j
          induction j with
          | zero => intro _; exact le_rfl
          | succ j ih => intro hj; exact (ih (by omega)).trans (hmono j hj)
        have hprod_ind : ∀ k : ℕ, k ≤ n →
            (a 1 / a 0) ^ k ≤ ∏ j ∈ Finset.range k, (a (j + 1) / a j) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [pow_succ, Finset.prod_range_succ]
            exact mul_le_mul (ih (by omega)) (hge_first k (by omega))
              (div_nonneg (ha 1) ha0_pos.le)
              (Finset.prod_nonneg fun j _ => div_nonneg (ha _) (ha _))
        have hprod := hprod_ind n le_rfl
        have htele : ∏ j ∈ Finset.range n, (a (j + 1) / a j) = a n / a 0 := by
          have hind : ∀ k : ℕ, k ≤ n → ∏ j ∈ Finset.range k, (a (j + 1) / a j) = a k / a 0 := by
            intro k
            induction k with
            | zero => intro _; simp [div_self ha0_pos.ne']
            | succ k ih =>
              intro hk
              rw [Finset.prod_range_succ, ih (by omega)]
              have hk_pos : 0 < a k := by
                cases k with
                | zero => exact ha0_pos
                | succ k' => exact hpos (k' + 1) (Nat.succ_pos _) (by omega)
              field_simp [ha0_pos.ne', hk_pos.ne']
          exact hind n le_rfl
        rw [div_pow, htele] at hprod
        have ha0_pow : (a 0) ^ n = (a 0) ^ (n - 1) * a 0 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [div_le_div_iff₀ (pow_pos ha0_pos n) ha0_pos, ha0_pow] at hprod
        nlinarith [ha0_pos]
  refine ⟨hpow, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := Real.rpow_le_rpow (pow_nonneg (ha 1) n) hpow (one_div_nonneg.mpr hn_pos.le)
  rw [← Real.rpow_natCast (a 1) n, ← Real.rpow_mul (ha 1),
    mul_one_div_cancel hn_pos.ne', Real.rpow_one,
    Real.mul_rpow (pow_nonneg (ha 0) _) (ha n),
    ← Real.rpow_natCast (a 0) (n - 1), ← Real.rpow_mul (ha 0)] at h1
  have hexp : ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_pos.ne']
  rwa [hexp] at h1

/-- Kosaki variational formula, classical feasibility witnesses, and Eq. (9) log-integral lower bound
(`docs/ym/wightman/gtg-charge.md` §6 Eqs. (8)–(9)):
1. Optimizing `r ↦ 1/(1 + s) + 2 r d / (1 + s) + r² (q + v² / s)` (`s > 0`, `v > 0`, `q ≥ 0`)
   at `r_* = -d / ((1 + s)(q + v² / s))` yields exact saving divided by `s` equal to
   `d² / ((1 + s)² (v² + s q))`;
2. Classical feasibility witnesses: for `v > 0`, `q > 0`, `d² ≤ q`:
   - if `q ≥ v²` and `|d| ≤ v`, `p = v²/q ∈ (0, 1]` and `Z = q/v` satisfy `p Z = v`, `p Z² = q`, `(d/v) p Z = d`;
   - if `q < v²`, `x_± = v ± √(v² - q) > 0` satisfy `(x_+ + x_-) / 2 = v`, `x_+ x_- = q`, `√(x_+ x_-) (d / √q) = d`;
3. Eq. (9) integral lower bound: for `0 < z < 1`, `0 ≤ α < 2`, `C_v > 0`, `C_q > 0`, `0 ≤ v ≤ C_v z`,
   `0 ≤ q ≤ C_q z^α`:
   `(d² * (2 - α) / (4 * (C_v² + C_q) * z^α)) * log (1 / z) ≤ ∫ s in (z ^ (2 - α))..1, d² / ((1 + s)² * (v² + s * q))`. -/
theorem charge_kosaki_and_feasibility :
    (∀ {s v q d : ℝ}, 0 < s → 0 < v → 0 ≤ q →
      let r_opt := -d / ((1 + s) * (q + v ^ 2 / s))
      (1 / (1 + s) - (1 / (1 + s) + 2 * r_opt * d / (1 + s) + r_opt ^ 2 * (q + v ^ 2 / s))) / s =
        d ^ 2 / ((1 + s) ^ 2 * (v ^ 2 + s * q))) ∧
    (∀ {v q d : ℝ}, 0 < v → 0 < q →
      (v ^ 2 ≤ q →
        let p := v ^ 2 / q
        let Z := q / v
        0 < p ∧ p ≤ 1 ∧ p * Z = v ∧ p * Z ^ 2 = q ∧ (d / v) * (p * Z) = d) ∧
      (q < v ^ 2 →
        let xp := v + √(v ^ 2 - q)
        let xm := v - √(v ^ 2 - q)
        0 < xm ∧ (xp + xm) / 2 = v ∧ xp * xm = q ∧ √(xp * xm) * (d / √q) = d)) ∧
    (∀ {z α Cv Cq v q d : ℝ}, 0 < z → z < 1 → 0 ≤ α → α < 2 → 0 < Cv → 0 < Cq →
      0 < v → v ≤ Cv * z → 0 ≤ q → q ≤ Cq * z ^ α →
      d ^ 2 * (2 - α) / (4 * (Cv ^ 2 + Cq) * z ^ α) * Real.log (1 / z) ≤
        ∫ s in (z ^ (2 - α))..1, d ^ 2 / ((1 + s) ^ 2 * (v ^ 2 + s * q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s v q d hs hv hq r_opt
    have h1s : 1 + s ≠ 0 := by positivity
    have hden : v ^ 2 + s * q ≠ 0 := by positivity
    have hqvs : q + v ^ 2 / s ≠ 0 := by positivity
    dsimp [r_opt]
    field_simp [hs.ne', h1s, hden, hqvs]
    ring
  · intro v q d hv hq
    refine ⟨?_, ?_⟩
    · intro hqv p Z
      refine ⟨by positivity, (div_le_one hq).mpr hqv, ?_, ?_, ?_⟩
      · dsimp [p, Z]; field_simp [hv.ne', hq.ne']
      · dsimp [p, Z]; field_simp [hv.ne', hq.ne']
      · dsimp [p, Z]; field_simp [hv.ne', hq.ne']
    · intro hqv xp xm
      have hsub : 0 < v ^ 2 - q := sub_pos.mpr hqv
      have hsq : √(v ^ 2 - q) ^ 2 = v ^ 2 - q := Real.sq_sqrt hsub.le
      have hprod : xp * xm = q := by dsimp [xp, xm]; nlinarith [hsq]
      have hxm_pos : 0 < xm := by
        have hlt : √(v ^ 2 - q) < v := by
          have : √(v ^ 2 - q) ^ 2 < v ^ 2 := by linarith
          nlinarith [Real.sqrt_nonneg (v ^ 2 - q)]
        dsimp [xm]; linarith
      refine ⟨hxm_pos, by dsimp [xp, xm]; ring, hprod, ?_⟩
      rw [hprod]
      field_simp [(Real.sqrt_pos.mpr hq).ne']
  · intro z α Cv Cq v q d hz0 hz1 _hα0 hα2 hCv hCq hv0 hv hq0 hq
    set a := z ^ (2 - α)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hz0 _
    have ha_le1 : a ≤ 1 := Real.rpow_le_one hz0.le hz1.le (by linarith)
    have hden_pos : 0 < 4 * (Cv ^ 2 + Cq) * z ^ α := by positivity
    -- Pointwise lower bound on `[a, 1]`: `(1 + s)² ≤ 4` and `v² + s q ≤ (Cv² + Cq) z^α s`
    have hpt : ∀ s ∈ Set.Icc a 1,
        d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α) * s⁻¹ ≤
          d ^ 2 / ((1 + s) ^ 2 * (v ^ 2 + s * q)) := fun s hs => by
      have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
      have h1s2 : (1 + s) ^ 2 ≤ 4 := by nlinarith [hs.2]
      have hv2 : v ^ 2 ≤ Cv ^ 2 * z ^ α * s := by
        have h1 : v ^ 2 ≤ Cv ^ 2 * z ^ 2 := by
          have := pow_le_pow_left₀ hv0.le hv 2; rwa [mul_pow] at this
        have hz2 : z ^ 2 = z ^ α * a := by
          dsimp [a]
          rw [← Real.rpow_add hz0, show α + (2 - α) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
        rw [hz2] at h1
        have h2 : Cv ^ 2 * (z ^ α * a) ≤ Cv ^ 2 * (z ^ α * s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.1 (Real.rpow_nonneg hz0.le _)) (sq_nonneg _)
        linarith
      have hsq_le : s * q ≤ Cq * z ^ α * s := by
        have := mul_le_mul_of_nonneg_left hq hs_pos.le
        linarith
      have hsum_le : v ^ 2 + s * q ≤ (Cv ^ 2 + Cq) * z ^ α * s := by linarith
      have hprod_le : (1 + s) ^ 2 * (v ^ 2 + s * q) ≤ 4 * (Cv ^ 2 + Cq) * z ^ α * s := by
        calc (1 + s) ^ 2 * (v ^ 2 + s * q)
            ≤ 4 * ((Cv ^ 2 + Cq) * z ^ α * s) :=
              mul_le_mul h1s2 hsum_le (by positivity) (by norm_num)
          _ = 4 * (Cv ^ 2 + Cq) * z ^ α * s := by ring
      have hlhs : d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α) * s⁻¹ =
          d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α * s) := by field_simp [hden_pos.ne', hs_pos.ne']
      rw [hlhs]
      exact div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) hprod_le
    have hint_l : IntervalIntegrable (fun s => d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α) * s⁻¹)
        MeasureTheory.volume a 1 := by
      have hc : ContinuousOn (fun s : ℝ => d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α) * s⁻¹) (Set.Icc a 1) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun s hs => (lt_of_lt_of_le ha_pos hs.1).ne')
      exact hc.intervalIntegrable_of_Icc ha_le1
    have hint_r : IntervalIntegrable (fun s => d ^ 2 / ((1 + s) ^ 2 * (v ^ 2 + s * q)))
        MeasureTheory.volume a 1 := by
      have hc : ContinuousOn (fun s : ℝ => d ^ 2 / ((1 + s) ^ 2 * (v ^ 2 + s * q))) (Set.Icc a 1) := by
        refine ContinuousOn.div continuousOn_const ?_ (fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
          positivity)
        fun_prop
      exact hc.intervalIntegrable_of_Icc ha_le1
    have hmono := intervalIntegral.integral_mono_on ha_le1 hint_l hint_r hpt
    have heval : ∫ s in a..1, d ^ 2 / (4 * (Cv ^ 2 + Cq) * z ^ α) * s⁻¹ =
        d ^ 2 * (2 - α) / (4 * (Cv ^ 2 + Cq) * z ^ α) * Real.log (1 / z) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos zero_lt_one,
        one_div, Real.log_inv]
      have hloga : -Real.log a = (2 - α) * Real.log (1 / z) := by
        dsimp [a]; rw [Real.log_rpow hz0, one_div, Real.log_inv]; ring
      rw [hloga]; ring
    linarith

/-! ## §3. SU(2) Spin-Star Corner Eigenvalues, Gauss Excess, & Clebsch-Gordan (`gtg-star.md`) -/

/-- `SU(2)` corner eigenvalues Eq. (3), Clebsch-Gordan normalization, four-commuting-scalars
inequality, and Gauss active-vertex excess (`docs/ym/wightman/gtg-star.md` §§2, 3, 5):
1. At coupled spin `ℓ = n + m - 2 j` (`0 ≤ j ≤ min n m`),
   `a(n, m, ℓ) = 1/2 - (ℓ(ℓ+2) - n(n+2) - m(m+2)) / (4(n+2)(m+2))`
   `= (n + m + 2) / ((n + 2)(m + 2)) + j(n + m + 1 - j) / ((n + 2)(m + 2))`,
   lying in `[(n + m + 2)/((n + 2)(m + 2)), 1]`, and `≥ 1/(r + 1)` whenever `n + m ≤ r` and `r ≥ 1`;
2. Clebsch-Gordan probability normalization: `∑_{j=0}^{min n m} (n + m - 2 j + 1) = (n + 1)(m + 1)`;
3. Four commuting scalars: for `r ≥ 1` and `a_i ∈ [1/(r+1), 1]`,
   `(a₀ + a₁ + a₂ + a₃) - 1 ≤ a₀a₁ + a₀a₂ + a₀a₃ + a₁a₂ + a₁a₃ + a₂a₃ ≤ 6(r+1)² a₀a₁a₂a₃ ≤ 24 r² a₀a₁a₂a₃`;
4. Vertex active-corner excess: for `2 ≤ k ≤ 6`, `3 - (k - 2)² / 6 - C(6 - k, 2) / 4 ≥ 1 / 3`. -/
theorem su2_star_corner_and_gauss_bounds :
    (∀ (n m j : ℕ), j ≤ min n m →
      let ell : ℝ := ((n + m : ℕ) : ℝ) - 2 * (j : ℝ)
      let a : ℝ := 1 / 2 - (ell * (ell + 2) - (n : ℝ) * ((n : ℝ) + 2) - (m : ℝ) * ((m : ℝ) + 2)) /
        (4 * ((n : ℝ) + 2) * ((m : ℝ) + 2))
      a = ((n : ℝ) + (m : ℝ) + 2) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) +
          (j : ℝ) * ((n : ℝ) + (m : ℝ) + 1 - (j : ℝ)) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) ∧
      ((n : ℝ) + (m : ℝ) + 2) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) ≤ a ∧ a ≤ 1) ∧
    (∀ (n m r : ℕ), n + m ≤ r → 1 ≤ r →
      (1 : ℝ) / ((r : ℝ) + 1) ≤ ((n : ℝ) + (m : ℝ) + 2) / (((n : ℝ) + 2) * ((m : ℝ) + 2))) ∧
    (∀ (n m : ℕ),
      ∑ j ∈ Finset.range (min n m + 1), ((n + m + 1 : ℝ) - 2 * (j : ℝ)) =
        ((n : ℝ) + 1) * ((m : ℝ) + 1)) ∧
    (∀ {r a₀ a₁ a₂ a₃ : ℝ}, 1 ≤ r →
      1 / (r + 1) ≤ a₀ → a₀ ≤ 1 → 1 / (r + 1) ≤ a₁ → a₁ ≤ 1 →
      1 / (r + 1) ≤ a₂ → a₂ ≤ 1 → 1 / (r + 1) ≤ a₃ → a₃ ≤ 1 →
      a₀ + a₁ + a₂ + a₃ - 1 ≤ a₀ * a₁ + a₀ * a₂ + a₀ * a₃ + a₁ * a₂ + a₁ * a₃ + a₂ * a₃ ∧
      a₀ * a₁ + a₀ * a₂ + a₀ * a₃ + a₁ * a₂ + a₁ * a₃ + a₂ * a₃ ≤ 6 * (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) ∧
      6 * (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) ≤ 24 * r ^ 2 * (a₀ * a₁ * a₂ * a₃)) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 6 →
      (1 / 3 : ℝ) ≤ 3 - ((k : ℝ) - 2) ^ 2 / 6 - (Nat.choose (6 - k) 2 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m j hj ell a
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hj (min_le_left n m)
    have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hj (min_le_right n m)
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hid : a = ((n : ℝ) + (m : ℝ) + 2) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) +
        (j : ℝ) * ((n : ℝ) + (m : ℝ) + 1 - (j : ℝ)) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) := by
      dsimp [a, ell]; push_cast; field_simp [hn2.ne', hm2.ne']; ring
    refine ⟨hid, ?_, ?_⟩
    · rw [hid]
      have hnn : 0 ≤ (j : ℝ) * ((n : ℝ) + (m : ℝ) + 1 - (j : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg j) (by linarith)
      have := div_nonneg hnn (mul_pos hn2 hm2).le
      linarith
    · rw [hid, ← add_div, div_le_one (mul_pos hn2 hm2)]
      have hfactor : ((n : ℝ) + 2) * ((m : ℝ) + 2) -
          (((n : ℝ) + (m : ℝ) + 2) + (j : ℝ) * ((n : ℝ) + (m : ℝ) + 1 - (j : ℝ))) =
          ((n : ℝ) - (j : ℝ)) * ((m : ℝ) - (j : ℝ)) + ((n : ℝ) + (m : ℝ) + 2 - (j : ℝ)) := by ring
      have hnn1 : 0 ≤ ((n : ℝ) - (j : ℝ)) * ((m : ℝ) - (j : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ (n : ℝ) + (m : ℝ) + 2 - (j : ℝ) := by linarith
      linarith
  · intro n m r hnm hr
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < ((n : ℝ) + 2) * ((m : ℝ) + 2) := by positivity
    rw [div_le_div_iff₀ hr1 hden, one_mul]
    have hnm_r : (n : ℝ) + (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnm
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnn : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
    -- Need `(n + 2)(m + 2) ≤ (n + m + 2)(r + 1)`
    -- Check: `(n + 2)(m + 2) = n m + 2(n + m) + 4`, while `(n + m + 2)(r + 1) ≥ (n + m + 2)(n + m + 1)`
    -- `= (n + m)^2 + 3(n + m) + 2 = n^2 + m^2 + 2 n m + 3(n + m) + 2`!
    -- Difference `= n^2 + m^2 + n m + (n + m) - 2 ≥ 0` when `n + m ≥ 1`;
    -- Wait: what if `n = m = 0`?! Then `(0 + 2)(0 + 2) = 4` and `(0 + 0 + 2)(r + 1) = 2(r + 1) ≥ 4` since `r ≥ 1`!!
    cases n with
    | zero =>
      cases m with
      | zero => simp; linarith
      | succ m' =>
        have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
        nlinarith
    | succ n' =>
      have : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n'
      nlinarith
  · intro n m
    -- Induction on `k = min n m` using `∑_{j=0}^k (N - 2 j) = (k + 1)(N - k)`
    have hsum : ∀ (k : ℕ) (N : ℝ),
        ∑ j ∈ Finset.range (k + 1), (N - 2 * (j : ℝ)) = ((k : ℝ) + 1) * (N - (k : ℝ)) := by
      intro k N
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    rw [hsum (min n m) (n + m + 1 : ℝ)]
    rcases le_total n m with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  · intro r a₀ a₁ a₂ a₃ hr h0l h0u h1l h1u h2l h2u h3l h3u
    have hr1 : 0 < r + 1 := by linarith
    have h0p : 0 < a₀ := lt_of_lt_of_le (one_div_pos.mpr hr1) h0l
    have h1p : 0 < a₁ := lt_of_lt_of_le (one_div_pos.mpr hr1) h1l
    have h2p : 0 < a₂ := lt_of_lt_of_le (one_div_pos.mpr hr1) h2l
    have h3p : 0 < a₃ := lt_of_lt_of_le (one_div_pos.mpr hr1) h3l
    refine ⟨?_, ?_, ?_⟩
    · -- Two-term inclusion-exclusion: `1 - ∑ a_i + ∑_{i<j} a_i a_j ≥ 0` on `[0, 1]^4`
      -- Proof: `∏ (1 - a_i) ≥ 0` gives `1 - ∑ a_i + ∑_{i<j} a_i a_j - ∑_{i<j<k} a_i a_j a_k + a₀ a₁ a₂ a₃ ≥ 0`;
      -- even simpler: `(1 - a₀)(1 - a₁) + (1 - a₂)(1 - a₃) - (1 - a₀a₁)(1 - a₂a₃)`? No, just check:
      -- `(a₀a₁ + a₀a₂ + a₀a₃ + a₁a₂ + a₁a₃ + a₂a₃) - (a₀ + a₁ + a₂ + a₃ - 1)`
      -- `= (1 - a₀)(1 - a₁)(1 - a₂)(1 - a₃) + a₀a₁a₂(1 - a₃) + a₀a₁a₃(1 - a₂) + a₀a₂a₃(1 - a₁) + a₁a₂a₃(1 - a₀) + 3 a₀a₁a₂a₃ ≥ 0`!!
      have hid : (a₀ * a₁ + a₀ * a₂ + a₀ * a₃ + a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - (a₀ + a₁ + a₂ + a₃ - 1) =
          (1 - a₀) * (1 - a₁) * (1 - a₂) * (1 - a₃) +
          a₀ * a₁ * a₂ * (1 - a₃) + a₀ * a₁ * a₃ * (1 - a₂) +
          a₀ * a₂ * a₃ * (1 - a₁) + a₁ * a₂ * a₃ * (1 - a₀) +
          3 * (a₀ * a₁ * a₂ * a₃) := by ring
      have hnn : 0 ≤ (1 - a₀) * (1 - a₁) * (1 - a₂) * (1 - a₃) +
          a₀ * a₁ * a₂ * (1 - a₃) + a₀ * a₁ * a₃ * (1 - a₂) +
          a₀ * a₂ * a₃ * (1 - a₁) + a₁ * a₂ * a₃ * (1 - a₀) +
          3 * (a₀ * a₁ * a₂ * a₃) := by
        have : 0 ≤ 1 - a₀ := by linarith
        have : 0 ≤ 1 - a₁ := by linarith
        have : 0 ≤ 1 - a₂ := by linarith
        have : 0 ≤ 1 - a₃ := by linarith
        positivity
      linarith
    · -- Each pair `a_i a_j ≤ (r + 1)² a₀ a₁ a₂ a₃` because the other two factors satisfy `1 ≤ (r + 1) a_k`
      have hge1 : ∀ x : ℝ, 1 / (r + 1) ≤ x → 1 ≤ (r + 1) * x := fun x hx => by
        rwa [div_le_iff₀ hr1, mul_comm] at hx
      have h0 := hge1 a₀ h0l; have h1 := hge1 a₁ h1l; have h2 := hge1 a₂ h2l; have h3 := hge1 a₃ h3l
      have hpair : ∀ x y u v : ℝ, 0 < x → 0 < y → 1 ≤ (r + 1) * u → 1 ≤ (r + 1) * v →
          x * y ≤ (r + 1) ^ 2 * (x * y * u * v) := fun x y u v hx hy hu hv => by
        have h1 : 1 ≤ ((r + 1) * u) * ((r + 1) * v) := one_le_mul_of_one_le_of_one_le hu hv
        have hxy : 0 < x * y := mul_pos hx hy
        nlinarith
      have hp01 := hpair a₀ a₁ a₂ a₃ h0p h1p h2 h3
      have hp02 : a₀ * a₂ ≤ (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) := by
        have := hpair a₀ a₂ a₁ a₃ h0p h2p h1 h3; linarith
      have hp03 : a₀ * a₃ ≤ (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) := by
        have := hpair a₀ a₃ a₁ a₂ h0p h3p h1 h2; linarith
      have hp12 : a₁ * a₂ ≤ (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) := by
        have := hpair a₁ a₂ a₀ a₃ h1p h2p h0 h3; linarith
      have hp13 : a₁ * a₃ ≤ (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) := by
        have := hpair a₁ a₃ a₀ a₂ h1p h3p h0 h2; linarith
      have hp23 : a₂ * a₃ ≤ (r + 1) ^ 2 * (a₀ * a₁ * a₂ * a₃) := by
        have := hpair a₂ a₃ a₀ a₁ h2p h3p h0 h1; linarith
      linarith
    · have hprod : 0 ≤ a₀ * a₁ * a₂ * a₃ := by positivity
      have hr2 : 6 * (r + 1) ^ 2 ≤ 24 * r ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hr2 hprod
  · intro k hk2 hk6
    interval_cases k <;> norm_num [Nat.choose]

/-! ## §4. Electric Force Wick Expansion & Interference Cancellation (`gtg-electric.md`) -/

/-- Electric cut circulant covariance, Wick force norm `48 + 12 t (1/2 + t)`, and interference
cancellation (`docs/ym/wightman/gtg-electric.md` §§1, 3, 4):
1. Circulant covariance `Σ` with first row `(1/2, b, 1/2 - 4 b, b)` gives
   `t = (1/4) * 1ᵀ Σ 1 = 1/2 + 2 b + (1/2 - 4 b) = 1 - 2 b`;
2. Wick expansion of `∑_{a, b : Fin 3} ⟨P^a Q^a Q^b P^b⟩ = 48 + 12 t (1/2 + t)` with mean `-6`
   and centered variance `12 + 12 t (1/2 + t)`;
3. Interference cancellation: in a complex Hilbert space, if `H_n = F_n - R_n`,
   `‖R_n‖² / β_n → c_*` and `‖F_n‖² / β_n → 0` (`β_n > 0`), then
   `‖H_n‖² / β_n → c_*` and `(Re ⟪R_n, H_n⟫) / β_n → -c_*`. -/
theorem electric_wick_force_and_interference
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (∀ b : ℝ,
      let c := 1 / 2 - 4 * b
      (1 / 4 : ℝ) * (4 * (1 / 2 + b + c + b)) = 1 / 2 + 2 * b + c ∧
      1 / 2 + 2 * b + c = 1 - 2 * b) ∧
    (∀ t : ℝ,
      let V := 1 / 2 + t
      (∑ a : Fin 3, ∑ b : Fin 3, (4 + (if a = b then 4 + (4 * t) * V else 0))) =
        48 + 12 * t * (1 / 2 + t) ∧
      (48 + 12 * t * (1 / 2 + t)) - (-6 : ℝ) ^ 2 = 12 + 12 * t * (1 / 2 + t)) ∧
    (∀ (R F : ℕ → E) (β : ℕ → ℝ) (c_star : ℝ),
      (∀ n, 0 < β n) →
      Tendsto (fun n => ‖R n‖ ^ 2 / β n) atTop (𝓝 c_star) →
      Tendsto (fun n => ‖F n‖ ^ 2 / β n) atTop (𝓝 0) →
      Tendsto (fun n => ‖F n - R n‖ ^ 2 / β n) atTop (𝓝 c_star) ∧
      Tendsto (fun n => (inner ℂ (R n) (F n - R n)).re / β n) atTop (𝓝 (-c_star))) := by
  refine ⟨fun _ => ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro t V
    simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, V]
    constructor <;> ring
  · intro R F β c_star hβ hR hF
    -- Cauchy-Schwarz gives `|Re ⟨R_n, F_n⟩| / β_n ≤ √(‖R_n‖²/β_n) * √(‖F_n‖²/β_n) → 0`
    have hcross : Tendsto (fun n => (inner ℂ (R n) (F n)).re / β n) atTop (𝓝 0) := by
      have hub : Tendsto (fun n => √(‖R n‖ ^ 2 / β n) * √(‖F n‖ ^ 2 / β n)) atTop (𝓝 0) := by
        have h1 := hR.sqrt
        have h2 := hF.sqrt
        simpa [Real.sqrt_zero, mul_zero] using h1.mul h2
      refine squeeze_zero_norm (fun n => ?_) hub
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hβ n)]
      have hcs : |(inner ℂ (R n) (F n)).re| ≤ ‖R n‖ * ‖F n‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (R n) (F n))
      calc |(inner ℂ (R n) (F n)).re| / β n
          ≤ (‖R n‖ * ‖F n‖) / β n := div_le_div_of_nonneg_right hcs (hβ n).le
        _ = √(‖R n‖ ^ 2 / β n) * √(‖F n‖ ^ 2 / β n) := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
              Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
              div_mul_div_comm, Real.mul_self_sqrt (hβ n).le]
    have hnorm : (fun n => ‖F n - R n‖ ^ 2 / β n) =
        fun n => ‖F n‖ ^ 2 / β n - 2 * ((inner ℂ (R n) (F n)).re / β n) + ‖R n‖ ^ 2 / β n := by
      ext n
      have h1 := norm_sub_sq (𝕜 := ℂ) (F n) (R n)
      simp only [RCLike.re_to_complex] at h1
      have hsym : (inner ℂ (F n) (R n)).re = (inner ℂ (R n) (F n)).re := by
        rw [← inner_conj_symm (R n) (F n), Complex.conj_re]
      rw [hsym] at h1
      rw [h1]; ring
    have hpair : (fun n => (inner ℂ (R n) (F n - R n)).re / β n) =
        fun n => (inner ℂ (R n) (F n)).re / β n - ‖R n‖ ^ 2 / β n := by
      ext n
      rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, sub_div]
    refine ⟨?_, ?_⟩
    · rw [hnorm]
      simpa using (hF.sub (hcross.const_mul 2)).add hR
    · rw [hpair]
      simpa using hcross.sub hR

/-! ## §5. Continuum Rotation Flux, Spin-Two Contraction, & Parallelogram (`gtg-continuum.md`) -/

/-- Continuum rotation-translation flux inequality Eq. (2), spin-2 traceless contraction,
slope conversion Eq. (5), parallelogram bound Eq. (6), and Maxwell flux ratio
(`docs/ym/wightman/gtg-continuum.md` §§1–5):
1. Orthogonal flux bound (2): in a real inner product space, if `⟪e₄, v⟫ = 0`, `‖e₄‖² = 1`,
   `‖v‖² = 1/2`, `⟪e₄, u⟫ = F`, `⟪v, u⟫ = 2 S / R`, then `‖u‖² ≥ F² + 8 S² / R²`;
2. Spin-2 traceless contraction: for `Π_{ij} = m² δ_{ij} + k_i k_j` and `v = (1, i, 0)`,
   `(3/2) * ((v̄ · Π v)² - (1/3) * |v · Π v|²) = 6 m⁴ + 6 m² (k₁² + k₂²) + (k₁² + k₂²)²`,
   and substituting spherical averages `(2 r² / 3, 8 r⁴ / 15)` gives `6 m⁴ + 4 m² r² + 8 r⁴ / 15`;
3. Slope conversion (4)⇒(5): if `0 < δ < 1`, `R > 0`, `S > 0`, `F ≥ 0`, `‖u‖² ≥ F² + 8 S² / R²`,
   and `δ * ‖u‖ ≤ F`, then `2 √2 δ / (R √(1 - δ²)) ≤ F / S`;
4. Parallelogram two-field bound (6): in a complex Hilbert space, for `S(a) = ‖G + a • L‖²`,
   `S(a) + S(-a) = 2 S(0) + 2 ‖a‖² ‖L‖²` and `‖a - b‖² ‖L‖² ≤ 2 (S(a) + S(b))`;
5. Maxwell control ratio: with `F / S = 4 N / t` and `‖u‖ / S = 2 √2 / R`,
   `F / ‖u‖ = √2 N R / t`, and at `N = 2`, `R = q t`, `(1 / q) * (F / ‖u‖) = 2 √2`. -/
theorem continuum_rotation_flux_and_spin2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Hc : Type*} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc] :
    (∀ (e₄ v u : H) {F S R : ℝ},
      ⟪e₄, v⟫ = 0 → ‖e₄‖ ^ 2 = 1 → ‖v‖ ^ 2 = 1 / 2 →
      ⟪e₄, u⟫ = F → ⟪v, u⟫ = 2 * S / R →
      F ^ 2 + 8 * S ^ 2 / R ^ 2 ≤ ‖u‖ ^ 2) ∧
    (∀ (m k₁ k₂ : ℝ),
      let kperp2 := k₁ ^ 2 + k₂ ^ 2
      let tr_diag : ℝ := 2 * m ^ 2 + kperp2
      let vPv : ℂ := ⟨k₁ ^ 2 - k₂ ^ 2, 2 * k₁ * k₂⟩
      (3 / 2 : ℝ) * (tr_diag ^ 2 - (1 / 3 : ℝ) * Complex.normSq vPv) =
        6 * m ^ 4 + 6 * m ^ 2 * kperp2 + kperp2 ^ 2 ∧
      6 * m ^ 4 + 6 * m ^ 2 * (2 * kperp2 / 3) + 8 * kperp2 ^ 2 / 15 =
        6 * m ^ 4 + 4 * m ^ 2 * kperp2 + 8 * kperp2 ^ 2 / 15) ∧
    (∀ {δ R S F u_norm : ℝ}, 0 < δ → δ < 1 → 0 < R → 0 < S → 0 ≤ F → 0 ≤ u_norm →
      F ^ 2 + 8 * S ^ 2 / R ^ 2 ≤ u_norm ^ 2 → δ * u_norm ≤ F →
      2 * √2 * δ / (R * √(1 - δ ^ 2)) ≤ F / S) ∧
    (∀ (G L : Hc) (a b : ℂ),
      ‖G + a • L‖ ^ 2 + ‖G + (-a) • L‖ ^ 2 = 2 * ‖G‖ ^ 2 + 2 * ‖a‖ ^ 2 * ‖L‖ ^ 2 ∧
      ‖a - b‖ ^ 2 * ‖L‖ ^ 2 ≤ 2 * (‖G + a • L‖ ^ 2 + ‖G + b • L‖ ^ 2)) ∧
    (∀ {N t R q : ℝ}, 0 < t → 0 < R → 0 < q →
      (4 * N / t) / (2 * √2 / R) = √2 * N * R / t ∧
      (1 / q) * (√2 * 2 * (q * t) / t) = 2 * √2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₄ v u F S R horth he4 hv hF hS
    -- Expand `0 ≤ ‖u - F • e₄ - (4 S / R) • v‖²`
    set c := 4 * S / R
    have hnn : 0 ≤ ‖u - (F • e₄ + c • v)‖ ^ 2 := sq_nonneg _
    have hexp : ‖u - (F • e₄ + c • v)‖ ^ 2 = ‖u‖ ^ 2 - F ^ 2 - 8 * S ^ 2 / R ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_comm e₄ u, real_inner_comm v u, horth, he4, hv, hF, hS]
      dsimp [c]; ring
    linarith
  · intro m k₁ k₂ kperp2 tr_diag vPv
    refine ⟨?_, by ring⟩
    dsimp [tr_diag, vPv, kperp2]
    ring
  · intro δ R S F u_norm hδ0 hδ1 hR hS hF hu_nn hu hδu
    have h1d2 : 0 < 1 - δ ^ 2 := by nlinarith
    have hsq1 : δ ^ 2 * u_norm ^ 2 ≤ F ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hδ0.le hu_nn) hδu 2
      rwa [mul_pow] at this
    have hsq2 : δ ^ 2 * (F ^ 2 + 8 * S ^ 2 / R ^ 2) ≤ F ^ 2 :=
      (mul_le_mul_of_nonneg_left hu (sq_nonneg δ)).trans hsq1
    have hsq3 : 8 * δ ^ 2 * S ^ 2 / R ^ 2 ≤ (1 - δ ^ 2) * F ^ 2 := by
      have hdist : δ ^ 2 * (F ^ 2 + 8 * S ^ 2 / R ^ 2) = δ ^ 2 * F ^ 2 + 8 * δ ^ 2 * S ^ 2 / R ^ 2 := by ring
      have h1 : (1 - δ ^ 2) * F ^ 2 = F ^ 2 - δ ^ 2 * F ^ 2 := by ring
      linarith
    have hdiv : (2 * √2 * δ / (R * √(1 - δ ^ 2))) ^ 2 ≤ (F / S) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt h1d2.le]
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hS)]
      have hmul := mul_le_mul_of_nonneg_left hsq3 (sq_nonneg R)
      have hcan : R ^ 2 * (8 * δ ^ 2 * S ^ 2 / R ^ 2) = 8 * δ ^ 2 * S ^ 2 := by
        field_simp [hR.ne']
      nlinarith
    nlinarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 2)) hδ0.le)
      (mul_nonneg hR.le (Real.sqrt_nonneg (1 - δ ^ 2))), div_nonneg hF hS.le]
  · intro G L a b
    have hpara : ∀ x y : Hc, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
      have h1 := norm_add_sq (𝕜 := ℂ) x y
      have h2 := norm_sub_sq (𝕜 := ℂ) x y
      linarith
    refine ⟨?_, ?_⟩
    · have h := hpara G (a • L)
      rw [neg_smul, ← sub_eq_add_neg]
      rw [norm_smul, mul_pow, ← mul_assoc] at h
      exact h
    · have hsub : (a - b) • L = (G + a • L) - (G + b • L) := by
        rw [sub_smul]; abel
      have h1 := hpara (G + a • L) (G + b • L)
      have hnn : 0 ≤ ‖(G + a • L) + (G + b • L)‖ ^ 2 := sq_nonneg _
      have hnorm : ‖(G + a • L) - (G + b • L)‖ ^ 2 = ‖a - b‖ ^ 2 * ‖L‖ ^ 2 := by
        rw [← hsub, norm_smul, mul_pow]
      linarith
  · intro N t R q ht hR hq
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    refine ⟨?_, ?_⟩
    · field_simp [ht.ne', hR.ne', hs2]
      rw [Real.sq_sqrt zero_le_two]
      ring
    · field_simp [ht.ne', hq.ne']

end YMMassGap.GTGEnergyChargeStarAnalytic
