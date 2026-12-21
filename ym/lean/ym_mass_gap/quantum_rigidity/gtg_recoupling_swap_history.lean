import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic GTG Identities & Inequalities: Center Recoupling, Two-Copy Swap,
# All-Time Center Codes, Smoothed History, Smoothed Stress, and Window Resampling

Formalizes the paper-level analytic estimates across the final six Wightman GTG notes:
- `docs/ym/wightman/gtg-recoupling.md`: parity-block defect Parseval bound Eq. (1), closed-cube
  ten-face Cauchy bound `∑ s_p ≥ 1/5` (§3), SU(2) & SU(d) (`d ≥ 3`) physical tuning exponent
  inequalities (§§1, 8), orthogonal compression defect bound `1 - P ≤ 2 δ + (1 - x / (1 - δ)²)` (§5),
  and randomized `b`-bin partition expectation (§6);
- `docs/ym/wightman/gtg-swap.md`: local split probability bound `min 1 (w'/w) ≤ √(w'/w)` (§2),
  winding-cycle tail geometric bound Eq. (6) (§3), and 2D decoupled sheet purity defect bound (§4);
- `docs/ym/wightman/gtg-time-code.md`: SU(d) center face mean cost `1 - |1 + ζ|/2 ≥ 1 - cos(π/d)`
  Eq. (1), homogeneous transfer log-purity envelope `≤ 8 T F₁` Eq. (4), Hilbert-Schmidt unit-vector
  perturbation `≤ 2 δ` (§3), and SU(2) subextensive check exponents;
- `docs/ym/wightman/gtg-smoothed-history.md`: geometric patch-radius growth sum Eq. (11) (§5),
  color variance constants `(12 v₀², 144 v₀⁴)` Eq. (10), and dyadic lower comparison Eq. (15) (§7);
- `docs/ym/wightman/gtg-smoothed-stress.md`: log-convex reflected-square ratio bound
  `B(j - q_*) ≤ max 1 (B(0) / B(D_N)) B(j)` (§5) and multi-vector stress overlap Cauchy bound Eq. (7);
- `docs/ym/wightman/gtg-window-resampling.md`: positive-definite Gaussian increment form (§2),
  relative error absorption (§4), and Hermite-degree contraction inequalities Eq. (6) (§5).
-/

namespace YMMassGap.GTGRecouplingSwapHistory

open Filter Topology BigOperators

/-! ## §1. Center Parity Recoupling & Compression Defect (`gtg-recoupling.md`) -/

/-- Center recoupling Parseval defect, closed-cube Cauchy, SU(d) tuning exponents, compression
defect, and randomized bin expectation (`docs/ym/wightman/gtg-recoupling.md` §§1, 3–6, 8):
1. Parity-block defect Eq. (1): if `1 ≤ S_r ≤ 1 + ε`, `P ≤ S_R ≤ (1 + ε) P`, `0 ≤ P ≤ 1`,
   then `|(1 - P) - (S_r - S_R) / S_r| ≤ ε`;
2. Closed-cube ten-face Cauchy (§3): `2 ≤ ∑_{i : Fin 10} √(2 s_i)` (`s_i ≥ 0`) implies `1/5 ≤ ∑ s_i`;
3. Tuning exponents (§§1, 8):
   - SU(2): `8 · 11 / (3 π²) < 3 < 8.2 · 11 / (3 π²)`;
   - SU(d) (`d ≥ 3`): `3 < 8 · (11 d² / (12 π²)) · (1 - cos(π / d))`;
4. Orthogonal compression defect (§5): for `0 ≤ δ < 1`, `0 ≤ x ≤ P`, `x ≤ (1 - δ)²`,
   `1 - P ≤ 2 δ + (1 - x / (1 - δ)²)`;
5. Randomized `b`-bin partition expectation (§6):
   for `b > 0` and `∑ p_i = 1`, `b · (1/b · ∑ p_i² + 1/b² · ((∑ p_i)² - ∑ p_i²)) = 1 + (b - 1) ∑ p_i²`. -/
theorem recoupling_center_defect_and_truncation {ι : Type*} [Fintype ι] :
    (∀ {S_r S_R P ε : ℝ}, 0 ≤ ε → 0 ≤ P → P ≤ 1 →
      1 ≤ S_r → S_r ≤ 1 + ε → P ≤ S_R → S_R ≤ (1 + ε) * P →
      |(1 - P) - (S_r - S_R) / S_r| ≤ ε) ∧
    (∀ (s : Fin 10 → ℝ), (∀ i, 0 ≤ s i) →
      2 ≤ ∑ i : Fin 10, √(2 * s i) → 1 / 5 ≤ ∑ i : Fin 10, s i) ∧
    ((8 * (11 / (3 * Real.pi ^ 2)) < 3 ∧ 3 < (41 / 5 : ℝ) * (11 / (3 * Real.pi ^ 2))) ∧
     ∀ d : ℕ, 3 ≤ d →
       3 < 8 * (11 * (d : ℝ) ^ 2 / (12 * Real.pi ^ 2)) * (1 - Real.cos (Real.pi / (d : ℝ)))) ∧
    (∀ {δ x P : ℝ}, 0 ≤ δ → δ < 1 → 0 ≤ x → x ≤ P → x ≤ (1 - δ) ^ 2 →
      1 - P ≤ 2 * δ + (1 - x / (1 - δ) ^ 2)) ∧
    (∀ {b : ℝ} (p : ι → ℝ), b ≠ 0 → ∑ i : ι, p i = 1 →
      b ^ 2 * ((1 / b) * ∑ i : ι, (p i) ^ 2 + (1 / b ^ 2) * ((∑ i : ι, p i) ^ 2 - ∑ i : ι, (p i) ^ 2)) =
        1 + (b - 1) * ∑ i : ι, (p i) ^ 2) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro S_r S_R P ε hε hP0 hP1 hSr1 hSr2 hSR1 hSR2
    have hSr_pos : 0 < S_r := by linarith
    have hrew : (1 - P) - (S_r - S_R) / S_r = S_R / S_r - P := by
      field_simp [hSr_pos.ne']; ring
    rw [hrew]
    have hhi : S_R / S_r ≤ (1 + ε) * P :=
      (div_le_iff₀ hSr_pos).mpr (hSR2.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ε) hP0]))
    have hlo : P / (1 + ε) ≤ S_R / S_r :=
      (div_le_div_iff₀ (by linarith) hSr_pos).mpr (by nlinarith)
    have hlo2 : P - ε * P ≤ P / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ε]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · intro s hs h2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 10))
      (fun _ => (1 : ℝ)) (fun i => √(2 * s i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hcs
    have hsq : ∑ i : Fin 10, √(2 * s i) ^ 2 = 2 * ∑ i : Fin 10, s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by linarith [hs i])
    rw [hsq] at hcs
    have h4 : (4 : ℝ) ≤ (∑ i : Fin 10, √(2 * s i)) ^ 2 := by nlinarith
    linarith
  · have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hpi2_lo : (9869 / 1000 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (9870 / 1000 : ℝ) := by nlinarith
    have hpi2_pos : 0 < 3 * Real.pi ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc', div_lt_iff₀ hpi2_pos]; nlinarith
    · rw [mul_div_assoc', lt_div_iff₀ hpi2_pos]; nlinarith
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    -- Use `1 - cos(π / d) = 2 * sin²(π / (2 d))` and concavity `sin u ≥ (3 / π) * u` on `[0, π / 6]`
    set u := Real.pi / (2 * (d : ℝ))
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ Real.pi / 6 := by
      dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    have hsin_lb : (3 / Real.pi) * u ≤ Real.sin u := by
      -- Chord bound on `[0, π/6]`: `f(t) = sin t - (3 / π) t` has `f(0) = f(π/6) = 0` and antitone `f'(t) = cos t - 3/π`
      let f : ℝ → ℝ := fun t => Real.sin t - (3 / Real.pi) * t
      let f' : ℝ → ℝ := fun t => Real.cos t - 3 / Real.pi
      have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
        have h1 : HasDerivAt (fun x : ℝ => (3 / Real.pi) * x) (3 / Real.pi) t := by
          simpa using (hasDerivAt_id' t).const_mul (3 / Real.pi)
        exact (Real.hasDerivAt_sin t).sub h1
      have hf0 : f 0 = 0 := by simp [f]
      have hfp6 : f (Real.pi / 6) = 0 := by
        dsimp [f]; rw [Real.sin_pi_div_six]; field_simp [Real.pi_ne_zero]; ring
      rcases eq_or_lt_of_le hu_le with heq | hu_lt
      · rw [heq]; dsimp [f] at hfp6; linarith
      obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hu_pos
        (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
      obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hu_lt
        (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
      have hanti : f' c2 ≤ f' c1 := by
        dsimp [f']
        have hcos := Real.strictAntiOn_cos.antitoneOn
          ⟨hc1.1.le, hc1.2.le.trans (hu_le.trans (by linarith [Real.pi_pos]))⟩
          ⟨hu_pos.le.trans hc2.1.le, hc2.2.le.trans (by linarith [Real.pi_pos])⟩
          (hc1.2.trans hc2.1).le
        linarith
      rw [hs1, hs2, hf0, hfp6, sub_zero, sub_zero, zero_sub,
        div_le_div_iff₀ (sub_pos.mpr hu_lt) hu_pos] at hanti
      have hfu : 0 ≤ f u := by nlinarith [Real.pi_pos]
      dsimp [f] at hfu; linarith
    have h1mcos : 1 - Real.cos (Real.pi / (d : ℝ)) = 2 * Real.sin u ^ 2 := by
      have hdouble := Real.cos_two_mul' u
      have hsq := Real.cos_sq_add_sin_sq u
      have h2u : 2 * u = Real.pi / (d : ℝ) := by dsimp [u]; field_simp [hd_pos.ne']
      rw [h2u] at hdouble
      linarith
    have hsin_val : (3 / Real.pi) * u = 3 / (2 * (d : ℝ)) := by
      dsimp [u]; field_simp [Real.pi_ne_zero, hd_pos.ne']
    have hsin2 : 9 / (4 * (d : ℝ) ^ 2) ≤ Real.sin u ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / Real.pi) * u) hsin_lb 2
      rw [hsin_val, div_pow, mul_pow] at h1
      norm_num at h1; exact h1
    have hpi2_hi : Real.pi ^ 2 < 10 := by
      have : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d4]
      nlinarith [Real.pi_pos]
    rw [h1mcos]
    have hprod_lb : 33 / Real.pi ^ 2 ≤
        8 * (11 * (d : ℝ) ^ 2 / (12 * Real.pi ^ 2)) * (2 * Real.sin u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsin2 (by positivity : 0 ≤ 8 * (11 * (d : ℝ) ^ 2 / (12 * Real.pi ^ 2)) * 2)
      have hcan : 8 * (11 * (d : ℝ) ^ 2 / (12 * Real.pi ^ 2)) * 2 * (9 / (4 * (d : ℝ) ^ 2)) =
          33 / Real.pi ^ 2 := by
        field_simp [hd_pos.ne', Real.pi_ne_zero]; ring
      linarith
    have h33 : (3 : ℝ) < 33 / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
    linarith
  · intro δ x P hδ0 hδ1 hx0 hxP hxd
    have h1md : 0 < 1 - δ := sub_pos.mpr hδ1
    have hgoal : x / (1 - δ) ^ 2 ≤ P + 2 * δ := by
      rcases le_total ((1 - δ) ^ 2) P with hP_ge | hP_lt
      · have h1 : x / (1 - δ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos h1md)).mpr hxd
        nlinarith [sq_nonneg δ]
      · have h1 : x / (1 - δ) ^ 2 - P ≤ P * (2 * δ - δ ^ 2) / (1 - δ) ^ 2 := by
          have hsub : x / (1 - δ) ^ 2 - P ≤ P / (1 - δ) ^ 2 - P := by
            linarith [div_le_div_of_nonneg_right hxP (sq_nonneg (1 - δ))]
          have hid : P / (1 - δ) ^ 2 - P = P * (2 * δ - δ ^ 2) / (1 - δ) ^ 2 := by
            field_simp [h1md.ne']; ring
          linarith
        have h2 : P * (2 * δ - δ ^ 2) / (1 - δ) ^ 2 ≤ 2 * δ - δ ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos h1md)]
          have h2d : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith
          linarith [mul_le_mul_of_nonneg_right hP_lt h2d]
        nlinarith [sq_nonneg δ]
    linarith
  · intro b p hb hsum
    rw [hsum, one_pow]
    field_simp [hb]
    ring

/-! ## §2. Two-Copy Swap & Decoupled 2D Sheet Control (`gtg-swap.md`) -/

/-- Two-copy swap bounds and decoupled 2D sheet control (`docs/ym/wightman/gtg-swap.md` §§2–4):
1. Local split bound (§2): for `w, w' > 0`, `min 1 (w' / w) ≤ √(w' / w)`;
2. Winding cycle tail sum Eq. (6) (§3): for `0 ≤ ζ < 1`, `L, K : ℕ`,
   `∑_{j=0}^{K-1} ζ^{L + j} ≤ ζ^L / (1 - ζ)`;
3. 2D decoupled sheet purity defect (§4):
   - for `x ≥ 1`, `1 - x^{-2} ≤ 2 (x - 1)`;
   - for `u > 0`, `H ≥ 1`, `M : ℕ`, if `1 ≤ Q_H ≤ (1 - e^{-H u})⁻¹` and `1 ≤ Q_{2H} ≤ Q_H²`,
     then `1 - (Q_{2H} / Q_H²)^M ≤ 2 M / (e^{H u} - 1)`. -/
theorem swap_local_split_and_2d_control :
    (∀ {w w' : ℝ}, 0 < w → 0 < w' → min 1 (w' / w) ≤ √(w' / w)) ∧
    (∀ {ζ : ℝ} (L K : ℕ), 0 ≤ ζ → ζ < 1 →
      ∑ j ∈ Finset.range K, ζ ^ (L + j) ≤ ζ ^ L / (1 - ζ)) ∧
    (∀ {x : ℝ}, 1 ≤ x → 1 - x ^ (-2 : ℤ) ≤ 2 * (x - 1)) ∧
    (∀ {u Q_H Q_2H : ℝ} (H M : ℕ), 0 < u → 1 ≤ H →
      1 ≤ Q_H → Q_H ≤ (1 - Real.exp (-((H : ℝ) * u)))⁻¹ →
      1 ≤ Q_2H → Q_2H ≤ Q_H ^ 2 →
      1 - (Q_2H / Q_H ^ 2) ^ M ≤ 2 * (M : ℝ) / (Real.exp ((H : ℝ) * u) - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w w' hw hw'
    have hr : 0 < w' / w := div_pos hw' hw
    rcases le_total 1 (w' / w) with h | h
    · rw [min_eq_left h, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h
    · rw [min_eq_right h]
      have hsq : (w' / w) ^ 2 ≤ (√(w' / w)) ^ 2 := by rw [Real.sq_sqrt hr.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (w' / w)]
  · intro ζ L K hζ0 hζ1
    have hfac : ∑ j ∈ Finset.range K, ζ ^ (L + j) = ζ ^ L * ∑ j ∈ Finset.range K, ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => pow_add ζ L j
    rw [hfac, geom_sum_eq hζ1.ne]
    have h1 : (ζ ^ K - 1) / (ζ - 1) = (1 - ζ ^ K) / (1 - ζ) := by
      field_simp [(sub_ne_zero.mpr hζ1.ne), (sub_ne_zero.mpr hζ1.ne')]; ring
    rw [h1, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    nlinarith [pow_nonneg hζ0 L, pow_nonneg hζ0 K]
  · intro x hx
    have hx_pos : 0 < x := by linarith
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hid : 1 - (x ^ 2)⁻¹ = (x - 1) * (x + 1) / x ^ 2 := by
      field_simp [hx_pos.ne']; ring
    rw [hid, div_le_iff₀ (sq_pos_of_pos hx_pos)]
    have hfac : 2 * (x - 1) * x ^ 2 - (x - 1) * (x + 1) = (x - 1) * (2 * x ^ 2 - x - 1) := by ring
    have h2 : 0 ≤ 2 * x ^ 2 - x - 1 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ x - 1) h2]
  · intro u Q_H Q_2H H M hu hH hQH1 hQH_u hQ2H1 hQ2H_u
    have hHu : 0 < (H : ℝ) * u := by positivity
    have he_lt1 : Real.exp (-((H : ℝ) * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1me : 0 < 1 - Real.exp (-((H : ℝ) * u)) := by linarith
    have he_gt1 : 1 < Real.exp ((H : ℝ) * u) := Real.one_lt_exp_iff.mpr hHu
    set y := Q_2H / Q_H ^ 2
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := (div_le_one (by positivity)).mpr hQ2H_u
    have hber : 1 - y ^ M ≤ (M : ℝ) * (1 - y) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [pow_succ, Nat.cast_succ]
        have : y ^ M ≤ 1 := pow_le_one₀ hy0 hy1
        nlinarith
    have h1my : 1 - y ≤ 2 * (Q_H - 1) := by
      have h1 : 1 / Q_H ^ 2 ≤ y := div_le_div_of_nonneg_right hQ2H1 (by positivity)
      have h2 : 1 - Q_H ^ (-2 : ℤ) ≤ 2 * (Q_H - 1) := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        have hid : 1 - (Q_H ^ 2)⁻¹ = (Q_H - 1) * (Q_H + 1) / Q_H ^ 2 := by
          field_simp [(by linarith : Q_H ≠ 0)]; ring
        rw [hid, div_le_iff₀ (by positivity)]
        have hfac : 2 * (Q_H - 1) * Q_H ^ 2 - (Q_H - 1) * (Q_H + 1) =
            (Q_H - 1) * (2 * Q_H ^ 2 - Q_H - 1) := by ring
        have h2 : 0 ≤ 2 * Q_H ^ 2 - Q_H - 1 := by nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ Q_H - 1) h2]
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← one_div] at h2
      linarith
    have hQH_sub : Q_H - 1 ≤ 1 / (Real.exp ((H : ℝ) * u) - 1) := by
      have hinv : (1 - Real.exp (-((H : ℝ) * u)))⁻¹ - 1 = 1 / (Real.exp ((H : ℝ) * u) - 1) := by
        have hmul : Real.exp (-((H : ℝ) * u)) * Real.exp ((H : ℝ) * u) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        field_simp [h1me.ne', (sub_pos.mpr he_gt1).ne']
        nlinarith [hmul]
      linarith
    calc 1 - y ^ M ≤ (M : ℝ) * (1 - y) := hber
      _ ≤ (M : ℝ) * (2 * (Q_H - 1)) := mul_le_mul_of_nonneg_left h1my (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (2 * (1 / (Real.exp ((H : ℝ) * u) - 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
      _ = 2 * (M : ℝ) / (Real.exp ((H : ℝ) * u) - 1) := by ring

/-! ## §3. All-Time Electric Center Projections (`gtg-time-code.md`) -/

/-- All-time center projection envelope, log-purity error, and subextensive exponents
(`docs/ym/wightman/gtg-time-code.md` §§1–3):
1. SU(d) center face mean cost Eq. (1): for `d ≥ 2`, `1 ≤ k < d`,
   `1 - ‖1 + exp(2 π i k / d)‖ / 2 ≥ 1 - cos(π / d)`;
2. Homogeneous transfer log-purity envelope Eq. (4): for `0 ≤ F₁ ≤ 1/2`, `T : ℕ`,
   if `(1 - F₁)^T ≤ r_T ≤ (1 + F₁)^T` and `(1 - F₁)^{2 T} ≤ r_{2 T} ≤ (1 + F₁)^{2 T}`,
   then `|log(r_T² / r_{2 T})| ≤ 8 T F₁`;
3. Unit-vector Hilbert-Schmidt perturbation (§3):
   in a normed space, if `0 < ‖B‖`, `0 < ‖Y‖`, `‖Y - B‖ ≤ δ ‖B‖`, then `‖‖Y‖⁻¹ • Y - ‖B‖⁻¹ • B‖ ≤ 2 δ`;
4. SU(2) subextensive check count exponents (§§2–3):
   with `σ₂ = 11 / (3 π²)`, `3 - 4 σ₂ < 152 / 100` and `0 < 3 - 8 σ₂` and `3 - 8 σ₂ < 4 / 100`. -/
theorem time_code_sector_envelope_and_exponents
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ {d k : ℕ}, 2 ≤ d → 1 ≤ k → k < d →
      1 - Real.cos (Real.pi / (d : ℝ)) ≤
        1 - ‖(1 : ℂ) + Complex.exp (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ / 2) ∧
    (∀ {F₁ r_T r_2T : ℝ} (T : ℕ), 0 ≤ F₁ → F₁ ≤ 1 / 2 →
      (1 - F₁) ^ T ≤ r_T → r_T ≤ (1 + F₁) ^ T →
      (1 - F₁) ^ (2 * T) ≤ r_2T → r_2T ≤ (1 + F₁) ^ (2 * T) →
      |Real.log (r_T ^ 2 / r_2T)| ≤ 8 * (T : ℝ) * F₁) ∧
    (∀ (Y B : E) {δ : ℝ}, 0 < ‖B‖ → 0 < ‖Y‖ → ‖Y - B‖ ≤ δ * ‖B‖ →
      ‖‖Y‖⁻¹ • Y - ‖B‖⁻¹ • B‖ ≤ 2 * δ) ∧
    (let σ₂ := 11 / (3 * Real.pi ^ 2)
     3 - 4 * σ₂ < 152 / 100 ∧ 0 < 3 - 8 * σ₂ ∧ 3 - 8 * σ₂ < 4 / 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d k hd hk hkd
    set φ := Real.pi * (k : ℝ) / (d : ℝ)
    have hnorm : ‖(1 : ℂ) + Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)‖ = 2 * |Real.cos φ| := by
      have hsq : ‖(1 : ℂ) + Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.cos φ|) ^ 2 := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im,
          mul_zero, mul_one, add_zero, zero_add]
        have hsc := Real.cos_sq_add_sin_sq (2 * φ)
        have hdbl := Real.cos_two_mul φ
        rw [mul_pow, sq_abs]
        nlinarith [hsc, hdbl]
      nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)), abs_nonneg (Real.cos φ)]
    have h2φ : 2 * φ = 2 * Real.pi * (k : ℝ) / (d : ℝ) := by dsimp [φ]; ring
    rw [← h2φ, hnorm]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hφ_lo : Real.pi / (d : ℝ) ≤ φ := by
      dsimp [φ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hd_pos.le
    have hφ_hi : φ ≤ Real.pi - Real.pi / (d : ℝ) := by
      dsimp [φ]
      have hk_le : (k : ℝ) ≤ (d : ℝ) - 1 := by
        have : k + 1 ≤ d := hkd
        have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have h1 : Real.pi - Real.pi / (d : ℝ) = Real.pi * ((d : ℝ) - 1) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hd_pos.le
    have habs_cos : |Real.cos φ| ≤ Real.cos (Real.pi / (d : ℝ)) := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
      have hp_mem : Real.pi / (d : ℝ) ∈ Set.Icc 0 Real.pi :=
        ⟨by positivity, (div_le_iff₀ hd_pos).mpr (by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith [Real.pi_pos])⟩
      have hφ_mem : φ ∈ Set.Icc 0 Real.pi :=
        ⟨(by positivity : 0 ≤ Real.pi / (d : ℝ)).trans hφ_lo,
          hφ_hi.trans (by linarith [div_pos Real.pi_pos hd_pos])⟩
      have hmp_mem : Real.pi - Real.pi / (d : ℝ) ∈ Set.Icc 0 Real.pi :=
        ⟨hφ_mem.1.trans hφ_hi, by linarith [div_pos Real.pi_pos hd_pos]⟩
      have h1 : Real.cos φ ≤ Real.cos (Real.pi / (d : ℝ)) := hanti hp_mem hφ_mem hφ_lo
      have h2 : Real.cos (Real.pi - Real.pi / (d : ℝ)) ≤ Real.cos φ := hanti hφ_mem hmp_mem hφ_hi
      rw [Real.cos_pi_sub] at h2
      exact abs_le.mpr ⟨h2, h1⟩
    linarith
  · intro F₁ r_T r_2T T hF0 hF1 hrT1 hrT2 hr2T1 hr2T2
    have h1m : 0 < 1 - F₁ := by linarith
    have h1p : 0 < 1 + F₁ := by linarith
    have hrT_pos : 0 < r_T := lt_of_lt_of_le (pow_pos h1m T) hrT1
    have hr2T_pos : 0 < r_2T := lt_of_lt_of_le (pow_pos h1m (2 * T)) hr2T1
    have hlog_step : Real.log ((1 + F₁) / (1 - F₁)) ≤ 4 * F₁ := by
      have h1 : (1 + F₁) / (1 - F₁) ≤ 1 + 4 * F₁ := by
        rw [div_le_iff₀ h1m]; nlinarith
      have h2 : 1 + 4 * F₁ ≤ Real.exp (4 * F₁) := by linarith [Real.add_one_le_exp (4 * F₁)]
      calc Real.log ((1 + F₁) / (1 - F₁)) ≤ Real.log (Real.exp (4 * F₁)) :=
            Real.log_le_log (div_pos h1p h1m) (h1.trans h2)
        _ = 4 * F₁ := Real.log_exp _
    have hhi : r_T ^ 2 / r_2T ≤ ((1 + F₁) / (1 - F₁)) ^ (2 * T) := by
      rw [div_pow]
      have hnum : r_T ^ 2 ≤ (1 + F₁) ^ (2 * T) := by
        have := pow_le_pow_left₀ hrT_pos.le hrT2 2
        rwa [← pow_mul, mul_comm T 2] at this
      exact (div_le_div_of_nonneg_right hnum hr2T_pos.le).trans
        (div_le_div_of_nonneg_left (pow_nonneg h1p.le _) (pow_pos h1m (2 * T)) hr2T1)
    have hlo : ((1 - F₁) / (1 + F₁)) ^ (2 * T) ≤ r_T ^ 2 / r_2T := by
      rw [div_pow]
      have hnum : (1 - F₁) ^ (2 * T) ≤ r_T ^ 2 := by
        have := pow_le_pow_left₀ (pow_nonneg h1m.le T) hrT1 2
        rwa [← pow_mul, mul_comm T 2] at this
      exact (div_le_div_of_nonneg_left (pow_nonneg h1m.le _) hr2T_pos hr2T2).trans
        (div_le_div_of_nonneg_right hnum hr2T_pos.le)
    have hlog_hi : Real.log (r_T ^ 2 / r_2T) ≤ 8 * (T : ℝ) * F₁ := by
      have h1 := Real.log_le_log (div_pos (sq_pos_of_pos hrT_pos) hr2T_pos) hhi
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      nlinarith
    have hlog_lo : -(8 * (T : ℝ) * F₁) ≤ Real.log (r_T ^ 2 / r_2T) := by
      have h1 := Real.log_le_log (pow_pos (div_pos h1m h1p) (2 * T)) hlo
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      have hinv : Real.log ((1 - F₁) / (1 + F₁)) = -Real.log ((1 + F₁) / (1 - F₁)) := by
        rw [Real.log_div h1m.ne' h1p.ne', Real.log_div h1p.ne' h1m.ne']; ring
      rw [hinv] at h1
      nlinarith
    exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  · intro Y B δ hB hY hYB
    have hsplit : ‖Y‖⁻¹ • Y - ‖B‖⁻¹ • B = (‖Y‖⁻¹ - ‖B‖⁻¹) • Y + ‖B‖⁻¹ • (Y - B) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have htri := norm_add_le ((‖Y‖⁻¹ - ‖B‖⁻¹) • Y) (‖B‖⁻¹ • (Y - B))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)] at htri
    have hrev : |‖Y‖ - ‖B‖| ≤ ‖Y - B‖ := abs_norm_sub_norm_le Y B
    have h1 : |‖Y‖⁻¹ - ‖B‖⁻¹| * ‖Y‖ = |‖Y‖ - ‖B‖| / ‖B‖ := by
      have heq : ‖Y‖⁻¹ - ‖B‖⁻¹ = -(‖Y‖ - ‖B‖) / (‖Y‖ * ‖B‖) := by
        field_simp [hY.ne', hB.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hY hB)]
      field_simp [hY.ne', hB.ne']
    have h2 : |‖Y‖ - ‖B‖| / ‖B‖ ≤ δ := (div_le_iff₀ hB).mpr (hrev.trans hYB)
    have h3 : ‖B‖⁻¹ * ‖Y - B‖ ≤ δ := by rw [← div_eq_inv_mul, div_le_iff₀ hB]; exact hYB
    linarith
  · intro σ₂
    have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hpi2_lo : (9869 / 1000 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (9870 / 1000 : ℝ) := by nlinarith
    have hσ_lo : (3714 / 10000 : ℝ) < σ₂ := by
      dsimp [σ₂]; rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hσ_hi : σ₂ < (3716 / 10000 : ℝ) := by
      dsimp [σ₂]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## §4. Smoothed History Patch Radius, Color Constants & Dyadic Step (`gtg-smoothed-history.md`) -/

/-- Smoothed history patch-radius sum, color variance constants, and dyadic comparison
(`docs/ym/wightman/gtg-smoothed-history.md` §§5, 7):
1. Geometric patch-radius growth sum Eq. (11):
   if `J(i + 1) ≤ J(i) + 1`, `0 ≤ J(m + 1)`, and `3 D(i) ≤ D(i + 1)` (`D(i) > 0`),
   then `∑_{k=0}^{n-1} (J(m + k + 1) + 5) (D m / D(m + k)) ≤ 2 (J(m + 1) + 6)`;
2. Color variance normalization Eq. (10):
   for `d = 3`, `c_A = 8`, `J_bar = d c_A v₀² / 2 = 12 v₀²` and `V = (3/4) d c_A² v₀⁴ = 144 v₀⁴`;
3. Dyadic lower comparison Eq. (15):
   with `R_k = 2^k / D`, `C_k = c / (1 + log(1 / R_k))²`, `β_mesh = log D / c_N`, `α = c_N / √c`,
   `B₀ = 1 / √c`: `C₀^{-1/2} = α β_mesh + B₀` and `C_{k+1}^{-1/2} = C_k^{-1/2} - α log 2 / c_N`. -/
theorem smoothed_history_radius_and_scale :
    (∀ (J D : ℕ → ℝ) (m n : ℕ),
      0 ≤ J (m + 1) →
      (∀ i, J (i + 1) ≤ J i + 1) →
      (∀ i, 0 < D i) →
      (∀ i, 3 * D i ≤ D (i + 1)) →
      ∑ k ∈ Finset.range n, (J (m + k + 1) + 5) * (D m / D (m + k)) ≤ 2 * (J (m + 1) + 6)) ∧
    (∀ v₀ : ℝ,
      let J_bar := (1 / 2 : ℝ) * 3 * 8 * v₀ ^ 2
      let V := (3 / 4 : ℝ) * 3 * 8 ^ 2 * v₀ ^ 4
      J_bar = 12 * v₀ ^ 2 ∧ V = 144 * v₀ ^ 4 ∧ V = (3 / 3 : ℝ) * J_bar ^ 2) ∧
    (∀ {c c_N D : ℝ} (k : ℕ), 0 < c → 0 < c_N → (2 : ℝ) ^ (k + 1) ≤ D →
      let R : ℕ → ℝ := fun j => (2 : ℝ) ^ j / D
      let C : ℕ → ℝ := fun j => c / (1 + Real.log (1 / R j)) ^ 2
      let β_mesh := Real.log D / c_N
      let α := c_N / √c
      let B₀ := 1 / √c
      (C 0) ^ (-(1 / 2 : ℝ)) = α * β_mesh + B₀ ∧
      (C (k + 1)) ^ (-(1 / 2 : ℝ)) = (C k) ^ (-(1 / 2 : ℝ)) - α * Real.log 2 / c_N) := by
  refine ⟨?_, fun _ => ⟨by ring, by ring, by ring⟩, ?_⟩
  · intro J D m n hJm hJ hDpos hDstep
    have hJlin : ∀ k : ℕ, J (m + k + 1) ≤ J (m + 1) + (k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hJ (m + k + 1)
        have heq : m + (k + 1) + 1 = m + k + 1 + 1 := by omega
        rw [heq, Nat.cast_succ]; linarith
    have hDgeom : ∀ k : ℕ, D m / D (m + k) ≤ (1 / 3 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp [div_self (hDpos m).ne']
      | succ k ih =>
        have hstep := hDstep (m + k)
        have heq : m + (k + 1) = m + k + 1 := by omega
        rw [heq, pow_succ]
        have h1 : D m / D (m + k + 1) ≤ (D m / D (m + k)) * (1 / 3) := by
          rw [mul_one_div, div_div, div_le_div_iff₀ (hDpos _) (mul_pos (hDpos (m + k)) (by norm_num))]
          nlinarith [hDpos m]
        exact h1.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
    have hgeom1 : ∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k ≤ 3 / 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
      have hrew : ((1 / 3 : ℝ) ^ n - 1) / (1 / 3 - 1) = 3 / 2 * (1 - (1 / 3 : ℝ) ^ n) := by ring
      rw [hrew]
      have hnn : 0 ≤ (1 / 3 : ℝ) ^ n := by positivity
      linarith
    have hgeom2 : ∑ k ∈ Finset.range n, (k : ℝ) * (1 / 3 : ℝ) ^ k ≤ 3 / 4 := by
      have hid : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k : ℝ) * (1 / 3 : ℝ) ^ k =
          3 / 4 - (3 / 4 + (3 / 2) * (N : ℝ)) * (1 / 3 : ℝ) ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_succ]
          ring
      rw [hid n]
      have hnn : 0 ≤ (3 / 4 + (3 / 2) * (n : ℝ)) * (1 / 3 : ℝ) ^ n := by positivity
      linarith
    have hpt : ∀ k ∈ Finset.range n,
        (J (m + k + 1) + 5) * (D m / D (m + k)) ≤
          (J (m + 1) + 5) * (1 / 3 : ℝ) ^ k + (k : ℝ) * (1 / 3 : ℝ) ^ k := fun k _ => by
      have h1 : J (m + k + 1) + 5 ≤ (J (m + 1) + 5) + (k : ℝ) := by linarith [hJlin k]
      have h2 := mul_le_mul h1 (hDgeom k) (div_nonneg (hDpos m).le (hDpos _).le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    calc ∑ k ∈ Finset.range n, (J (m + k + 1) + 5) * (D m / D (m + k))
        ≤ ∑ k ∈ Finset.range n, ((J (m + 1) + 5) * (1 / 3 : ℝ) ^ k + (k : ℝ) * (1 / 3 : ℝ) ^ k) :=
          Finset.sum_le_sum hpt
      _ = (J (m + 1) + 5) * (∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k) +
          ∑ k ∈ Finset.range n, (k : ℝ) * (1 / 3 : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (J (m + 1) + 5) * (3 / 2) + 3 / 4 := by
          have := mul_le_mul_of_nonneg_left hgeom1 (by linarith : 0 ≤ J (m + 1) + 5)
          linarith
      _ ≤ 2 * (J (m + 1) + 6) := by linarith
  · intro c c_N D k hc hcN hD R C β_mesh α B₀
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
    have h1R : ∀ j : ℕ, 1 / R j = D / (2 : ℝ) ^ j := fun j => by
      dsimp [R]; rw [one_div_div]
    have hinv : ∀ j ≤ k + 1, (C j) ^ (-(1 / 2 : ℝ)) = (1 + Real.log (D / (2 : ℝ) ^ j)) / √c := fun j hj => by
      dsimp [C]; rw [h1R j]
      have hlog : 0 ≤ Real.log (D / (2 : ℝ) ^ j) := by
        apply Real.log_nonneg; rw [one_le_div (by positivity)]
        exact (pow_le_pow_right₀ (by norm_num) hj).trans hD
      have h1 : 0 < 1 + Real.log (D / (2 : ℝ) ^ j) := by linarith
      rw [Real.rpow_neg (by positivity), Real.div_rpow hc.le (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq h1.le, inv_div]
    refine ⟨?_, ?_⟩
    · rw [hinv 0 (Nat.zero_le _)]
      dsimp [α, β_mesh, B₀]
      simp only [pow_zero, div_one]
      field_simp [hcN.ne', (Real.sqrt_pos.mpr hc).ne']
      ring
    · rw [hinv (k + 1) le_rfl, hinv k (Nat.le_succ k)]
      have hlog_step : Real.log (D / (2 : ℝ) ^ (k + 1)) = Real.log (D / (2 : ℝ) ^ k) - Real.log 2 := by
        rw [Real.log_div hD_pos.ne' (by positivity), Real.log_div hD_pos.ne' (by positivity),
          pow_succ, Real.log_mul (by positivity) two_ne_zero]
        ring
      rw [hlog_step]; dsimp [α]
      field_simp [hcN.ne', (Real.sqrt_pos.mpr hc).ne']
      ring

/-! ## §5. Smoothed Stress Log-Convex Ratio & Multi-Vector Overlap (`gtg-smoothed-stress.md`) -/

/-- Smoothed stress reflection ratio and multi-vector overlap bound
(`docs/ym/wightman/gtg-smoothed-stress.md` §5):
1. Log-convex reflected-square ratio bound: for positive log-convex `B : ℕ → ℝ`
   (`B(k+1)² ≤ B(k) B(k+2)`) and `0 ≤ q_* ≤ D_N ≤ j`,
   `B(j - q_*) ≤ max 1 (B 0 / B D_N) * B j`;
2. Multi-vector stress overlap Cauchy bound Eq. (7):
   if `|y_i|² ≤ C_B σ_i² B_A` for all `i : Fin k`, then
   `|∑ u_i y_i|² / (W_ref B_A) ≤ C_B (k ∑ |u_i|² σ_i²) / W_ref`. -/
theorem smoothed_stress_reflection_and_overlap :
    (∀ (B : ℕ → ℝ) {q_s D_N j : ℕ}, (∀ m, 0 < B m) →
      (∀ m, (B (m + 1)) ^ 2 ≤ B m * B (m + 2)) →
      q_s ≤ D_N → D_N ≤ j →
      B (j - q_s) ≤ max 1 (B 0 / B D_N) * B j) ∧
    (∀ {k : ℕ} (u y σ : Fin k → ℝ) {C_B W_ref B_A : ℝ},
      0 ≤ C_B → 0 < W_ref → 0 < B_A →
      (∀ i, |y i| ^ 2 ≤ C_B * (σ i) ^ 2 * B_A) →
      |∑ i : Fin k, u i * y i| ^ 2 / (W_ref * B_A) ≤
        C_B * ((k : ℝ) * ∑ i : Fin k, |u i| ^ 2 * (σ i) ^ 2) / W_ref) := by
  refine ⟨?_, ?_⟩
  · intro B q_s D_N j hBpos hconv hqD hDj
    -- First show `B(a + 1) / B(a)` is nondecreasing, hence `B(j - D_N) / B(j) ≤ B(0) / B(D_N)`
    have hratio_anti : ∀ a b : ℕ, a ≤ b → B b / B (b + 1) ≤ B a / B (a + 1) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : B (a + d + 1) / B (a + d + 2) ≤ B (a + d) / B (a + d + 1) := by
          rw [div_le_div_iff₀ (hBpos _) (hBpos _)]
          have hc := hconv (a + d)
          nlinarith
        exact hstep.trans (ih (Nat.le_add_right a d))
    have htele_le : ∀ (s a b : ℕ), a ≤ b → B b / B (b + s) ≤ B a / B (a + s) := by
      intro s
      induction s with
      | zero => intro a b _; simp [div_self (hBpos _).ne']
      | succ s ih =>
        intro a b hab
        have h1 := ih a b hab
        have h2 := hratio_anti (a + s) (b + s) (by omega)
        have hmul := mul_le_mul h1 h2 (div_nonneg (hBpos _).le (hBpos _).le)
          (div_nonneg (hBpos _).le (hBpos _).le)
        have hcan1 : (B b / B (b + s)) * (B (b + s) / B (b + s + 1)) = B b / B (b + (s + 1)) := by
          have : b + s + 1 = b + (s + 1) := by omega
          rw [this]; field_simp [(hBpos _).ne']
        have hcan2 : (B a / B (a + s)) * (B (a + s) / B (a + s + 1)) = B a / B (a + (s + 1)) := by
          have : a + s + 1 = a + (s + 1) := by omega
          rw [this]; field_simp [(hBpos _).ne']
        rwa [hcan1, hcan2] at hmul
    have hspan : B (j - D_N) / B j ≤ B 0 / B D_N := by
      have h := htele_le D_N 0 (j - D_N) (Nat.zero_le _)
      rwa [zero_add, Nat.sub_add_cancel hDj] at h
    -- Next show quasi-convexity: for `a ≤ c ≤ b`, `B c ≤ max (B a) (B b)`
    have hquasi : ∀ a c b : ℕ, a ≤ c → c ≤ b → B c ≤ max (B a) (B b) := by
      intro a c b hac hcb
      by_contra hlt
      push Not at hlt
      -- `B c > B a` and `B c > B b` implies `a < c < b`; let `m` maximize `B` on `[a, b]`
      -- Actually, even simpler: from `B(c) > B(a)` and `B(c) > B(b)`, we get `B(c) / B(b) > 1`
      -- and `B(a) / B(c) < 1`, contradicting `B(c)/B(b)` vs `B(a)/B(c)` via average ratio!
      have hca : B a < B c := (le_max_left _ _).trans_lt hlt
      have hcb_lt : B b < B c := (le_max_right _ _).trans_lt hlt
      have hac_lt : a < c := lt_of_le_of_ne hac (fun h => by subst h; exact lt_irrefl _ hca)
      have hcb_lt' : c < b := lt_of_le_of_ne hcb (fun h => by subst h; exact lt_irrefl _ hcb_lt)
      -- Wait: if `B(c - 1) / B(c) < 1`, then since ratio `B(k)/B(k+1)` is nonincreasing,
      -- for all `k ≥ c`, `B(k) / B(k + 1) ≤ B(c - 1) / B(c) < 1`, so `B(c) < B(c + 1) < ... < B(b)`!
      -- Otherwise `B(c - 1) / B(c) ≥ 1`, so for all `k ≤ c - 1`, `B(k) / B(k + 1) ≥ 1`, so `B(a) ≥ B(c)`!
      rcases le_or_gt (B (c - 1) / B c) 1 with hle1 | hgt1
      · have hinc : ∀ m : ℕ, B c ≤ B (c + m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hr := hratio_anti (c - 1) (c + m) (by omega)
            have h1 : c - 1 + 1 = c := by omega
            rw [h1] at hr
            have h2 : B (c + m) / B (c + m + 1) ≤ 1 := hr.trans hle1
            have h3 : B (c + m) ≤ B (c + m + 1) := (div_le_one (hBpos _)).mp h2
            exact ih.trans h3
        have hb_ge := hinc (b - c)
        rw [Nat.add_sub_cancel' hcb] at hb_ge
        linarith
      · have hdec : ∀ m : ℕ, m ≤ c → B c ≤ B (c - m) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            have hr := hratio_anti (c - (m + 1)) (c - 1) (by omega)
            have h1 : c - 1 + 1 = c := by omega
            have h2 : c - (m + 1) + 1 = c - m := by omega
            rw [h1, h2] at hr
            have h3 : 1 < B (c - (m + 1)) / B (c - m) := hgt1.trans_le hr
            have h4 : B (c - m) < B (c - (m + 1)) := (one_lt_div (hBpos _)).mp h3
            exact (ih (by omega)).trans h4.le
        have ha_ge := hdec (c - a) (Nat.sub_le c a)
        have hsub : c - (c - a) = a := by omega
        rw [hsub] at ha_ge
        linarith
    have hmid : B (j - q_s) ≤ max (B (j - D_N)) (B j) :=
      hquasi (j - D_N) (j - q_s) j (by omega) (Nat.sub_le j q_s)
    have hleft : B (j - D_N) ≤ (B 0 / B D_N) * B j := (div_le_iff₀ (hBpos j)).mp hspan
    have h1 : B (j - D_N) ≤ max 1 (B 0 / B D_N) * B j :=
      hleft.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hBpos j).le)
    have h2 : B j ≤ max 1 (B 0 / B D_N) * B j := by
      have := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (B 0 / B D_N)) (hBpos j).le
      linarith
    exact hmid.trans (max_le h1 h2)
  · intro k u y σ C_B W_ref B_A _hCB hW hBA hy
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ)) (fun i => |u i * y i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have htri : |∑ i : Fin k, u i * y i| ^ 2 ≤ (∑ i : Fin k, |u i * y i|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs ..) 2
    have hsum : ∑ i : Fin k, |u i * y i| ^ 2 ≤ C_B * B_A * ∑ i : Fin k, |u i| ^ 2 * (σ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_pow]
      have := mul_le_mul_of_nonneg_left (hy i) (sq_nonneg |u i|)
      linarith
    have hnum : |∑ i : Fin k, u i * y i| ^ 2 ≤
        C_B * ((k : ℝ) * ∑ i : Fin k, |u i| ^ 2 * (σ i) ^ 2) * B_A := by
      calc |∑ i : Fin k, u i * y i| ^ 2
          ≤ (k : ℝ) * ∑ i : Fin k, |u i * y i| ^ 2 := htri.trans hcs
        _ ≤ (k : ℝ) * (C_B * B_A * ∑ i : Fin k, |u i| ^ 2 * (σ i) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)
        _ = C_B * ((k : ℝ) * ∑ i : Fin k, |u i| ^ 2 * (σ i) ^ 2) * B_A := by ring
    rw [div_le_div_iff₀ (mul_pos hW hBA) hW]
    nlinarith [hW]

/-! ## §6. Window Resampling Error Absorption & Hermite Contraction (`gtg-window-resampling.md`) -/

/-- Window resampling positive-definite increments, relative-error absorption, and Hermite contraction
(`docs/ym/wightman/gtg-window-resampling.md` §§2, 4, 5):
1. Positive-definite 2-time Gaussian kernel (§2): for `k > 0`, `t₁ < t₂`, `r = exp(-k (t₂ - t₁))`,
   `1 - r² > 0` and `c₁² + 2 c₁ c₂ r + c₂² = (c₁ + r c₂)² + (1 - r²) c₂² > 0` for `(c₁, c₂) ≠ (0, 0)`;
2. Relative-error absorption (§4): for `0 ≤ ε < 1`, `|E_γ - E_μ| ≤ ε E_μ + rem` implies
   `|E_μ - E_γ| ≤ (ε / (1 - ε)) E_γ + rem / (1 - ε)`;
3. Hermite-degree contraction Eq. (6) (§5): for `c : ℕ → ℝ` (`c_n ≥ 0`), `0 < ρ₂ ≤ ρ₁ ≤ 1`,
   `d₀ ≤ N`, `∑_{n=d₀}^N c_n ρ_i^n ≤ ρ_i^{d₀} ∑_{n=d₀}^N c_n` and
   `∑_{n=d₀}^N c_n ρ₂^n ≤ (ρ₂ / ρ₁)^{d₀} ∑_{n=d₀}^N c_n ρ₁^n`. -/
theorem window_resampling_transfer_and_hermite :
    (∀ {k t₁ t₂ c₁ c₂ : ℝ}, 0 < k → t₁ < t₂ → (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      let r := Real.exp (-k * (t₂ - t₁))
      0 < 1 - r ^ 2 ∧
      c₁ ^ 2 + 2 * c₁ * c₂ * r + c₂ ^ 2 = (c₁ + r * c₂) ^ 2 + (1 - r ^ 2) * c₂ ^ 2 ∧
      0 < c₁ ^ 2 + 2 * c₁ * c₂ * r + c₂ ^ 2) ∧
    (∀ {ε E_γ E_μ rem : ℝ}, 0 ≤ ε → ε < 1 → 0 ≤ E_γ → 0 ≤ E_μ → 0 ≤ rem →
      |E_γ - E_μ| ≤ ε * E_μ + rem →
      |E_μ - E_γ| ≤ (ε / (1 - ε)) * E_γ + rem / (1 - ε)) ∧
    (∀ (c : ℕ → ℝ) {ρ₁ ρ₂ : ℝ} (d₀ N : ℕ),
      (∀ n, 0 ≤ c n) → 0 < ρ₂ → ρ₂ ≤ ρ₁ → ρ₁ ≤ 1 →
      ∑ n ∈ Finset.Icc d₀ N, c n * ρ₁ ^ n ≤ ρ₁ ^ d₀ * ∑ n ∈ Finset.Icc d₀ N, c n ∧
      ∑ n ∈ Finset.Icc d₀ N, c n * ρ₂ ^ n ≤ (ρ₂ / ρ₁) ^ d₀ * ∑ n ∈ Finset.Icc d₀ N, c n * ρ₁ ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k t₁ t₂ c₁ c₂ hk ht hne r
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hid : c₁ ^ 2 + 2 * c₁ * c₂ * r + c₂ ^ 2 = (c₁ + r * c₂) ^ 2 + (1 - r ^ 2) * c₂ ^ 2 := by ring
    refine ⟨h1mr2, hid, ?_⟩
    rw [hid]
    rcases eq_or_ne c₂ 0 with rfl | hc2
    · rcases hne with hc1 | hc2
      · simp [sq_pos_of_ne_zero hc1]
      · contradiction
    · have : 0 < (1 - r ^ 2) * c₂ ^ 2 := mul_pos h1mr2 (sq_pos_of_ne_zero hc2)
      linarith [sq_nonneg (c₁ + r * c₂)]
  · intro ε E_γ E_μ rem hε0 hε1 _hEγ _hEμ _hrem habs
    have h1me : 0 < 1 - ε := sub_pos.mpr hε1
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    -- From `-(ε E_μ + rem) ≤ E_γ - E_μ`, we get `(1 - ε) E_μ ≤ E_γ + rem`, so `E_μ ≤ (E_γ + rem)/(1 - ε)`
    have hEμ_ub : E_μ ≤ (E_γ + rem) / (1 - ε) := (le_div_iff₀ h1me).mpr (by linarith)
    rw [abs_sub_comm]
    refine habs.trans ?_
    have hmul : ε * E_μ + rem ≤ ε * ((E_γ + rem) / (1 - ε)) + rem := by
      linarith [mul_le_mul_of_nonneg_left hEμ_ub hε0]
    have hid : ε * ((E_γ + rem) / (1 - ε)) + rem = (ε / (1 - ε)) * E_γ + rem / (1 - ε) := by
      field_simp [h1me.ne']; ring
    linarith
  · intro c ρ₁ ρ₂ d₀ N hc hρ2 hρ21 hρ1
    have hρ1_pos : 0 < ρ₁ := lt_of_lt_of_le hρ2 hρ21
    have hratio_le1 : ρ₂ / ρ₁ ≤ 1 := (div_le_one hρ1_pos).mpr hρ21
    refine ⟨?_, ?_⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hdn : d₀ ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : ρ₁ ^ n ≤ ρ₁ ^ d₀ := pow_le_pow_of_le_one hρ1_pos.le hρ1 hdn
      have hmul := mul_le_mul_of_nonneg_left hpow (hc n)
      linarith
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hdn : d₀ ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : (ρ₂ / ρ₁) ^ n ≤ (ρ₂ / ρ₁) ^ d₀ :=
        pow_le_pow_of_le_one (div_nonneg hρ2.le hρ1_pos.le) hratio_le1 hdn
      have hrew : ρ₂ ^ n = (ρ₂ / ρ₁) ^ n * ρ₁ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hρ1_pos.ne')]
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg (hc n) (pow_nonneg hρ1_pos.le n))
      linarith

end YMMassGap.GTGRecouplingSwapHistory
