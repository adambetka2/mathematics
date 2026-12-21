import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Shift-Series Identities & Inequalities: Face-Lift Huber Contraction,
# Exterior Gaussian Squares, Stability Moments, and Periodic SU(2) Curvature Certificates

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
eight Wightman shift-series notes:
- `docs/ym/wightman/shift-face-lift.md`: exact Huber dual representation `h_t(x) = max_{|z| ≤ t} (z x - z² / 2)`,
  two-form Huber contraction Eq. (3) `∑ h_t((D₁ u + D₂ w)_y) ≤ ∑ h_{α t}(u_x) + ‖w‖₂² / 2`,
  and large-face reserve `h_t(u) - h_{α t}(u) ≥ t |u| / 4` for `α ≤ 1/4`;
- `docs/ym/wightman/shift-face-coordinates.md`: exterior Gaussian square identity Eq. (5);
- `docs/ym/wightman/shift-face-stability.md`, `shift-face-jets.md`, `shift-face-sum.md`,
  & `shift-face-update.md`: polynomial moment difference bounds `m min(s/m, 1)² (1 + s/m)^p ≤ 2^p (1 + s)^p / m`,
  covering length inequality `M k ≤ (a₀ / 50) h`, and telescoping running coefficient;
- `docs/ym/wightman/shift-curvature.md`: vertex cancellation identity, rational budget
  `3 - 6(1/2)(2·0.190 + 0.201 + 3·0.015·9) = 0.042`, time-weight inequalities at `α = 0.22`
  `< 0.04`, and seam integral prefactor `36000 b² J² L⁶ N`;
- `docs/ym/wightman/shift-curvature-local.md`: tilted 3-sphere Bochner algebra `I = 0.6 P + R`,
  absorption constant `0.14 < 1/4`, continued-fraction rational bounds Eq. (8), quadratic
  comparison Eq. (9), four-link chain & staple counting constants (`0.16²`, `0.161`, `0.3`, `120`),
  Taylor truncation majorant `< 1 / 19000000`, and Lorentz/Bernstein cone convexity.
-/

namespace YMMassGap.ShiftFaceLiftAndCurvature

open BigOperators
open scoped RealInnerProductSpace

/-! ## §1. Two-Form Huber Contraction, Exterior Gaussian Identity & Stability Moments
(`shift-face-lift.md`, `shift-face-coordinates.md`, `shift-face-stability.md`, `shift-face-sum.md`) -/

/-- The scalar Huber cost `h_t(x) = max_{|z| ≤ t} (z x - z² / 2)`. -/
noncomputable def huber (t x : ℝ) : ℝ :=
  if |x| ≤ t then x ^ 2 / 2 else t * |x| - t ^ 2 / 2

/-- Two-form Huber dual contraction Eq. (3) (`shift-face-lift.md`), exterior Gaussian square
identity Eq. (5) (`shift-face-coordinates.md`), stability moment bounds (`shift-face-stability.md`),
and covering length inequality (`shift-face-sum.md`):
1. `huber t x = max_{|z| ≤ t} (z x - z² / 2)`, and under sub-isometry `‖D₁ᵀ z‖₂² + ‖D₂ᵀ z‖₂² ≤ ‖z‖₂²`
   with column `ℓ¹` bound `∑_y |D₁ y x| ≤ α`:
   `∑_y huber t ((D₁ u + D₂ w)_y) ≤ ∑_x huber (α t) (u_x) + (1/2) ∑_e w_e²`;
   moreover for `0 ≤ α ≤ 1/4` and `0 ≤ t ≤ |u|`, `t |u| / 4 ≤ huber t u - huber (α t) u`;
2. Exterior Gaussian square identity Eq. (5) (`shift-face-coordinates.md`): when `(P χ_Y)_i = 0`
   for `i ∉ G_reg` and `∑ χ_Y a * χ_D a = 0`,
   `∑_{i ∈ G_reg} (P(χ_D + χ_Y))_i² - ‖χ_Y‖² = ∑_{i ∈ G_reg} (P χ_D)_i² + (‖P χ_Y‖² - ‖χ_Y‖²) + 2 ⟨P χ_Y, P χ_D⟩`;
3. Stability polynomial moment bounds (`shift-face-stability.md` §2): for `p ≥ 2`, `m ≥ 1`, `s ≥ 0`:
   `m · min(s/m, 1)² (1 + s/m)^p ≤ 2^p (1 + s)^p / m` and `min(s/m, 1) (1 + s/m)^p ≤ 2^p (1 + s)^p / m`;
4. Covering length bound (`shift-face-sum.md` §§1, 3): `C₁ ε M < a₀ / 100`, `100 M / a₀ < J ≤ h`,
   `k ≤ 1 + C₁ ε h` imply `M k ≤ (a₀ / 50) h`. -/
theorem face_lift_huber_contraction_and_stability
    {ι_y ι_x ι_e ι_r ι_a : Type*}
    [Fintype ι_y] [Fintype ι_x] [Fintype ι_e] [Fintype ι_r] [Fintype ι_a] :
    ((∀ {t x : ℝ}, 0 ≤ t →
        (∀ z : ℝ, |z| ≤ t → z * x - z ^ 2 / 2 ≤ huber t x) ∧
        (∃ z : ℝ, |z| ≤ t ∧ z * x - z ^ 2 / 2 = huber t x)) ∧
     (∀ (D₁ : ι_y → ι_x → ℝ) (D₂ : ι_y → ι_e → ℝ) (u : ι_x → ℝ) (w : ι_e → ℝ) {t α : ℝ},
        0 ≤ t → 0 ≤ α →
        (∀ x : ι_x, ∑ y : ι_y, |D₁ y x| ≤ α) →
        (∀ z : ι_y → ℝ,
          (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) ^ 2) +
            (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) ^ 2) ≤ ∑ y : ι_y, (z y) ^ 2) →
        ∑ y : ι_y, huber t ((∑ x : ι_x, D₁ y x * u x) + (∑ e : ι_e, D₂ y e * w e)) ≤
          (∑ x : ι_x, huber (α * t) (u x)) + (1 / 2 : ℝ) * ∑ e : ι_e, (w e) ^ 2) ∧
     (∀ {α t u : ℝ}, 0 ≤ α → α ≤ 1 / 4 → 0 ≤ t → t ≤ |u| →
        t * |u| / 4 ≤ huber t u - huber (α * t) u)) ∧
    (∀ (P : ι_r → ι_a → ℝ) (χ_D χ_Y : ι_a → ℝ) (G_reg : Finset ι_r),
      (∀ i, i ∉ G_reg → ∑ a : ι_a, P i a * χ_Y a = 0) →
      (∑ i ∈ G_reg, (∑ a : ι_a, P i a * (χ_D a + χ_Y a)) ^ 2) - ∑ a : ι_a, (χ_Y a) ^ 2 =
        (∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_D a) ^ 2) +
          ((∑ i : ι_r, (∑ a : ι_a, P i a * χ_Y a) ^ 2) - ∑ a : ι_a, (χ_Y a) ^ 2) +
          2 * ∑ i : ι_r, (∑ a : ι_a, P i a * χ_Y a) * (∑ a : ι_a, P i a * χ_D a)) ∧
    (∀ {p : ℕ} {m s : ℝ}, 2 ≤ p → 1 ≤ m → 0 ≤ s →
      m * (min (s / m) 1) ^ 2 * (1 + s / m) ^ p ≤ (2 : ℝ) ^ p * (1 + s) ^ p / m ∧
      min (s / m) 1 * (1 + s / m) ^ p ≤ (2 : ℝ) ^ p * (1 + s) ^ p / m) ∧
    (∀ {M a₀ C₁ ε J h k : ℝ}, 0 < M → 0 < a₀ →
      C₁ * ε * M < a₀ / 100 → 100 * M / a₀ < J → J ≤ h → k ≤ 1 + C₁ * ε * h →
      M * k ≤ (a₀ / 50) * h) := by
  have hhuber_sup : ∀ {t x : ℝ}, 0 ≤ t →
      (∀ z : ℝ, |z| ≤ t → z * x - z ^ 2 / 2 ≤ huber t x) ∧
      (∃ z : ℝ, |z| ≤ t ∧ z * x - z ^ 2 / 2 = huber t x) := by
    intro t x ht
    refine ⟨?_, ?_⟩
    · intro z hz
      unfold huber
      split_ifs with hx
      · nlinarith [sq_nonneg (x - z)]
      · push Not at hx
        have hzx : z * x ≤ |z| * |x| := by
          rw [← abs_mul]; exact le_abs_self _
        have h1 : |z| * |x| - |z| ^ 2 / 2 ≤ t * |x| - t ^ 2 / 2 := by
          nlinarith [abs_nonneg z]
        rw [sq_abs] at h1
        linarith
    · unfold huber
      split_ifs with hx
      · exact ⟨x, hx, by ring⟩
      · push Not at hx
        rcases le_total 0 x with hx0 | hx0
        · refine ⟨t, by rw [abs_of_nonneg ht], ?_⟩
          rw [abs_of_nonneg hx0]
        · refine ⟨-t, by rw [abs_neg, abs_of_nonneg ht], ?_⟩
          rw [abs_of_nonpos hx0]; ring
  refine ⟨⟨hhuber_sup, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro D₁ D₂ u w t α ht hα hcol hiso
    let v : ι_y → ℝ := fun y => (∑ x : ι_x, D₁ y x * u x) + (∑ e : ι_e, D₂ y e * w e)
    have hex : ∀ y : ι_y, ∃ z : ℝ, |z| ≤ t ∧ z * v y - z ^ 2 / 2 = huber t (v y) :=
      fun y => (hhuber_sup ht).2
    choose z hz_abs hz_eq using hex
    have hsum_eq : ∑ y : ι_y, huber t (v y) =
        (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x) +
        (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e) -
        (1 / 2 : ℝ) * ∑ y : ι_y, (z y) ^ 2 := by
      have h1 : ∑ y : ι_y, huber t (v y) = ∑ y : ι_y, (z y * v y - (z y) ^ 2 / 2) :=
        Finset.sum_congr rfl fun y _ => (hz_eq y).symm
      rw [h1, Finset.sum_sub_distrib]
      have h2 : ∑ y : ι_y, z y * v y =
          (∑ y : ι_y, ∑ x : ι_x, D₁ y x * z y * u x) +
          (∑ y : ι_y, ∑ e : ι_e, D₂ y e * z y * w e) := by
        dsimp [v]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;>
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2]
      have hswap1 : ∑ y : ι_y, ∑ x : ι_x, D₁ y x * z y * u x =
          ∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul ..).symm
      have hswap2 : ∑ y : ι_y, ∑ e : ι_e, D₂ y e * z y * w e =
          ∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul ..).symm
      have hhalf : ∑ y : ι_y, (z y) ^ 2 / 2 = (1 / 2 : ℝ) * ∑ y : ι_y, (z y) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hswap1, hswap2, hhalf]
    have hD1_bound : ∀ x : ι_x, |∑ y : ι_y, D₁ y x * z y| ≤ α * t := fun x => by
      calc |∑ y : ι_y, D₁ y x * z y|
          ≤ ∑ y : ι_y, |D₁ y x * z y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : ι_y, |D₁ y x| * t := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hz_abs y) (abs_nonneg _)
        _ = (∑ y : ι_y, |D₁ y x|) * t := (Finset.sum_mul ..).symm
        _ ≤ α * t := mul_le_mul_of_nonneg_right (hcol x) ht
    have hx_term : ∑ x : ι_x, ((∑ y : ι_y, D₁ y x * z y) * u x - (∑ y : ι_y, D₁ y x * z y) ^ 2 / 2) ≤
        ∑ x : ι_x, huber (α * t) (u x) :=
      Finset.sum_le_sum fun x _ => (hhuber_sup (mul_nonneg hα ht)).1 _ (hD1_bound x)
    have he_term : ∑ e : ι_e, ((∑ y : ι_y, D₂ y e * z y) * w e - (∑ y : ι_y, D₂ y e * z y) ^ 2 / 2) ≤
        (1 / 2 : ℝ) * ∑ e : ι_e, (w e) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      nlinarith [sq_nonneg (w e - ∑ y : ι_y, D₂ y e * z y)]
    have hsplit_x : ∑ x : ι_x, ((∑ y : ι_y, D₁ y x * z y) * u x - (∑ y : ι_y, D₁ y x * z y) ^ 2 / 2) =
        (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x) - (1 / 2 : ℝ) * ∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by ring
    have hsplit_e : ∑ e : ι_e, ((∑ y : ι_y, D₂ y e * z y) * w e - (∑ y : ι_y, D₂ y e * z y) ^ 2 / 2) =
        (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e) - (1 / 2 : ℝ) * ∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    have hiso_z := hiso z
    change ∑ y : ι_y, huber t (v y) ≤ _
    rw [hsum_eq]
    linarith
  · intro α t u hα0 hα4 ht htu
    have hαt : α * t ≤ |u| := by nlinarith
    have h1 : huber t u = t * |u| - t ^ 2 / 2 := by
      unfold huber
      split_ifs with h
      · have heq : |u| = t := le_antisymm h htu
        rw [← sq_abs, heq]; ring
      · rfl
    have h2 : huber (α * t) u = (α * t) * |u| - (α * t) ^ 2 / 2 := by
      unfold huber
      split_ifs with h
      · have heq : |u| = α * t := le_antisymm h hαt
        rw [← sq_abs, heq]; ring
      · rfl
    rw [h1, h2]
    have hdiff : (t * |u| - t ^ 2 / 2) - (α * t * |u| - (α * t) ^ 2 / 2) - t * |u| / 4 =
        ((1 - α) ^ 2 / 2 - 1 / 4) * (t * |u|) + (1 - α ^ 2) / 2 * (t * (|u| - t)) := by
      ring
    have hc1 : 0 ≤ (1 - α) ^ 2 / 2 - 1 / 4 := by nlinarith
    have hc2 : 0 ≤ (1 - α ^ 2) / 2 := by nlinarith
    nlinarith [mul_nonneg ht (abs_nonneg u), mul_nonneg ht (sub_nonneg.mpr htu)]
  · intro P χ_D χ_Y G_reg hzero
    have hexp : ∑ i ∈ G_reg, (∑ a : ι_a, P i a * (χ_D a + χ_Y a)) ^ 2 =
        (∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_D a) ^ 2) +
        (∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_Y a) ^ 2) +
        2 * ∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_Y a) * (∑ a : ι_a, P i a * χ_D a) := by
      have hterm : ∀ i : ι_r,
          (∑ a : ι_a, P i a * (χ_D a + χ_Y a)) ^ 2 =
            (∑ a : ι_a, P i a * χ_D a) ^ 2 + (∑ a : ι_a, P i a * χ_Y a) ^ 2 +
            2 * ((∑ a : ι_a, P i a * χ_Y a) * (∑ a : ι_a, P i a * χ_D a)) := fun i => by
        have hlin : ∑ a : ι_a, P i a * (χ_D a + χ_Y a) =
            (∑ a : ι_a, P i a * χ_D a) + (∑ a : ι_a, P i a * χ_Y a) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hlin]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hY_ext : ∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_Y a) ^ 2 =
        ∑ i : ι_r, (∑ a : ι_a, P i a * χ_Y a) ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hzero i hi]; norm_num
    have hcross_ext : ∑ i ∈ G_reg, (∑ a : ι_a, P i a * χ_Y a) * (∑ a : ι_a, P i a * χ_D a) =
        ∑ i : ι_r, (∑ a : ι_a, P i a * χ_Y a) * (∑ a : ι_a, P i a * χ_D a) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hzero i hi, zero_mul]
    rw [hexp, hY_ext, hcross_ext]
    ring
  · intro p m s hp hm hs
    have hm0 : 0 < m := by linarith
    rcases le_total s m with hsm | hms
    · have hmin : min (s / m) 1 = s / m := min_eq_left ((div_le_one hm0).mpr hsm)
      rw [hmin]
      have h1sm : 1 + s / m ≤ 2 := by
        have : s / m ≤ 1 := (div_le_one hm0).mpr hsm
        linarith
      have hpow2 : (1 + s / m) ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) h1sm p
      have hs2_le : s ^ 2 ≤ (1 + s) ^ p := by
        have h1 : s ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
        have h2 : (1 + s) ^ 2 ≤ (1 + s) ^ p := pow_le_pow_right₀ (by linarith) hp
        exact h1.trans h2
      have hs1_le : s ≤ (1 + s) ^ p := by
        have h1 : s ≤ (1 + s) ^ 1 := by linarith [pow_one (1 + s)]
        have h2 : (1 + s) ^ 1 ≤ (1 + s) ^ p := pow_le_pow_right₀ (by linarith) (by omega)
        exact h1.trans h2
      refine ⟨?_, ?_⟩
      · have hrew : m * (s / m) ^ 2 = s ^ 2 / m := by field_simp [hm0.ne']
        rw [hrew]
        calc s ^ 2 / m * (1 + s / m) ^ p
            ≤ (1 + s) ^ p / m * (2 : ℝ) ^ p :=
              mul_le_mul (div_le_div_of_nonneg_right hs2_le hm0.le) hpow2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ p * (1 + s) ^ p / m := by ring
      · calc s / m * (1 + s / m) ^ p
            ≤ (1 + s) ^ p / m * (2 : ℝ) ^ p :=
              mul_le_mul (div_le_div_of_nonneg_right hs1_le hm0.le) hpow2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ p * (1 + s) ^ p / m := by ring
    · have hmin : min (s / m) 1 = 1 := min_eq_right ((one_le_div hm0).mpr hms)
      rw [hmin, one_pow, mul_one, one_mul]
      have hle : 1 + s / m ≤ 2 * (1 + s) / m := by
        rw [le_div_iff₀ hm0]
        have h1 : (1 + s / m) * m = m + s := by field_simp [hm0.ne']
        linarith
      have hpow : (1 + s / m) ^ p ≤ (2 : ℝ) ^ p * (1 + s) ^ p / m ^ p := by
        calc (1 + s / m) ^ p
            ≤ (2 * (1 + s) / m) ^ p := pow_le_pow_left₀ (by positivity) hle p
          _ = (2 : ℝ) ^ p * (1 + s) ^ p / m ^ p := by rw [div_pow, mul_pow]
      have hmp : m ^ 2 ≤ m ^ p := pow_le_pow_right₀ hm hp
      have hm1p : m ≤ m ^ p := by
        have : m ^ 1 ≤ m ^ p := pow_le_pow_right₀ hm (by omega)
        simpa using this
      refine ⟨?_, ?_⟩
      · calc m * (1 + s / m) ^ p
            ≤ m * ((2 : ℝ) ^ p * (1 + s) ^ p / m ^ p) := mul_le_mul_of_nonneg_left hpow hm0.le
          _ ≤ m * ((2 : ℝ) ^ p * (1 + s) ^ p / m ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (pow_pos hm0 2) hmp) hm0.le
          _ = (2 : ℝ) ^ p * (1 + s) ^ p / m := by field_simp [hm0.ne']
      · exact hpow.trans (div_le_div_of_nonneg_left (by positivity) hm0 hm1p)
  · intro M a₀ C₁ ε J h k hM ha₀ hCε hJ hJh hk
    have hM_le : M < (a₀ / 100) * h := by
      have h1 : 100 * M / a₀ < h := hJ.trans_le hJh
      have h2 := (div_lt_iff₀ ha₀).mp h1
      linarith
    have hMk : M * k ≤ M + (C₁ * ε * M) * h := by nlinarith
    have hh_pos : 0 < h := by
      have : 0 < 100 * M / a₀ := by positivity
      linarith
    nlinarith

/-! ## §2. Periodic SU(2) Curvature Vertex Cancellation & Time Weight (`shift-curvature.md`) -/

/-- Periodic SU(2) curvature vertex cancellation, rational scalar lower bound `0.042`,
time-weight inequalities at `α = 0.22`, and seam integral prefactor (`shift-curvature.md` §§3–5):
1. Vertex cancellation identity:
   `2 ∑_{α < β} ⟪hp α + hm α, hp β + hm β⟫ = ‖∑_α (hp α + hm α)‖² - ∑_α ‖hp α + hm α‖²`;
2. Exact rational budget (§3):
   `0.015 · 120 / 2 = 0.9`, `2 · 0.26 · ((1/2)² - b²) ≤ 0.52 (1/2 - b) ≤ (2 · 0.190 + 0.201)(1/2 - b)`,
   `0.26 · (1/2)² = 0.065`, and `3 - 6 (1/2) (2 · 0.190 + 0.201 + 3 · 0.015 · 9) = 0.042`;
3. Time-weight bounds at `α = 0.22` (§4):
   `cosh(0.22) - 1 + 2 (cosh(0.11) - 1) < 0.04`,
   `6 (cosh(0.11) - 1) + 0.26 (exp(0.11) - 1)² < 0.04`,
   and `0.042 - 0.04 = 0.002`, `1 / 0.002 = 500`;
4. Seam integral prefactor (§5): `(b² / 2) · (2 · 3 J L³ · 2000) · (6 J L³ N) = 36000 b² J² L⁶ N`. -/
theorem su2_curvature_vertex_and_time_weight
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (∀ (hp hm : Fin 4 → H),
      2 * ∑ α : Fin 4, ∑ β : Fin 4, (if α < β then ⟪hp α + hm α, hp β + hm β⟫ else 0) =
        ‖∑ α : Fin 4, (hp α + hm α)‖ ^ 2 - ∑ α : Fin 4, ‖hp α + hm α‖ ^ 2) ∧
    (((15 / 1000 : ℝ) * 120 / 2 = 9 / 10) ∧
     (∀ {b : ℝ}, 0 ≤ b → b ≤ 1 / 2 →
       2 * (26 / 100 : ℝ) * ((1 / 2) ^ 2 - b ^ 2) ≤ (52 / 100 : ℝ) * (1 / 2 - b) ∧
       (52 / 100 : ℝ) * (1 / 2 - b) ≤ (2 * (190 / 1000 : ℝ) + 201 / 1000) * (1 / 2 - b)) ∧
     ((26 / 100 : ℝ) * (1 / 2) ^ 2 = 65 / 1000) ∧
     (3 - 6 * (1 / 2 : ℝ) * (2 * (190 / 1000) + 201 / 1000 + 3 * (15 / 1000) * 9) = 42 / 1000)) ∧
    ((Real.cosh (22 / 100 : ℝ) - 1 + 2 * (Real.cosh (11 / 100 : ℝ) - 1) < 4 / 100) ∧
     (6 * (Real.cosh (11 / 100 : ℝ) - 1) + (26 / 100 : ℝ) * (Real.exp (11 / 100 : ℝ) - 1) ^ 2 < 4 / 100) ∧
     ((42 / 1000 : ℝ) - 4 / 100 = 2 / 1000 ∧ (1 : ℝ) / (2 / 1000) = 500)) ∧
    (∀ b J L N : ℝ,
      ((1 / 2 : ℝ) * b ^ 2) * (2 * 3 * J * L ^ 3 * 2000) * (6 * J * L ^ 3 * N) =
        36000 * b ^ 2 * J ^ 2 * L ^ 6 * N) := by
  refine ⟨?_, ⟨by norm_num, fun hb0 hb1 => ⟨by nlinarith, by nlinarith⟩, by norm_num, by norm_num⟩,
    ⟨?_, ?_, by norm_num, by norm_num⟩, fun _ _ _ _ => by ring⟩
  · intro hp hm
    let v : Fin 4 → H := fun α => hp α + hm α
    have hnorm : ‖∑ α : Fin 4, v α‖ ^ 2 = ∑ α : Fin 4, ∑ β : Fin 4, ⟪v α, v β⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun α _ => inner_sum _ _ _
    rw [hnorm]
    simp only [Fin.sum_univ_four]
    have h01 := real_inner_comm (v 0) (v 1)
    have h02 := real_inner_comm (v 0) (v 2)
    have h03 := real_inner_comm (v 0) (v 3)
    have h12 := real_inner_comm (v 1) (v 2)
    have h13 := real_inner_comm (v 1) (v 3)
    have h23 := real_inner_comm (v 2) (v 3)
    have h00 := real_inner_self_eq_norm_sq (v 0)
    have h11 := real_inner_self_eq_norm_sq (v 1)
    have h22 := real_inner_self_eq_norm_sq (v 2)
    have h33 := real_inner_self_eq_norm_sq (v 3)
    simp only [Fin.reduceLT, ↓reduceIte]
    linarith
  · -- Taylor bound `n = 4` from `Real.exp_bound`
    have hexp_ub : ∀ x : ℝ, |x| ≤ 1 →
        Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + |x| ^ 4 * (5 / 96) := fun x hx => by
      have hb := Real.exp_bound hx (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num at habs
      linarith
    have h22p := hexp_ub (22 / 100 : ℝ) (by norm_num)
    have h22n := hexp_ub (-(22 / 100 : ℝ)) (by norm_num)
    have h11p := hexp_ub (11 / 100 : ℝ) (by norm_num)
    have h11n := hexp_ub (-(11 / 100 : ℝ)) (by norm_num)
    norm_num at h22p h22n h11p h11n
    rw [Real.cosh_eq, Real.cosh_eq]
    linarith
  · have hexp_ub : ∀ x : ℝ, |x| ≤ 1 →
        Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + |x| ^ 4 * (5 / 96) := fun x hx => by
      have hb := Real.exp_bound hx (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num at habs
      linarith
    have h11p := hexp_ub (11 / 100 : ℝ) (by norm_num)
    have h11n := hexp_ub (-(11 / 100 : ℝ)) (by norm_num)
    norm_num at h11p h11n
    have h11_ge : (0 : ℝ) ≤ Real.exp (11 / 100 : ℝ) - 1 := by
      linarith [Real.add_one_le_exp (11 / 100 : ℝ)]
    have hsq : (Real.exp (11 / 100 : ℝ) - 1) ^ 2 ≤ (1163 / 10000 : ℝ) ^ 2 := by
      have hlt : Real.exp (11 / 100 : ℝ) - 1 ≤ 1163 / 10000 := by linarith
      exact pow_le_pow_left₀ h11_ge hlt 2
    rw [Real.cosh_eq]
    linarith

/-! ## §3. Tilted 3-Sphere, Quadratic Comparison & Pair Certificates (`shift-curvature-local.md`) -/

/-- Tilted 3-sphere Bochner algebra, continued-fraction bounds Eq. (8), quadratic comparison Eq. (9),
four-link chain constants, Taylor truncation majorant, and Lorentz/Bernstein cone convexity
(`docs/ym/wightman/shift-curvature-local.md` §§1–5):
1. Bochner identities (§1): `3 I = 2 P + 2 R + 2 J / 3`, `4 J / 3 = I - P + R` imply `I = (3/5) P + R`,
   `(0.3² / 6 + 0.5² / 2) = 0.14 < 1/4`, and `(3 S² + A²) / 2 + s² a² y² / 4 - s (0.6 P + R) / 2 ≥ 0`;
2. Continued-fraction rational certificates Eq. (8) (§1);
3. Quadratic comparison Eq. (9) (§2): `(a₀ + λ - 2 m₀) M ≤ (a₀ λ - m₀²) - (a₀ - λ) Y₀` implies
   `M ≤ λ`, `(λ - M)(a₀ - M) ≥ (a₀ - λ) Y₀`, and `(M - λ) r² + 2 r t - t² (1/Y₀ + 1/(a₀ - M)) ≤ 0`;
4. Four-link chain & staple counting constants (§§3–4);
5. Taylor truncation majorant `< 1 / 19000000` and Lorentz cone convexity (§5). -/
theorem su2_curvature_local_sphere_and_quadratic {ι : Type*} [Fintype ι] :
    ((∀ {I J P R : ℝ}, 3 * I = 2 * P + 2 * R + 2 * J / 3 → 4 * J / 3 = I - P + R →
        I = (3 / 5 : ℝ) * P + R) ∧
     ((3 / 10 : ℝ) ^ 2 / 6 + (1 / 2) ^ 2 / 2 = 14 / 100 ∧ (14 / 100 : ℝ) < 1 / 4) ∧
     (∀ {S A a y P R s : ℝ}, 0 ≤ S → 0 ≤ A → 0 ≤ a → 0 ≤ y → |P| ≤ S * a * y → |R| ≤ A * a * y →
        0 ≤ (1 / 2 : ℝ) * (3 * S ^ 2 + A ^ 2) + (1 / 4) * s ^ 2 * a ^ 2 * y ^ 2 -
          (s / 2) * ((3 / 5) * P + R))) ∧
    ((∀ {w : ℝ}, 0 ≤ w → w ≤ 9 → 0 ≤ 8 * (6 + w / 8) + w - (13 / 10 : ℝ) * (6 + w / 8) ^ 2) ∧
     ((189 / 1000 : ℝ) ≤ (4 + 9 / (6 + 9 / (8 + 9 / 10 : ℝ)))⁻¹) ∧
     ((3 : ℝ) / (4 + 9 / (6 + 9 / (8 + 9 / (10 + 9 / 12 : ℝ)))) ≤ 568 / 1000) ∧
     ((49 / 10000 : ℝ) < (189 / 1000) ^ 2 / (6 + 9 / 8)) ∧
     ((67 / 10000 : ℝ) < (189 / 1000) ^ 3)) ∧
    (∀ {a₀ lam m₀ M Y₀ : ℝ}, m₀ < lam → lam < a₀ → 0 < Y₀ →
      (a₀ + lam - 2 * m₀) * M ≤ (a₀ * lam - m₀ ^ 2) - (a₀ - lam) * Y₀ →
      M ≤ lam ∧ (a₀ - lam) * Y₀ ≤ (lam - M) * (a₀ - M) ∧
      ∀ r t : ℝ, (M - lam) * r ^ 2 + 2 * r * t - t ^ 2 * (1 / Y₀ + 1 / (a₀ - M)) ≤ 0) ∧
    ((((1 / 2 : ℝ) ^ 2 / (5 / 2)) * ((1 / 4) / (1 - 1 / 48)) ≤ (16 / 100) ^ 2) ∧
     ((1 - 16 / 100 : ℝ) * (36 / 100) ^ 2 + (16 / 100) * (568 / 1000) ^ 2 < 161 / 1000) ∧
     ((1 / 4 : ℝ) + (3 / 4) * (1 - 4 * (189 / 1000)) ^ 2 < 3 / 10) ∧
     ((3 / 10 : ℝ) ≤ (2 / 10 - 161 / 1000) * (10 - 8 / 10)) ∧
     (5 + 20 * (2 / 10 : ℝ) = 9 ∧ 18 * 9 = 162 ∧ 5 * 8 * 3 = 120)) ∧
    ((((165 / 100 : ℝ) * 5 ^ 26) / ((Nat.factorial 26 : ℝ) * (1 - 5 / 27)) +
        (149 * (1 / 2) ^ 10) / ((Nat.factorial 10 : ℝ) * (1 - 1 / 22)) < 1 / 19000000) ∧
     (∀ (w B U V : ι → ℝ), (∀ i, 0 ≤ w i ∧ 0 ≤ B i ∧ U i ^ 2 + V i ^ 2 ≤ B i ^ 2) →
        (∑ i : ι, w i * U i) ^ 2 + (∑ i : ι, w i * V i) ^ 2 ≤ (∑ i : ι, w i * B i) ^ 2)) := by
  refine ⟨⟨fun h1 h2 => by linarith, ⟨by norm_num, by norm_num⟩, ?_⟩,
    ⟨fun hw0 hw9 => by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩
  · intro S A a y P R s hS hA ha hy hP hR
    have hP1 : |s * P| ≤ |s| * (S * a * y) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP (abs_nonneg s)
    have hR1 : |s * R| ≤ |s| * (A * a * y) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg s)
    have hP_ub : (s / 2) * ((3 / 5) * P) ≤ (3 / 10 : ℝ) * (|s| * S * a * y) := by
      have := (abs_le.mp hP1).2; linarith
    have hR_ub : (s / 2) * R ≤ (1 / 2 : ℝ) * (|s| * A * a * y) := by
      have := (abs_le.mp hR1).2; linarith
    have heq : (|s| * a * y) ^ 2 = s ^ 2 * a ^ 2 * y ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    have hcs1 : (3 / 10 : ℝ) * (|s| * S * a * y) ≤ (3 / 2) * S ^ 2 + (3 / 200) * (s ^ 2 * a ^ 2 * y ^ 2) := by
      have h0 : 0 ≤ (10 * S - |s| * a * y) ^ 2 := sq_nonneg _
      have hexp : (10 * S - |s| * a * y) ^ 2 = 100 * S ^ 2 - 20 * (|s| * S * a * y) + (|s| * a * y) ^ 2 := by
        ring
      linarith
    have hcs2 : (1 / 2 : ℝ) * (|s| * A * a * y) ≤ (1 / 2) * A ^ 2 + (1 / 8) * (s ^ 2 * a ^ 2 * y ^ 2) := by
      have h0 : 0 ≤ (2 * A - |s| * a * y) ^ 2 := sq_nonneg _
      have hexp : (2 * A - |s| * a * y) ^ 2 = 4 * A ^ 2 - 4 * (|s| * A * a * y) + (|s| * a * y) ^ 2 := by
        ring
      linarith
    nlinarith [sq_nonneg (s * a * y)]
  · intro a₀ lam m₀ M Y₀ hm₀ hlam hY₀ hineq
    have hcoeff : 0 < a₀ + lam - 2 * m₀ := by linarith
    have hprod : (a₀ - lam) * Y₀ ≤ (lam - M) * (a₀ - M) := by
      have hsq : 0 ≤ (M - m₀) ^ 2 := sq_nonneg _
      nlinarith
    have hM_le : M ≤ lam := by
      have h1 : (a₀ + lam - 2 * m₀) * (lam - M) ≥ (lam - m₀) ^ 2 + (a₀ - lam) * Y₀ := by nlinarith
      have h2 : 0 < (lam - m₀) ^ 2 + (a₀ - lam) * Y₀ := by nlinarith [sq_nonneg (lam - m₀)]
      nlinarith
    have haM : 0 < a₀ - M := by linarith
    refine ⟨hM_le, hprod, fun r t => ?_⟩
    have hden_eq : 1 / Y₀ + 1 / (a₀ - M) = (a₀ - M + Y₀) / (Y₀ * (a₀ - M)) := by
      field_simp [hY₀.ne', haM.ne']
    -- Show `(M - lam) * r² + 2 r t - t² * (1/Y₀ + 1/(a₀ - M)) ≤ 0`:
    -- discriminant: `4 - 4 * (lam - M) * (1/Y₀ + 1/(a₀ - M)) ≤ 0` iff `1 ≤ (lam - M) * (1/Y₀ + 1/(a₀ - M))`!
    have hdisc : 1 ≤ (lam - M) * (1 / Y₀ + 1 / (a₀ - M)) := by
      rw [hden_eq, mul_div_assoc', one_le_div (mul_pos hY₀ haM)]
      nlinarith
    rcases eq_or_lt_of_le hM_le with rfl | hM_lt
    · -- Wait: `M = lam` is impossible since `(a₀ - lam) * Y₀ > 0`!
      nlinarith
    · have hpos : 0 < lam - M := sub_pos.mpr hM_lt
      have hsq : 0 ≤ ((lam - M) * r - t) ^ 2 := sq_nonneg _
      have h1 : 2 * r * t ≤ (lam - M) * r ^ 2 + t ^ 2 / (lam - M) := by
        rw [le_iff_exists_nonneg_add]
        refine ⟨((lam - M) * r - t) ^ 2 / (lam - M), by positivity, ?_⟩
        field_simp [hpos.ne']; ring
      have h2 : t ^ 2 / (lam - M) ≤ t ^ 2 * (1 / Y₀ + 1 / (a₀ - M)) := by
        rw [div_le_iff₀ hpos]
        have := mul_le_mul_of_nonneg_left hdisc (sq_nonneg t)
        linarith
      linarith
  · -- Rational verification of `Nat.factorial 26` and `Nat.factorial 10` tail bound
    have hf10 : Nat.factorial 10 = 3628800 := by decide
    have hf26 : Nat.factorial 26 = 403291461126605635584000000 := by decide
    rw [hf10, hf26]
    norm_num
  · intro w B U V h
    have hpair : ∀ i j : ι, U i * U j + V i * V j ≤ B i * B j := fun i j => by
      have hi := h i
      have hj := h j
      have hcs : (U i * U j + V i * V j) ^ 2 ≤ (U i ^ 2 + V i ^ 2) * (U j ^ 2 + V j ^ 2) := by
        nlinarith [sq_nonneg (U i * V j - V i * U j)]
      have hBsq : (U i ^ 2 + V i ^ 2) * (U j ^ 2 + V j ^ 2) ≤ (B i * B j) ^ 2 := by
        have h1 : 0 ≤ U i ^ 2 + V i ^ 2 := by positivity
        have h2 : 0 ≤ U j ^ 2 + V j ^ 2 := by positivity
        have hmul := mul_le_mul hi.2.2 hj.2.2 h2 (sq_nonneg (B i))
        linarith [show B i ^ 2 * B j ^ 2 = (B i * B j) ^ 2 by ring]
      have hsq : (U i * U j + V i * V j) ^ 2 ≤ (B i * B j) ^ 2 := hcs.trans hBsq
      have hBnn : 0 ≤ B i * B j := mul_nonneg hi.2.1 hj.2.1
      nlinarith
    have hexp : (∑ i : ι, w i * U i) ^ 2 + (∑ i : ι, w i * V i) ^ 2 =
        ∑ i : ι, ∑ j : ι, w i * w j * (U i * U j + V i * V j) := by
      rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hBexp : (∑ i : ι, w i * B i) ^ 2 = ∑ i : ι, ∑ j : ι, w i * w j * (B i * B j) := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hBexp]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (h i).1 (h j).1)

end YMMassGap.ShiftFaceLiftAndCurvature
