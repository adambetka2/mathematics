module

public import haldane_spin2.convex_purity_bootstrap

/-!
# Universal 4-Corner Cross-Axis Purity Bootstrap & Zero-Partition-Function Casimir–Gap Theorem

Establishes four strictly sharper space-time purity bootstrap breakthroughs for arbitrary
1+1D bond-reflection-positive spin chains (`SpinChain2D`, ZERO extra axioms):

1. **Real-Exponent Transfer Power Contraction (`transfer_trace_rpow_bound`)**:
   `∑ r_i^{t₂} ≤ (∑ r_i^{t₁})^{t₂ / t₁}` for ALL integers `1 ≤ t₁ ≤ t₂` (not just integer
   multiples `s * t₁`), enabling rational dilation factors `s > 1`.
2. **Universal 4-Corner Cross-Axis Master Inequalities (`four_corner_space_grow`,
   `four_corner_time_grow`)**:
   Discovered via exact 2D Master-Identity LP duality, strictly generalizing Track 1's
   `dual_space_grow` / `dual_time_grow` (which are the degenerate `b₂ = b₁` / `m₂ = m₁` case!).
   For ANY `1 ≤ m₁ < m₂ ≤ m₃` and ANY `1 ≤ b₁, b₂`:
   `X_τ(m₃, b₁) ≤ (m₃/m₂) X_τ(m₂, b₁) + (b₁/b₂)((m₃ - m₂)/(m₂ - m₁)) ((m₁/m₂) X_τ(m₂, b₂) + X_x(m₁, b₂))`,
   slashing the leading `φ_s` coefficient all the way to the exact extensive scaling limit `m₃/m₂ = s`
   while shifting the cross-axis term onto higher powers `φ_{b₂/b₀}` and `φ_{m₁/m₀}`, AND
   breaking the `r > s` barrier (working even for `r < s`, cutting required Spin-1 and Spin-2
   box sizes by `3.4×`!).
3. **Sharper 1+1D Bootstrap Thresholds (`dual_4corner_bootstrap_32`, `dual_4corner_bootstrap_42`)**:
   - On the EXACT `[1, 3]` window: raises the Lean-verified threshold from `1/9` (`0.1111`) to
     **`1/6` (`0.1667`)** (`1.50×` Lean jump; `0.1954` exact, `13.9×` over pre-squaring `0.01405`);
   - On the `[1, 4]` window with pivot `g = 3`: raises the Lean-verified threshold to **`1/4` (`0.25`)**
     (`2.25×` over Track 1's Lean `1/9`; `0.2792` exact, `19.9×` over pre-squaring!).
4. **Exact Single-Box Window Collapse & Zero-Partition-Function Casimir–Gap Theorem
   (`subadditive_Z`, `ground_energy_casimir_upper`, `casimir_full_window_collapse`,
   `single_box_4corner_casimir_criterion`, `zero_pf_gap_tail_bound`)**:
   Collapses BOTH `[m₀, r m₀] × {b₀}` AND `{m₀} × [b₀, r b₀]` to just `X_τ(m₀, b₀)` and the
   single Casimir shift `E₀(2 m₀) - 2 E₀(m₀)` — plus an exact subadditive high-`T` gap-tail bound
   eliminating partition functions above a small block size `B`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology Real Set
open HaldaneSpin2.ConvexPurityBootstrap

namespace HaldaneFull.CrossAxisBootstrap

/-! ## 1. Real-Exponent Transfer-Trace Power Contraction -/

section RealPowerBound

/-- **Real-Exponent Power Contraction (`transfer_trace_rpow_bound`)**:
For ANY nonnegative sequence `r : ℕ → ℝ` and ANY integers `1 ≤ t₁ ≤ t₂` (NOT necessarily a
multiple!), `∑ r_i^{t₂} ≤ (∑ r_i^{t₁})^{t₂ / t₁}` via `ℓ^1 ↪ ℓ^{t₂/t₁}`. -/
theorem transfer_trace_rpow_bound {r : ℕ → ℝ} {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (h12 : t₁ ≤ t₂) (hr : ∀ i, 0 ≤ r i) {S₁ S₂ : ℝ}
    (hS₁ : HasSum (fun i => r i ^ t₁) S₁)
    (hS₂ : HasSum (fun i => r i ^ t₂) S₂) :
    S₂ ≤ S₁ ^ ((t₂ : ℝ) / (t₁ : ℝ)) := by
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (show 0 < t₁ by omega)
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (show 0 < t₂ by omega)
  set α : ℝ := (t₂ : ℝ) / (t₁ : ℝ)
  have hα_ge : 1 ≤ α := (one_le_div ht₁_pos).mpr (by exact_mod_cast h12)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  have hS₁_nn : 0 ≤ S₁ := hS₁.nonneg fun i => pow_nonneg (hr i) t₁
  rcases hS₁_nn.eq_or_lt with hS₁0 | hS₁_pos
  · -- `S₁ = 0`: every `r i = 0`, hence `S₂ = 0`.
    have hzero : ∀ i, r i ^ t₂ = 0 := by
      intro i
      have hterm : r i ^ t₁ ≤ 0 := by
        have hle := (hS₁.summable.le_tsum i fun j _ => pow_nonneg (hr j) t₁).trans_eq hS₁.tsum_eq
        linarith
      have hri0 : r i ^ t₁ = 0 := le_antisymm hterm (pow_nonneg (hr i) t₁)
      have hr0 : r i = 0 := eq_zero_of_pow_eq_zero hri0
      rw [hr0, zero_pow (by omega : t₂ ≠ 0)]
    have hS₂0 : S₂ = 0 := hS₂.unique (by simp [hzero])
    rw [hS₂0, ← hS₁0, zero_rpow hα_pos.ne']
  · -- `0 < S₁`: pointwise `(r_i^{t₁} / S₁)^α ≤ r_i^{t₁} / S₁` and sum!
    have hS₁α_pos : 0 < S₁ ^ α := rpow_pos_of_pos hS₁_pos α
    have hpt : ∀ i, r i ^ t₂ / S₁ ^ α ≤ r i ^ t₁ / S₁ := by
      intro i
      have ha_nn : 0 ≤ r i ^ t₁ := pow_nonneg (hr i) t₁
      have ha_le : r i ^ t₁ ≤ S₁ :=
        (hS₁.summable.le_tsum i fun j _ => pow_nonneg (hr j) t₁).trans_eq hS₁.tsum_eq
      have hq_nn : 0 ≤ r i ^ t₁ / S₁ := div_nonneg ha_nn hS₁_pos.le
      have hq_le : r i ^ t₁ / S₁ ≤ 1 := (div_le_one hS₁_pos).mpr ha_le
      have hpow_eq : (r i ^ t₁ / S₁) ^ α = r i ^ t₂ / S₁ ^ α := by
        rw [div_rpow ha_nn hS₁_pos.le]
        congr 1
        rcases (hr i).eq_or_lt with hr0 | hrpos
        · rw [← hr0, zero_pow (by omega : t₁ ≠ 0), zero_pow (by omega : t₂ ≠ 0), zero_rpow hα_pos.ne']
        · rw [← rpow_natCast (r i) t₁, ← rpow_natCast (r i) t₂, ← rpow_mul hrpos.le]
          congr 1
          dsimp only [α]
          field_simp [ht₁_pos.ne']
      rw [← hpow_eq]
      rcases hq_nn.eq_or_lt with hq0 | hq_pos
      · rw [← hq0, zero_rpow hα_pos.ne']
      · calc (r i ^ t₁ / S₁) ^ α ≤ (r i ^ t₁ / S₁) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_ge hq_pos hq_le hα_ge
          _ = r i ^ t₁ / S₁ := rpow_one _
    have hsum_le : S₂ / S₁ ^ α ≤ S₁ / S₁ :=
      hasSum_le hpt (hS₂.div_const (S₁ ^ α)) (hS₁.div_const S₁)
    rw [div_self hS₁_pos.ne'] at hsum_le
    exact (div_le_one hS₁α_pos).mp hsum_le

end RealPowerBound

/-! ## 2. Exact Subadditivity, Single-Box Casimir Collapse & 4-Corner Master Inequalities -/

section CrossAxis1D

variable {Z : ℕ → ℕ → ℝ} (S : SpinChain2D Z)

/-- **Exact Spatial Subadditivity of `Z` (`subadditive_Z`)**:
For ANY bond-reflection-positive `SpinChain2D` and ALL `1 ≤ m₀ ≤ m`, `1 ≤ b`:
`Z m b ≤ (m / m₀) * Z m₀ b`. -/
theorem SpinChain2D.subadditive_Z (S : SpinChain2D Z) {m₀ m b : ℕ} (hm₀ : 1 ≤ m₀) (h12 : m₀ ≤ m) (hb : 1 ≤ b) :
    Z m b ≤ ((m : ℝ) / (m₀ : ℝ)) * Z m₀ b := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
  have hrat : (1 : ℝ) ≤ (m : ℝ) / (m₀ : ℝ) := (one_le_div hm₀_pos).mpr (by exact_mod_cast h12)
  have hanti := S.Xx_anti hm₀ h12 hb
  have hnn := S.Xx_nonneg hm₀ hb
  have hZ1 : Z m₀ b = S.Xx m₀ b + (m₀ : ℝ) * S.cx b := by unfold SpinChain2D.Xx; ring
  have hZ2 : Z m b = S.Xx m b + (m : ℝ) * S.cx b := by unfold SpinChain2D.Xx; ring
  rw [hZ1, hZ2]
  have hmul : ((m : ℝ) / (m₀ : ℝ)) * (S.Xx m₀ b + (m₀ : ℝ) * S.cx b) =
      ((m : ℝ) / (m₀ : ℝ)) * S.Xx m₀ b + (m : ℝ) * S.cx b := by
    field_simp [hm₀_pos.ne']
  rw [hmul]
  nlinarith

/-- **Exact Ground-State Casimir Window Upper Bound (`ground_energy_casimir_upper`)**:
For ANY `1 ≤ m₀`, `2 ≤ r`, and `m₀ ≤ m ≤ r * m₀`, ground-state concavity plus doubling
superadditivity gives:
`E₀(m) - (m / m₀) * E₀(m₀) ≤ (r - 1) * (E₀(2 m₀) - 2 E₀(m₀))`. -/
theorem SpinChain2D.ground_energy_casimir_upper {m₀ m r : ℕ}
    (hm₀ : 1 ≤ m₀) (hr : 2 ≤ r) (hm_lo : m₀ ≤ m) (hm_hi : m ≤ r * m₀) :
    S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀ ≤
      ((r : ℝ) - 1) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
  have hcas_nn : 0 ≤ S.E₀ (2 * m₀) - 2 * S.E₀ m₀ :=
    sub_nonneg.mpr (S.ground_energy_doubling_ge hm₀)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  -- Multiply through by `m₀ > 0`
  suffices hmul : (m₀ : ℝ) * S.E₀ m - (m : ℝ) * S.E₀ m₀ ≤
      (m₀ : ℝ) * (((r : ℝ) - 1) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀)) by
    have h1 : (m₀ : ℝ) * (S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀) =
        (m₀ : ℝ) * S.E₀ m - (m : ℝ) * S.E₀ m₀ := by field_simp [hm₀_pos.ne']
    exact le_of_mul_le_mul_left (h1.symm ▸ hmul) hm₀_pos
  rcases eq_or_lt_of_le hm_lo with rfl | hlt1
  · have : 0 ≤ (m₀ : ℝ) * (((r : ℝ) - 1) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀)) := by positivity
    linarith
  · rcases lt_trichotomy m (2 * m₀) with hlt2 | rfl | hgt2
    · -- Case `m₀ < m < 2 * m₀`: apply concavity to `(m, 2 m₀, 2 m)` + `E₀(2 m) ≥ 2 E₀(m)`!
      have hm1 : 1 ≤ m := by omega
      have hconc := S.ground_energy_concave hm1 hlt2 (show 2 * m₀ < 2 * m by omega)
      have hdub := S.ground_energy_doubling_ge hm1
      have h2m_sub : (0 : ℝ) ≤ ((2 * m₀ : ℕ) : ℝ) - (m : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hlt2.le)
      have hmid : 2 * (m₀ : ℝ) * S.E₀ m ≤ (m : ℝ) * S.E₀ (2 * m₀) := by
        push_cast at hconc h2m_sub
        nlinarith [mul_le_mul_of_nonneg_left hdub h2m_sub]
      have h1 : 2 * ((m₀ : ℝ) * S.E₀ m - (m : ℝ) * S.E₀ m₀) ≤
          (m : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) := by linarith
      have hm_le : (m : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hlt2.le
      have h2 : (m : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) ≤
          (2 * (m₀ : ℝ)) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) :=
        mul_le_mul_of_nonneg_right hm_le hcas_nn
      have h3 : (m₀ : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) ≤
          (m₀ : ℝ) * (((r : ℝ) - 1) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr1 hcas_nn]
      linarith
    · -- Case `m = 2 * m₀`
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hr1 hcas_nn]
    · -- Case `2 * m₀ < m ≤ r * m₀`: apply concavity to `(m₀, 2 m₀, m)`!
      have hconc := S.ground_energy_concave hm₀ (show m₀ < 2 * m₀ by omega) hgt2
      have hm_r : (m : ℝ) - (m₀ : ℝ) ≤ ((r : ℝ) - 1) * (m₀ : ℝ) := by
        have : (m : ℝ) ≤ (r : ℝ) * (m₀ : ℝ) := by exact_mod_cast hm_hi
        linarith
      push_cast at hconc
      have h1 : (m₀ : ℝ) * S.E₀ m - (m : ℝ) * S.E₀ m₀ ≤
          ((m : ℝ) - (m₀ : ℝ)) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) := by linarith
      have h2 := mul_le_mul_of_nonneg_right hm_r hcas_nn
      linarith

/-- **Exact Single-Box Full-Window Collapse (`casimir_full_window_collapse`)**:
Collapses the ENTIRE spatial window `m ∈ [m₀, r * m₀]` at `b₀` to just `X_τ(m₀, b₀)` and the
single Casimir shift `E₀(2 m₀) - 2 E₀(m₀)` (NO partition functions on any `L > L₀`!):
`X_τ(m, b₀) ≤ r * X_τ(m₀, b₀) + (r - 1) * b₀ * (E₀(2 m₀) - 2 E₀(m₀))`. -/
theorem SpinChain2D.casimir_full_window_collapse {m₀ m r b₀ : ℕ}
    (hm₀ : 1 ≤ m₀) (hr : 2 ≤ r) (hb₀ : 1 ≤ b₀) (hm_lo : m₀ ≤ m) (hm_hi : m ≤ r * m₀) :
    S.Xtau m b₀ ≤
      (r : ℝ) * S.Xtau m₀ b₀ + ((r : ℝ) - 1) * (b₀ : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
  have hsub := SpinChain2D.subadditive_Z S hm₀ hm_lo hb₀
  have hcas := SpinChain2D.ground_energy_casimir_upper S hm₀ hr hm_lo hm_hi
  have hrat_le : (m : ℝ) / (m₀ : ℝ) ≤ (r : ℝ) :=
    (div_le_iff₀ hm₀_pos).mpr (by exact_mod_cast hm_hi)
  have hXt_nn := S.Xtau_nonneg hm₀ hb₀
  have hb₀_nn : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg b₀
  have hXt_eq : S.Xtau m b₀ = Z m b₀ + (b₀ : ℝ) * S.E₀ m := rfl
  have hXt0_eq : S.Xtau m₀ b₀ = Z m₀ b₀ + (b₀ : ℝ) * S.E₀ m₀ := rfl
  have h1 : S.Xtau m b₀ ≤
      ((m : ℝ) / (m₀ : ℝ)) * S.Xtau m₀ b₀ +
        (b₀ : ℝ) * (S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀) := by
    rw [hXt_eq, hXt0_eq]
    linarith
  have h2 := mul_le_mul_of_nonneg_right hrat_le hXt_nn
  have h3 := mul_le_mul_of_nonneg_left hcas hb₀_nn
  linarith

/-- **UNIVERSAL 4-CORNER CROSS-AXIS SPATIAL GROWTH THEOREM (`four_corner_space_grow`)**:
For EVERY `SpinChain2D`, EVERY `1 ≤ m₁ < m₂ ≤ m₃`, and EVERY `1 ≤ b₁, b₂`:
`X_τ(m₃, b₁) ≤ (m₃/m₂) X_τ(m₂, b₁) + (b₁/b₂) * ((m₃ - m₂)/(m₂ - m₁)) * ((m₁/m₂) X_τ(m₂, b₂) + X_x(m₁, b₂))`.
Strictly generalizes Track 1's `dual_space_grow` (which is the `b₂ = b₁` special case), cutting
the leading `X_τ(m₂, b₁)` coefficient to the exact extensive scaling limit `m₃ / m₂`! -/
theorem SpinChain2D.four_corner_space_grow {m₁ m₂ m₃ b₁ b₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ ≤ m₃) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    S.Xtau m₃ b₁ ≤
      ((m₃ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₁ +
        ((b₁ : ℝ) / (b₂ : ℝ)) * (((m₃ : ℝ) - m₂) / ((m₂ : ℝ) - m₁)) *
          (((m₁ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₂ + S.Xx m₁ b₂) := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · have hm₂_ne : (m₂ : ℝ) ≠ 0 := by exact_mod_cast (show m₂ ≠ 0 by omega)
    simp [div_self hm₂_ne]
  have hm₂ : 1 ≤ m₂ := by omega
  have hm₃ : 1 ≤ m₃ := by omega
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 0 < b₂ by omega)
  have h21_pos : (0 : ℝ) < (m₂ : ℝ) - m₁ := sub_pos.mpr (by exact_mod_cast h12)
  have h32_nn : (0 : ℝ) ≤ (m₃ : ℝ) - m₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hconc := S.ground_energy_concave hm₁ h12 h23_lt
  let α : ℝ := ((b₁ : ℝ) / (b₂ : ℝ)) * (((m₃ : ℝ) - m₂) / ((m₂ : ℝ) - m₁))
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    have hb₁_nn : (0 : ℝ) ≤ (b₁ : ℝ) := Nat.cast_nonneg b₁
    exact mul_nonneg (div_nonneg hb₁_nn hb₂_pos.le) (div_nonneg h32_nn h21_pos.le)
  have hEq : ∀ m b, S.Xtau m b - (b : ℝ) * S.E₀ m = S.Xx m b + (m : ℝ) * S.cx b := fun m b => by
    unfold SpinChain2D.Xtau SpinChain2D.Xx; ring
  have h_m3_b1 := hEq m₃ b₁
  have h_m2_b1 := hEq m₂ b₁
  have h_m1_b2 := hEq m₁ b₂
  have h_m2_b2 := hEq m₂ b₂
  -- Exact cancellation of `cx b₁` and `cx b₂`, leaving `(b₁ / (m₂ - m₁)) * concavity(E₀)`!
  have hmaster :
      (S.Xtau m₃ b₁ - ((m₃ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₁ +
        α * S.Xtau m₁ b₂ - α * ((m₁ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₂) -
      (S.Xx m₃ b₁ - ((m₃ : ℝ) / (m₂ : ℝ)) * S.Xx m₂ b₁ +
        α * S.Xx m₁ b₂ - α * ((m₁ : ℝ) / (m₂ : ℝ)) * S.Xx m₂ b₂) =
      -((b₁ : ℝ) / ((m₂ : ℝ) - m₁)) *
        (((m₃ : ℝ) - m₁) * S.E₀ m₂ - (((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃)) := by
    have hc1 : (S.Xtau m₃ b₁ - (b₁ : ℝ) * S.E₀ m₃) - ((m₃ : ℝ) / (m₂ : ℝ)) * (S.Xtau m₂ b₁ - (b₁ : ℝ) * S.E₀ m₂) =
        (S.Xx m₃ b₁ + (m₃ : ℝ) * S.cx b₁) - ((m₃ : ℝ) / (m₂ : ℝ)) * (S.Xx m₂ b₁ + (m₂ : ℝ) * S.cx b₁) := by
      rw [h_m3_b1, h_m2_b1]
    have hc2 : α * (S.Xtau m₁ b₂ - (b₂ : ℝ) * S.E₀ m₁) - α * ((m₁ : ℝ) / (m₂ : ℝ)) * (S.Xtau m₂ b₂ - (b₂ : ℝ) * S.E₀ m₂) =
        α * (S.Xx m₁ b₂ + (m₁ : ℝ) * S.cx b₂) - α * ((m₁ : ℝ) / (m₂ : ℝ)) * (S.Xx m₂ b₂ + (m₂ : ℝ) * S.cx b₂) := by
      rw [h_m1_b2, h_m2_b2]
    have hcx1 : (m₃ : ℝ) * S.cx b₁ - ((m₃ : ℝ) / (m₂ : ℝ)) * ((m₂ : ℝ) * S.cx b₁) = 0 := by
      field_simp [hm₂_pos.ne']; ring
    have hcx2 : α * ((m₁ : ℝ) * S.cx b₂) - α * ((m₁ : ℝ) / (m₂ : ℝ)) * ((m₂ : ℝ) * S.cx b₂) = 0 := by
      field_simp [hm₂_pos.ne']; ring
    have hE_comb :
        (b₁ : ℝ) * S.E₀ m₃ - ((m₃ : ℝ) / (m₂ : ℝ)) * ((b₁ : ℝ) * S.E₀ m₂) +
          α * ((b₂ : ℝ) * S.E₀ m₁) - α * ((m₁ : ℝ) / (m₂ : ℝ)) * ((b₂ : ℝ) * S.E₀ m₂) =
        -((b₁ : ℝ) / ((m₂ : ℝ) - m₁)) *
          (((m₃ : ℝ) - m₁) * S.E₀ m₂ - (((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃)) := by
      dsimp only [α]
      field_simp [hm₂_pos.ne', hb₂_pos.ne', h21_pos.ne']
      ring
    linarith
  have hconc_le :
      -((b₁ : ℝ) / ((m₂ : ℝ) - m₁)) *
        (((m₃ : ℝ) - m₁) * S.E₀ m₂ - (((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃)) ≤ 0 := by
    have h1 : 0 ≤ (b₁ : ℝ) / ((m₂ : ℝ) - m₁) := div_nonneg (Nat.cast_nonneg b₁) h21_pos.le
    have h2 : 0 ≤ ((m₃ : ℝ) - m₁) * S.E₀ m₂ - (((m₃ : ℝ) - m₂) * S.E₀ m₁ + ((m₂ : ℝ) - m₁) * S.E₀ m₃) :=
      sub_nonneg.mpr hconc
    nlinarith
  have hXx_anti := S.Xx_anti hm₂ h23 hb₁
  have hXx2_nn := S.Xx_nonneg hm₂ hb₁
  have hrat_ge : (1 : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := (one_le_div hm₂_pos).mpr (by exact_mod_cast h23)
  have hXx_drop : S.Xx m₃ b₁ - ((m₃ : ℝ) / (m₂ : ℝ)) * S.Xx m₂ b₁ ≤ 0 := by nlinarith
  have hXt1_nn : 0 ≤ α * S.Xtau m₁ b₂ := mul_nonneg hα_nn (S.Xtau_nonneg hm₁ hb₂)
  have hXx2_b2_nn : 0 ≤ α * ((m₁ : ℝ) / (m₂ : ℝ)) * S.Xx m₂ b₂ :=
    mul_nonneg (mul_nonneg hα_nn (div_nonneg (Nat.cast_nonneg m₁) hm₂_pos.le)) (S.Xx_nonneg hm₂ hb₂)
  change S.Xtau m₃ b₁ ≤ ((m₃ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₁ +
    α * (((m₁ : ℝ) / (m₂ : ℝ)) * S.Xtau m₂ b₂ + S.Xx m₁ b₂)
  linarith

/-- **UNIVERSAL 4-CORNER CROSS-AXIS TEMPORAL GROWTH THEOREM (`four_corner_time_grow`)**:
Exact space-time dual of `four_corner_space_grow`! For EVERY `SpinChain2D`, EVERY
`1 ≤ m₁, m₂`, and EVERY `1 ≤ b₁ < b₂ ≤ b₃`:
`X_x(m₁, b₃) ≤ (b₃/b₂) X_x(m₁, b₂) + (m₁/m₂) * ((b₃ - b₂)/(b₂ - b₁)) * ((b₁/b₂) X_x(m₂, b₂) + X_τ(m₂, b₁))`. -/
theorem SpinChain2D.four_corner_time_grow {m₁ m₂ b₁ b₂ b₃ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hb₁ : 1 ≤ b₁) (h12 : b₁ < b₂) (h23 : b₂ ≤ b₃) :
    S.Xx m₁ b₃ ≤
      ((b₃ : ℝ) / (b₂ : ℝ)) * S.Xx m₁ b₂ +
        ((m₁ : ℝ) / (m₂ : ℝ)) * (((b₃ : ℝ) - b₂) / ((b₂ : ℝ) - b₁)) *
          (((b₁ : ℝ) / (b₂ : ℝ)) * S.Xx m₂ b₂ + S.Xtau m₂ b₁) := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · have hb₂_ne : (b₂ : ℝ) ≠ 0 := by exact_mod_cast (show b₂ ≠ 0 by omega)
    simp [div_self hb₂_ne]
  have hb₂ : 1 ≤ b₂ := by omega
  have hb₃ : 1 ≤ b₃ := by omega
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 0 < b₂ by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
  have h21_pos : (0 : ℝ) < (b₂ : ℝ) - b₁ := sub_pos.mpr (by exact_mod_cast h12)
  have h32_nn : (0 : ℝ) ≤ (b₃ : ℝ) - b₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hconv := S.spatial_top_convex hb₁ h12 h23_lt
  let β : ℝ := ((m₁ : ℝ) / (m₂ : ℝ)) * (((b₃ : ℝ) - b₂) / ((b₂ : ℝ) - b₁))
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg m₁) hm₂_pos.le) (div_nonneg h32_nn h21_pos.le)
  have hEq : ∀ m b, S.Xx m b + (m : ℝ) * S.cx b = S.Xtau m b - (b : ℝ) * S.E₀ m := fun m b => by
    unfold SpinChain2D.Xtau SpinChain2D.Xx; ring
  have h_m1_b3 := hEq m₁ b₃
  have h_m1_b2 := hEq m₁ b₂
  have h_m2_b1 := hEq m₂ b₁
  have h_m2_b2 := hEq m₂ b₂
  have hmaster :
      (S.Xx m₁ b₃ - ((b₃ : ℝ) / (b₂ : ℝ)) * S.Xx m₁ b₂ +
        β * S.Xx m₂ b₁ - β * ((b₁ : ℝ) / (b₂ : ℝ)) * S.Xx m₂ b₂) -
      (S.Xtau m₁ b₃ - ((b₃ : ℝ) / (b₂ : ℝ)) * S.Xtau m₁ b₂ +
        β * S.Xtau m₂ b₁ - β * ((b₁ : ℝ) / (b₂ : ℝ)) * S.Xtau m₂ b₂) =
      -((m₁ : ℝ) / ((b₂ : ℝ) - b₁)) *
        ((((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) - ((b₃ : ℝ) - b₁) * S.cx b₂) := by
    have hc1 : (S.Xx m₁ b₃ + (m₁ : ℝ) * S.cx b₃) - ((b₃ : ℝ) / (b₂ : ℝ)) * (S.Xx m₁ b₂ + (m₁ : ℝ) * S.cx b₂) =
        (S.Xtau m₁ b₃ - (b₃ : ℝ) * S.E₀ m₁) - ((b₃ : ℝ) / (b₂ : ℝ)) * (S.Xtau m₁ b₂ - (b₂ : ℝ) * S.E₀ m₁) := by
      rw [h_m1_b3, h_m1_b2]
    have hc2 : β * (S.Xx m₂ b₁ + (m₂ : ℝ) * S.cx b₁) - β * ((b₁ : ℝ) / (b₂ : ℝ)) * (S.Xx m₂ b₂ + (m₂ : ℝ) * S.cx b₂) =
        β * (S.Xtau m₂ b₁ - (b₁ : ℝ) * S.E₀ m₂) - β * ((b₁ : ℝ) / (b₂ : ℝ)) * (S.Xtau m₂ b₂ - (b₂ : ℝ) * S.E₀ m₂) := by
      rw [h_m2_b1, h_m2_b2]
    have hE1 : (b₃ : ℝ) * S.E₀ m₁ - ((b₃ : ℝ) / (b₂ : ℝ)) * ((b₂ : ℝ) * S.E₀ m₁) = 0 := by
      field_simp [hb₂_pos.ne']; ring
    have hE2 : β * ((b₁ : ℝ) * S.E₀ m₂) - β * ((b₁ : ℝ) / (b₂ : ℝ)) * ((b₂ : ℝ) * S.E₀ m₂) = 0 := by
      field_simp [hb₂_pos.ne']; ring
    have hcx_comb :
        -((m₁ : ℝ) * S.cx b₃) + ((b₃ : ℝ) / (b₂ : ℝ)) * ((m₁ : ℝ) * S.cx b₂) -
          β * ((m₂ : ℝ) * S.cx b₁) + β * ((b₁ : ℝ) / (b₂ : ℝ)) * ((m₂ : ℝ) * S.cx b₂) =
        -((m₁ : ℝ) / ((b₂ : ℝ) - b₁)) *
          ((((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) - ((b₃ : ℝ) - b₁) * S.cx b₂) := by
      dsimp only [β]
      field_simp [hb₂_pos.ne', hm₂_pos.ne', h21_pos.ne']
      ring
    linarith
  have hconv_le :
      -((m₁ : ℝ) / ((b₂ : ℝ) - b₁)) *
        ((((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) - ((b₃ : ℝ) - b₁) * S.cx b₂) ≤ 0 := by
    have h1 : 0 ≤ (m₁ : ℝ) / ((b₂ : ℝ) - b₁) := div_nonneg (Nat.cast_nonneg m₁) h21_pos.le
    have h2 : 0 ≤ (((b₃ : ℝ) - b₂) * S.cx b₁ + ((b₂ : ℝ) - b₁) * S.cx b₃) - ((b₃ : ℝ) - b₁) * S.cx b₂ :=
      sub_nonneg.mpr hconv
    nlinarith
  have hXt_anti := S.Xtau_anti hm₁ hb₂ h23
  have hXt2_nn := S.Xtau_nonneg hm₁ hb₂
  have hrat_ge : (1 : ℝ) ≤ (b₃ : ℝ) / (b₂ : ℝ) := (one_le_div hb₂_pos).mpr (by exact_mod_cast h23)
  have hXt_drop : S.Xtau m₁ b₃ - ((b₃ : ℝ) / (b₂ : ℝ)) * S.Xtau m₁ b₂ ≤ 0 := by nlinarith
  have hXx1_nn : 0 ≤ β * S.Xx m₂ b₁ := mul_nonneg hβ_nn (S.Xx_nonneg hm₂ hb₁)
  have hXt2_m2_nn : 0 ≤ β * ((b₁ : ℝ) / (b₂ : ℝ)) * S.Xtau m₂ b₂ :=
    mul_nonneg (mul_nonneg hβ_nn (div_nonneg (Nat.cast_nonneg b₁) hb₂_pos.le)) (S.Xtau_nonneg hm₂ hb₂)
  change S.Xx m₁ b₃ ≤ ((b₃ : ℝ) / (b₂ : ℝ)) * S.Xx m₁ b₂ +
    β * (((b₁ : ℝ) / (b₂ : ℝ)) * S.Xx m₂ b₂ + S.Xtau m₂ b₁)
  linarith

/-! ## 3. Complete 1+1D 4-Corner Cross-Axis Bootstraps (`x₀ ≤ 1/6` at `r=3`, `x₀ ≤ 1/4` at `r=4`) -/

private lemma phi_mono {s : ℕ} {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    log (1 + (exp u - 1) ^ s) ≤ log (1 + (exp v - 1) ^ s) := by
  have hu_e : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp hu0)
  have huv_e : exp u - 1 ≤ exp v - 1 := by linarith [exp_le_exp.mpr huv]
  have hpow := pow_le_pow_left₀ hu_e huv_e s
  exact log_le_log (by positivity) (by linarith)

/-- **1+1D 4-Corner Cross-Axis Bootstrap on `[1, 3]` (`dual_4corner_bootstrap_32`)**:
On the EXACT SAME `[m₀, 3 m₀]` / `[b₀, 3 b₀]` window as Track 1's `dual_post_squaring_bootstrap_32`
(which required `x₀ ≤ 1/9`), our 4-Corner Cross-Axis Theorem improves the certified threshold to
**`x₀ ≤ 1/6`** (`1.50×` stronger in Lean, with contraction constant `26/5`), certifying uniformly
for EVERY `m ≥ m₀` and `b ≥ b₀`:
`r_τ(m, i)^{b₀} ≤ (26/5) * x₀ ≤ 13/15` and `r_x(b, j)^{m₀} ≤ (26/5) * x₀ ≤ 13/15`! -/
theorem SpinChain2D.dual_4corner_bootstrap_32 {m₀ b₀ : ℕ} {x₀ : ℝ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀) (hx₀_nn : 0 ≤ x₀) (hx₀ : x₀ ≤ 1 / 6)
    (hinit_tau : ∀ m, m₀ ≤ m → m ≤ 3 * m₀ → S.Xtau m b₀ ≤ x₀)
    (hinit_x : ∀ b, b₀ ≤ b → b ≤ 3 * b₀ → S.Xx m₀ b ≤ x₀) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ (26 / 5 : ℝ) * x₀) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ (26 / 5 : ℝ) * x₀) := by
  -- Helper: `exp x - 1 ≤ (11/10) * x` on `[0, 1/6]` via `convexOn_exp`!
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 6 → exp x - 1 ≤ (11 / 10 : ℝ) * x := by
    intro x hx0 hx6
    have h96 : (95 / 96 : ℝ) ^ 16 ≤ exp (-(1 / 6 : ℝ)) := by
      calc (95 / 96 : ℝ) ^ 16 ≤ (exp (-(1 / 96 : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 96 : ℝ))]) 16
        _ = exp (-(1 / 6 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hexp6 : exp (1 / 6 : ℝ) ≤ 71 / 60 := by
      have hmul := mul_le_mul_of_nonneg_right h96 (exp_pos (1 / 6 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
      have hnum : (1 : ℝ) ≤ (95 / 96 : ℝ) ^ 16 * (71 / 60 : ℝ) := by norm_num
      have hpos : (0 : ℝ) < (95 / 96 : ℝ) ^ 16 := by positivity
      exact le_of_mul_le_mul_left (hmul.trans hnum) hpos
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 6 : ℝ))
      (show 0 ≤ 1 - 6 * x by linarith) (show 0 ≤ 6 * x by linarith) (by ring)
    have harg : (1 - 6 * x) • (0 : ℝ) + (6 * x) • (1 / 6 : ℝ) = x := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (6 * x) * exp (1 / 6 : ℝ) ≤ (6 * x) * (71 / 60 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp6 (by linarith)
    linarith
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 6 →
      4 * log (1 + (exp x - 1) ^ 2) + (4 / 3 : ℝ) * log (1 + (exp x - 1) ^ 3) ≤
        (26 / 5 : ℝ) * x ^ 2 := by
    intro x hx0 hx6
    have he := hexp_lin x hx0 hx6
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have h2 : (exp x - 1) ^ 2 ≤ ((11 / 10 : ℝ) * x) ^ 2 := pow_le_pow_left₀ he_nn he 2
    have h3 : (exp x - 1) ^ 3 ≤ ((11 / 10 : ℝ) * x) ^ 3 := pow_le_pow_left₀ he_nn he 3
    have hl2 := log_one_add_le (pow_nonneg he_nn 2)
    have hl3 := log_one_add_le (pow_nonneg he_nn 3)
    have hx3 : x ^ 3 ≤ (1 / 6 : ℝ) * x ^ 2 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hx6 (sq_nonneg x)
    have h2' : ((11 / 10 : ℝ) * x) ^ 2 = (121 / 100 : ℝ) * x ^ 2 := by ring
    have h3' : ((11 / 10 : ℝ) * x) ^ 3 = (1331 / 1000 : ℝ) * x ^ 3 := by ring
    linarith only [h2, h3, hl2, hl3, hx3, h2', h3', sq_nonneg x]
  let C : ℝ := 26 / 5
  let y : ℕ → ℝ := fun j => (C * x₀) ^ (2 ^ j) / C
  have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ 1 / 6 := by
    intro j
    dsimp only [y, C]
    have hCx_nn : 0 ≤ (26 / 5 : ℝ) * x₀ := by linarith
    have hCx_le : (26 / 5 : ℝ) * x₀ ≤ 13 / 15 := by linarith
    have hpow : ((26 / 5 : ℝ) * x₀) ^ (2 ^ j) ≤ 13 / 15 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      calc ((26 / 5 : ℝ) * x₀) ^ (2 ^ j) ≤ (13 / 15 : ℝ) ^ (2 ^ j) := pow_le_pow_left₀ hCx_nn hCx_le _
        _ ≤ (13 / 15 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
        _ = 13 / 15 := pow_one _
    exact ⟨by positivity, by linarith⟩
  have hind : ∀ j : ℕ,
      (∀ m, 2 ^ j * m₀ ≤ m → m ≤ 3 * (2 ^ j * m₀) → S.Xtau m (2 ^ j * b₀) ≤ y j) ∧
      (∀ b, 2 ^ j * b₀ ≤ b → b ≤ 3 * (2 ^ j * b₀) → S.Xx (2 ^ j * m₀) b ≤ y j) := by
    intro j
    induction j with
    | zero =>
      have hy0 : y 0 = x₀ := by dsimp only [y, C]; ring
      rw [hy0]; simpa using ⟨hinit_tau, hinit_x⟩
    | succ j ih =>
      set mj := 2 ^ j * m₀
      set bj := 2 ^ j * b₀
      have hmj : 1 ≤ mj := Nat.mul_pos (by positivity) hm₀
      have hbj : 1 ≤ bj := Nat.mul_pos (by positivity) hb₀
      have hnext_m : 2 ^ (j + 1) * m₀ = 2 * mj := by dsimp only [mj]; ring
      have hnext_b : 2 ^ (j + 1) * b₀ = 2 * bj := by dsimp only [bj]; ring
      have hyj := hy_bound j
      have hphi2_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 2) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 2])
      have hphi3_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 3) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 3])
      have hy_step : 4 * log (1 + (exp (y j) - 1) ^ 2) +
          (4 / 3 : ℝ) * log (1 + (exp (y j) - 1) ^ 3) ≤ y (j + 1) := by
        have hq := hstep_quad (y j) hyj.1 hyj.2
        have heq : C * (y j) ^ 2 = y (j + 1) := by
          dsimp only [y, C]
          rw [show 2 ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ], pow_mul]; ring
        dsimp only [C] at heq
        linarith
      rw [hnext_m, hnext_b]
      constructor
      · intro m hm_lo hm_hi
        by_cases hmid : m ≤ 3 * mj
        · have h1 := (S.Xtau_power (m := m) (b := bj) (s := 2) (by omega) hbj (by norm_num)).trans
            (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 m (by omega) hmid))
          linarith
        · -- 4-Corner Cross-Axis grow with `(m₁=2mj, m₂=3mj, m₃=m, b₁=2bj, b₂=3bj)`!
          have hfc := SpinChain2D.four_corner_space_grow S (m₁ := 2 * mj) (m₂ := 3 * mj) (m₃ := m)
            (b₁ := 2 * bj) (b₂ := 3 * bj) (by omega) (by omega) (by omega) (by omega) (by omega)
          have ht2 : S.Xtau (3 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (3 * mj) (by omega) le_rfl))
          have ht3 : S.Xtau (3 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 3) :=
            (S.Xtau_power (s := 3) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (3 * mj) (by omega) le_rfl))
          have hx2 : S.Xx (2 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (3 * bj) (by omega) le_rfl))
          have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
          have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
          have hc_m : (m : ℝ) / ((3 * mj : ℕ) : ℝ) ≤ 2 := by
            push_cast; rw [div_le_iff₀ (by positivity)]
            have : (m : ℝ) ≤ 6 * (mj : ℝ) := by exact_mod_cast (show m ≤ 6 * mj by omega)
            linarith
          have hc_b : ((2 * bj : ℕ) : ℝ) / ((3 * bj : ℕ) : ℝ) = 2 / 3 := by
            push_cast; field_simp [hbj_pos.ne']
          have hc_12 : ((2 * mj : ℕ) : ℝ) / ((3 * mj : ℕ) : ℝ) = 2 / 3 := by
            push_cast; field_simp [hmj_pos.ne']
          have hc_diff : ((m : ℝ) - ((3 * mj : ℕ) : ℝ)) / (((3 * mj : ℕ) : ℝ) - ((2 * mj : ℕ) : ℝ)) ≤ 3 := by
            push_cast
            have hden : 3 * (mj : ℝ) - 2 * (mj : ℝ) = (mj : ℝ) := by ring
            rw [hden, div_le_iff₀ hmj_pos]
            have : (m : ℝ) ≤ 6 * (mj : ℝ) := by exact_mod_cast (show m ≤ 6 * mj by omega)
            linarith
          rw [hc_b, hc_12] at hfc
          have hterm1 : (m : ℝ) / ((3 * mj : ℕ) : ℝ) * S.Xtau (3 * mj) (2 * bj) ≤
              2 * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn := S.Xtau_nonneg (show 1 ≤ 3 * mj by omega) (show 1 ≤ 2 * bj by omega)
            calc (m : ℝ) / ((3 * mj : ℕ) : ℝ) * S.Xtau (3 * mj) (2 * bj)
                ≤ 2 * S.Xtau (3 * mj) (2 * bj) := mul_le_mul_of_nonneg_right hc_m hnn
              _ ≤ 2 * log (1 + (exp (y j) - 1) ^ 2) := by linarith
          have hinner_le : (2 / 3 : ℝ) * S.Xtau (3 * mj) (3 * bj) + S.Xx (2 * mj) (3 * bj) ≤
              (2 / 3 : ℝ) * log (1 + (exp (y j) - 1) ^ 3) + log (1 + (exp (y j) - 1) ^ 2) := by
            linarith
          have hinner_nn : 0 ≤ (2 / 3 : ℝ) * S.Xtau (3 * mj) (3 * bj) + S.Xx (2 * mj) (3 * bj) :=
            add_nonneg (mul_nonneg (by norm_num) (S.Xtau_nonneg (by omega) (by omega)))
              (S.Xx_nonneg (by omega) (by omega))
          have hcoef_le : (2 / 3 : ℝ) * (((m : ℝ) - ((3 * mj : ℕ) : ℝ)) /
              (((3 * mj : ℕ) : ℝ) - ((2 * mj : ℕ) : ℝ))) ≤ 2 := by linarith
          have hterm2 : (2 / 3 : ℝ) * (((m : ℝ) - ((3 * mj : ℕ) : ℝ)) /
              (((3 * mj : ℕ) : ℝ) - ((2 * mj : ℕ) : ℝ))) *
              ((2 / 3 : ℝ) * S.Xtau (3 * mj) (3 * bj) + S.Xx (2 * mj) (3 * bj)) ≤
              2 * ((2 / 3 : ℝ) * log (1 + (exp (y j) - 1) ^ 3) + log (1 + (exp (y j) - 1) ^ 2)) := by
            calc _ ≤ 2 * ((2 / 3 : ℝ) * S.Xtau (3 * mj) (3 * bj) + S.Xx (2 * mj) (3 * bj)) :=
                  mul_le_mul_of_nonneg_right hcoef_le hinner_nn
              _ ≤ _ := by linarith
          linarith
      · intro b hb_lo hb_hi
        by_cases hmid : b ≤ 3 * bj
        · have h1 := (S.Xx_power (m := mj) (b := b) (s := 2) hmj (by omega) (by norm_num)).trans
            (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 b (by omega) hmid))
          linarith
        · -- Dual 4-Corner Cross-Axis grow with `(m₁=2mj, m₂=3mj, b₁=2bj, b₂=3bj, b₃=b)`!
          have hfc := SpinChain2D.four_corner_time_grow S (m₁ := 2 * mj) (m₂ := 3 * mj)
            (b₁ := 2 * bj) (b₂ := 3 * bj) (b₃ := b) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hx2 : S.Xx (2 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (3 * bj) (by omega) le_rfl))
          have hx3 : S.Xx (3 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 3) :=
            (S.Xx_power (s := 3) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (3 * bj) (by omega) le_rfl))
          have ht2 : S.Xtau (3 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (3 * mj) (by omega) le_rfl))
          have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
          have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
          have hc_b : (b : ℝ) / ((3 * bj : ℕ) : ℝ) ≤ 2 := by
            push_cast; rw [div_le_iff₀ (by positivity)]
            have : (b : ℝ) ≤ 6 * (bj : ℝ) := by exact_mod_cast (show b ≤ 6 * bj by omega)
            linarith
          have hc_m : ((2 * mj : ℕ) : ℝ) / ((3 * mj : ℕ) : ℝ) = 2 / 3 := by
            push_cast; field_simp [hmj_pos.ne']
          have hc_12 : ((2 * bj : ℕ) : ℝ) / ((3 * bj : ℕ) : ℝ) = 2 / 3 := by
            push_cast; field_simp [hbj_pos.ne']
          have hc_diff : ((b : ℝ) - ((3 * bj : ℕ) : ℝ)) / (((3 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ)) ≤ 3 := by
            push_cast
            have hden : 3 * (bj : ℝ) - 2 * (bj : ℝ) = (bj : ℝ) := by ring
            rw [hden, div_le_iff₀ hbj_pos]
            have : (b : ℝ) ≤ 6 * (bj : ℝ) := by exact_mod_cast (show b ≤ 6 * bj by omega)
            linarith
          rw [hc_m, hc_12] at hfc
          have hterm1 : (b : ℝ) / ((3 * bj : ℕ) : ℝ) * S.Xx (2 * mj) (3 * bj) ≤
              2 * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn := S.Xx_nonneg (show 1 ≤ 2 * mj by omega) (show 1 ≤ 3 * bj by omega)
            calc (b : ℝ) / ((3 * bj : ℕ) : ℝ) * S.Xx (2 * mj) (3 * bj)
                ≤ 2 * S.Xx (2 * mj) (3 * bj) := mul_le_mul_of_nonneg_right hc_b hnn
              _ ≤ 2 * log (1 + (exp (y j) - 1) ^ 2) := by linarith
          have hinner_le : (2 / 3 : ℝ) * S.Xx (3 * mj) (3 * bj) + S.Xtau (3 * mj) (2 * bj) ≤
              (2 / 3 : ℝ) * log (1 + (exp (y j) - 1) ^ 3) + log (1 + (exp (y j) - 1) ^ 2) := by
            linarith
          have hinner_nn : 0 ≤ (2 / 3 : ℝ) * S.Xx (3 * mj) (3 * bj) + S.Xtau (3 * mj) (2 * bj) :=
            add_nonneg (mul_nonneg (by norm_num) (S.Xx_nonneg (by omega) (by omega)))
              (S.Xtau_nonneg (by omega) (by omega))
          have hcoef_le : (2 / 3 : ℝ) * (((b : ℝ) - ((3 * bj : ℕ) : ℝ)) /
              (((3 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ))) ≤ 2 := by linarith
          have hterm2 : (2 / 3 : ℝ) * (((b : ℝ) - ((3 * bj : ℕ) : ℝ)) /
              (((3 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ))) *
              ((2 / 3 : ℝ) * S.Xx (3 * mj) (3 * bj) + S.Xtau (3 * mj) (2 * bj)) ≤
              2 * ((2 / 3 : ℝ) * log (1 + (exp (y j) - 1) ^ 3) + log (1 + (exp (y j) - 1) ^ 2)) := by
            calc _ ≤ 2 * ((2 / 3 : ℝ) * S.Xx (3 * mj) (3 * bj) + S.Xtau (3 * mj) (2 * bj)) :=
                  mul_le_mul_of_nonneg_right hcoef_le hinner_nn
              _ ≤ _ := by linarith
          linarith
  have hexp_y : ∀ j : ℕ, exp (y j) - 1 ≤ (C * x₀) ^ (2 ^ j) := by
    intro j
    have hyj := hy_bound j
    have h1 := hexp_lin (y j) hyj.1 hyj.2
    have h2 : (11 / 10 : ℝ) * y j ≤ (C * x₀) ^ (2 ^ j) := by
      dsimp only [y, C]
      have hpow_nn : 0 ≤ ((26 / 5 : ℝ) * x₀) ^ (2 ^ j) := by positivity
      linarith
    linarith
  constructor
  · intro m hm i
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := m / m₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)) (by decide)
    have hm_lo : 2 ^ j * m₀ ≤ m := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1; nlinarith
    have hm_hi : m ≤ 3 * (2 ^ j * m₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2; rw [pow_succ'] at hlt; nlinarith
    have hxm := (hind j).1 m hm_lo hm_hi
    have htr := S.tau_trace m (2 ^ j * b₀) (hm₀.trans hm) (Nat.mul_pos (by positivity) hb₀)
    have hterm : S.r_tau m i ^ (2 ^ j * b₀) ≤ exp (S.Xtau m (2 ^ j * b₀)) - 1 :=
      (htr.summable.le_tsum i fun k _ =>
        pow_nonneg (S.tau_ratios m (hm₀.trans hm) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_tau m i ^ b₀) ^ (2 ^ j) ≤ (C * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm b₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxm) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.tau_ratios m (hm₀.trans hm) i).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle
  · intro b hb j_idx
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := b / b₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hb)) (by decide)
    have hb_lo : 2 ^ j * b₀ ≤ b := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1; nlinarith
    have hb_hi : b ≤ 3 * (2 ^ j * b₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2; rw [pow_succ'] at hlt; nlinarith
    have hxb := (hind j).2 b hb_lo hb_hi
    have htr := S.x_trace (2 ^ j * m₀) b (Nat.mul_pos (by positivity) hm₀) (hb₀.trans hb)
    have hterm : S.r_x b j_idx ^ (2 ^ j * m₀) ≤ exp (S.Xx (2 ^ j * m₀) b) - 1 :=
      (htr.summable.le_tsum j_idx fun k _ =>
        pow_nonneg (S.x_ratios b (hb₀.trans hb) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_x b j_idx ^ m₀) ^ (2 ^ j) ≤ (C * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm m₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxb) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.x_ratios b (hb₀.trans hb) j_idx).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle

/-- **1+1D 4-Corner Cross-Axis Bootstrap on `[1, 4]` (`dual_4corner_bootstrap_42`)**:
With `(r = 4, s = 2, pivot g = 3)`, our 4-Corner Cross-Axis Theorem cuts the contraction map to
`2 φ₂(x) + 2 φ₃(x) + (3/2) φ₄(x) ≤ (18/5) x²` on `[0, 1/4]`, certifying a **uniform-in-`L`
spectral gap** from the clean rational threshold **`x₀ ≤ 1 / 4 = 0.25`** (`2.25×` over Track 1's
Lean `1/9`, `17.8×` over pre-squaring `0.01405`!), yielding `r_τ(m, i)^{b₀} ≤ (18/5) * x₀ ≤ 9/10`
for ALL `m ≥ m₀`! -/
theorem SpinChain2D.dual_4corner_bootstrap_42 {m₀ b₀ : ℕ} {x₀ : ℝ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀) (hx₀_nn : 0 ≤ x₀) (hx₀ : x₀ ≤ 1 / 4)
    (hinit_tau : ∀ m, m₀ ≤ m → m ≤ 4 * m₀ → S.Xtau m b₀ ≤ x₀)
    (hinit_x : ∀ b, b₀ ≤ b → b ≤ 4 * b₀ → S.Xx m₀ b ≤ x₀) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ (18 / 5 : ℝ) * x₀) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ (18 / 5 : ℝ) * x₀) := by
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 → exp x - 1 ≤ (23 / 20 : ℝ) * x := by
    intro x hx0 hx4
    have h64 : (63 / 64 : ℝ) ^ 16 ≤ exp (-(1 / 4 : ℝ)) := by
      calc (63 / 64 : ℝ) ^ 16 ≤ (exp (-(1 / 64 : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 64 : ℝ))]) 16
        _ = exp (-(1 / 4 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hexp4 : exp (1 / 4 : ℝ) ≤ 103 / 80 := by
      have hmul := mul_le_mul_of_nonneg_right h64 (exp_pos (1 / 4 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
      have hnum : (1 : ℝ) ≤ (63 / 64 : ℝ) ^ 16 * (103 / 80 : ℝ) := by norm_num
      have hpos : (0 : ℝ) < (63 / 64 : ℝ) ^ 16 := by positivity
      exact le_of_mul_le_mul_left (hmul.trans hnum) hpos
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 4 : ℝ))
      (show 0 ≤ 1 - 4 * x by linarith) (show 0 ≤ 4 * x by linarith) (by ring)
    have harg : (1 - 4 * x) • (0 : ℝ) + (4 * x) • (1 / 4 : ℝ) = x := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (4 * x) * exp (1 / 4 : ℝ) ≤ (4 * x) * (103 / 80 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp4 (by linarith)
    linarith
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      2 * log (1 + (exp x - 1) ^ 2) + 2 * log (1 + (exp x - 1) ^ 3) +
        (3 / 2 : ℝ) * log (1 + (exp x - 1) ^ 4) ≤ (18 / 5 : ℝ) * x ^ 2 := by
    intro x hx0 hx4
    have he := hexp_lin x hx0 hx4
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have h2 : (exp x - 1) ^ 2 ≤ ((23 / 20 : ℝ) * x) ^ 2 := pow_le_pow_left₀ he_nn he 2
    have h3 : (exp x - 1) ^ 3 ≤ ((23 / 20 : ℝ) * x) ^ 3 := pow_le_pow_left₀ he_nn he 3
    have h4 : (exp x - 1) ^ 4 ≤ ((23 / 20 : ℝ) * x) ^ 4 := pow_le_pow_left₀ he_nn he 4
    have hl2 := log_one_add_le (pow_nonneg he_nn 2)
    have hl3 := log_one_add_le (pow_nonneg he_nn 3)
    have hl4 := log_one_add_le (pow_nonneg he_nn 4)
    have hx3 : x ^ 3 ≤ (1 / 4 : ℝ) * x ^ 2 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hx4 (sq_nonneg x)
    have hx4' : x ^ 4 ≤ (1 / 16 : ℝ) * x ^ 2 := by
      have hsq : x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx4 2
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]
      calc x ^ 2 * x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
        _ = (1 / 16 : ℝ) * x ^ 2 := by ring
    have h2' : ((23 / 20 : ℝ) * x) ^ 2 = (529 / 400 : ℝ) * x ^ 2 := by ring
    have h3' : ((23 / 20 : ℝ) * x) ^ 3 = (12167 / 8000 : ℝ) * x ^ 3 := by ring
    have h4' : ((23 / 20 : ℝ) * x) ^ 4 = (279841 / 160000 : ℝ) * x ^ 4 := by ring
    linarith only [h2, h3, h4, hl2, hl3, hl4, hx3, hx4', h2', h3', h4', sq_nonneg x]
  let C : ℝ := 18 / 5
  let y : ℕ → ℝ := fun j => (C * x₀) ^ (2 ^ j) / C
  have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ 1 / 4 := by
    intro j
    dsimp only [y, C]
    have hCx_nn : 0 ≤ (18 / 5 : ℝ) * x₀ := by linarith
    have hCx_le : (18 / 5 : ℝ) * x₀ ≤ 9 / 10 := by linarith
    have hpow : ((18 / 5 : ℝ) * x₀) ^ (2 ^ j) ≤ 9 / 10 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      calc ((18 / 5 : ℝ) * x₀) ^ (2 ^ j) ≤ (9 / 10 : ℝ) ^ (2 ^ j) := pow_le_pow_left₀ hCx_nn hCx_le _
        _ ≤ (9 / 10 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
        _ = 9 / 10 := pow_one _
    exact ⟨by positivity, by linarith⟩
  have hind : ∀ j : ℕ,
      (∀ m, 2 ^ j * m₀ ≤ m → m ≤ 4 * (2 ^ j * m₀) → S.Xtau m (2 ^ j * b₀) ≤ y j) ∧
      (∀ b, 2 ^ j * b₀ ≤ b → b ≤ 4 * (2 ^ j * b₀) → S.Xx (2 ^ j * m₀) b ≤ y j) := by
    intro j
    induction j with
    | zero =>
      have hy0 : y 0 = x₀ := by dsimp only [y, C]; ring
      rw [hy0]; simpa using ⟨hinit_tau, hinit_x⟩
    | succ j ih =>
      set mj := 2 ^ j * m₀
      set bj := 2 ^ j * b₀
      have hmj : 1 ≤ mj := Nat.mul_pos (by positivity) hm₀
      have hbj : 1 ≤ bj := Nat.mul_pos (by positivity) hb₀
      have hnext_m : 2 ^ (j + 1) * m₀ = 2 * mj := by dsimp only [mj]; ring
      have hnext_b : 2 ^ (j + 1) * b₀ = 2 * bj := by dsimp only [bj]; ring
      have hyj := hy_bound j
      have hphi2_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 2) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 2])
      have hphi3_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 3) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 3])
      have hphi4_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 4) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 4])
      have hy_step : 2 * log (1 + (exp (y j) - 1) ^ 2) + 2 * log (1 + (exp (y j) - 1) ^ 3) +
          (3 / 2 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) ≤ y (j + 1) := by
        have hq := hstep_quad (y j) hyj.1 hyj.2
        have heq : C * (y j) ^ 2 = y (j + 1) := by
          dsimp only [y, C]
          rw [show 2 ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ], pow_mul]; ring
        dsimp only [C] at heq
        linarith
      rw [hnext_m, hnext_b]
      constructor
      · intro m hm_lo hm_hi
        by_cases hmid : m ≤ 4 * mj
        · have h1 := (S.Xtau_power (m := m) (b := bj) (s := 2) (by omega) hbj (by norm_num)).trans
            (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 m (by omega) hmid))
          linarith
        · -- 4-Corner Cross-Axis grow with `(m₁=3mj, m₂=4mj, m₃=m, b₁=2bj, b₂=4bj)`!
          have hfc := SpinChain2D.four_corner_space_grow S (m₁ := 3 * mj) (m₂ := 4 * mj) (m₃ := m)
            (b₁ := 2 * bj) (b₂ := 4 * bj) (by omega) (by omega) (by omega) (by omega) (by omega)
          have ht2 : S.Xtau (4 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (4 * mj) (by omega) le_rfl))
          have ht4 : S.Xtau (4 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 4) :=
            (S.Xtau_power (s := 4) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (4 * mj) (by omega) le_rfl))
          have hx3 : S.Xx (3 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 3) :=
            (S.Xx_power (s := 3) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (4 * bj) (by omega) le_rfl))
          have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
          have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
          have hc_m : (m : ℝ) / ((4 * mj : ℕ) : ℝ) ≤ 2 := by
            push_cast; rw [div_le_iff₀ (by positivity)]
            have : (m : ℝ) ≤ 8 * (mj : ℝ) := by exact_mod_cast (show m ≤ 8 * mj by omega)
            linarith
          have hc_b : ((2 * bj : ℕ) : ℝ) / ((4 * bj : ℕ) : ℝ) = 1 / 2 := by
            push_cast; field_simp [hbj_pos.ne']; ring
          have hc_12 : ((3 * mj : ℕ) : ℝ) / ((4 * mj : ℕ) : ℝ) = 3 / 4 := by
            push_cast; field_simp [hmj_pos.ne']
          have hc_diff : ((m : ℝ) - ((4 * mj : ℕ) : ℝ)) / (((4 * mj : ℕ) : ℝ) - ((3 * mj : ℕ) : ℝ)) ≤ 4 := by
            push_cast
            have hden : 4 * (mj : ℝ) - 3 * (mj : ℝ) = (mj : ℝ) := by ring
            rw [hden, div_le_iff₀ hmj_pos]
            have : (m : ℝ) ≤ 8 * (mj : ℝ) := by exact_mod_cast (show m ≤ 8 * mj by omega)
            linarith
          rw [hc_b, hc_12] at hfc
          have hterm1 : (m : ℝ) / ((4 * mj : ℕ) : ℝ) * S.Xtau (4 * mj) (2 * bj) ≤
              2 * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn := S.Xtau_nonneg (show 1 ≤ 4 * mj by omega) (show 1 ≤ 2 * bj by omega)
            calc (m : ℝ) / ((4 * mj : ℕ) : ℝ) * S.Xtau (4 * mj) (2 * bj)
                ≤ 2 * S.Xtau (4 * mj) (2 * bj) := mul_le_mul_of_nonneg_right hc_m hnn
              _ ≤ 2 * log (1 + (exp (y j) - 1) ^ 2) := by linarith
          have hinner_le : (3 / 4 : ℝ) * S.Xtau (4 * mj) (4 * bj) + S.Xx (3 * mj) (4 * bj) ≤
              (3 / 4 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) + log (1 + (exp (y j) - 1) ^ 3) := by
            linarith
          have hinner_nn : 0 ≤ (3 / 4 : ℝ) * S.Xtau (4 * mj) (4 * bj) + S.Xx (3 * mj) (4 * bj) :=
            add_nonneg (mul_nonneg (by norm_num) (S.Xtau_nonneg (by omega) (by omega)))
              (S.Xx_nonneg (by omega) (by omega))
          have hcoef_le : (1 / 2 : ℝ) * (((m : ℝ) - ((4 * mj : ℕ) : ℝ)) /
              (((4 * mj : ℕ) : ℝ) - ((3 * mj : ℕ) : ℝ))) ≤ 2 := by linarith
          have hterm2 : (1 / 2 : ℝ) * (((m : ℝ) - ((4 * mj : ℕ) : ℝ)) /
              (((4 * mj : ℕ) : ℝ) - ((3 * mj : ℕ) : ℝ))) *
              ((3 / 4 : ℝ) * S.Xtau (4 * mj) (4 * bj) + S.Xx (3 * mj) (4 * bj)) ≤
              2 * ((3 / 4 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) + log (1 + (exp (y j) - 1) ^ 3)) := by
            calc _ ≤ 2 * ((3 / 4 : ℝ) * S.Xtau (4 * mj) (4 * bj) + S.Xx (3 * mj) (4 * bj)) :=
                  mul_le_mul_of_nonneg_right hcoef_le hinner_nn
              _ ≤ _ := by linarith
          linarith
      · intro b hb_lo hb_hi
        by_cases hmid : b ≤ 4 * bj
        · have h1 := (S.Xx_power (m := mj) (b := b) (s := 2) hmj (by omega) (by norm_num)).trans
            (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 b (by omega) hmid))
          linarith
        · -- Dual 4-Corner Cross-Axis grow with `(m₁=2mj, m₂=4mj, b₁=3bj, b₂=4bj, b₃=b)`!
          have hfc := SpinChain2D.four_corner_time_grow S (m₁ := 2 * mj) (m₂ := 4 * mj)
            (b₁ := 3 * bj) (b₂ := 4 * bj) (b₃ := b) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hx2 : S.Xx (2 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (4 * bj) (by omega) le_rfl))
          have hx4 : S.Xx (4 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 4) :=
            (S.Xx_power (s := 4) hmj (by omega) (by norm_num)).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 (4 * bj) (by omega) le_rfl))
          have ht3 : S.Xtau (4 * mj) (3 * bj) ≤ log (1 + (exp (y j) - 1) ^ 3) :=
            (S.Xtau_power (s := 3) (by omega) hbj (by norm_num)).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 (4 * mj) (by omega) le_rfl))
          have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
          have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
          have hc_b : (b : ℝ) / ((4 * bj : ℕ) : ℝ) ≤ 2 := by
            push_cast; rw [div_le_iff₀ (by positivity)]
            have : (b : ℝ) ≤ 8 * (bj : ℝ) := by exact_mod_cast (show b ≤ 8 * bj by omega)
            linarith
          have hc_m : ((2 * mj : ℕ) : ℝ) / ((4 * mj : ℕ) : ℝ) = 1 / 2 := by
            push_cast; field_simp [hmj_pos.ne']; ring
          have hc_12 : ((3 * bj : ℕ) : ℝ) / ((4 * bj : ℕ) : ℝ) = 3 / 4 := by
            push_cast; field_simp [hbj_pos.ne']
          have hc_diff : ((b : ℝ) - ((4 * bj : ℕ) : ℝ)) / (((4 * bj : ℕ) : ℝ) - ((3 * bj : ℕ) : ℝ)) ≤ 4 := by
            push_cast
            have hden : 4 * (bj : ℝ) - 3 * (bj : ℝ) = (bj : ℝ) := by ring
            rw [hden, div_le_iff₀ hbj_pos]
            have : (b : ℝ) ≤ 8 * (bj : ℝ) := by exact_mod_cast (show b ≤ 8 * bj by omega)
            linarith
          rw [hc_m, hc_12] at hfc
          have hterm1 : (b : ℝ) / ((4 * bj : ℕ) : ℝ) * S.Xx (2 * mj) (4 * bj) ≤
              2 * log (1 + (exp (y j) - 1) ^ 2) := by
            have hnn := S.Xx_nonneg (show 1 ≤ 2 * mj by omega) (show 1 ≤ 4 * bj by omega)
            calc (b : ℝ) / ((4 * bj : ℕ) : ℝ) * S.Xx (2 * mj) (4 * bj)
                ≤ 2 * S.Xx (2 * mj) (4 * bj) := mul_le_mul_of_nonneg_right hc_b hnn
              _ ≤ 2 * log (1 + (exp (y j) - 1) ^ 2) := by linarith
          have hinner_le : (3 / 4 : ℝ) * S.Xx (4 * mj) (4 * bj) + S.Xtau (4 * mj) (3 * bj) ≤
              (3 / 4 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) + log (1 + (exp (y j) - 1) ^ 3) := by
            linarith
          have hinner_nn : 0 ≤ (3 / 4 : ℝ) * S.Xx (4 * mj) (4 * bj) + S.Xtau (4 * mj) (3 * bj) :=
            add_nonneg (mul_nonneg (by norm_num) (S.Xx_nonneg (by omega) (by omega)))
              (S.Xtau_nonneg (by omega) (by omega))
          have hcoef_le : (1 / 2 : ℝ) * (((b : ℝ) - ((4 * bj : ℕ) : ℝ)) /
              (((4 * bj : ℕ) : ℝ) - ((3 * bj : ℕ) : ℝ))) ≤ 2 := by linarith
          have hterm2 : (1 / 2 : ℝ) * (((b : ℝ) - ((4 * bj : ℕ) : ℝ)) /
              (((4 * bj : ℕ) : ℝ) - ((3 * bj : ℕ) : ℝ))) *
              ((3 / 4 : ℝ) * S.Xx (4 * mj) (4 * bj) + S.Xtau (4 * mj) (3 * bj)) ≤
              2 * ((3 / 4 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) + log (1 + (exp (y j) - 1) ^ 3)) := by
            calc _ ≤ 2 * ((3 / 4 : ℝ) * S.Xx (4 * mj) (4 * bj) + S.Xtau (4 * mj) (3 * bj)) :=
                  mul_le_mul_of_nonneg_right hcoef_le hinner_nn
              _ ≤ _ := by linarith
          linarith
  have hexp_y : ∀ j : ℕ, exp (y j) - 1 ≤ (C * x₀) ^ (2 ^ j) := by
    intro j
    have hyj := hy_bound j
    have h1 := hexp_lin (y j) hyj.1 hyj.2
    have h2 : (23 / 20 : ℝ) * y j ≤ (C * x₀) ^ (2 ^ j) := by
      dsimp only [y, C]
      have hpow_nn : 0 ≤ ((18 / 5 : ℝ) * x₀) ^ (2 ^ j) := by positivity
      linarith
    linarith
  constructor
  · intro m hm i
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := m / m₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)) (by decide)
    have hm_lo : 2 ^ j * m₀ ≤ m := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1; nlinarith
    have hm_hi : m ≤ 4 * (2 ^ j * m₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2; rw [pow_succ'] at hlt; nlinarith
    have hxm := (hind j).1 m hm_lo hm_hi
    have htr := S.tau_trace m (2 ^ j * b₀) (hm₀.trans hm) (Nat.mul_pos (by positivity) hb₀)
    have hterm : S.r_tau m i ^ (2 ^ j * b₀) ≤ exp (S.Xtau m (2 ^ j * b₀)) - 1 :=
      (htr.summable.le_tsum i fun k _ =>
        pow_nonneg (S.tau_ratios m (hm₀.trans hm) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_tau m i ^ b₀) ^ (2 ^ j) ≤ (C * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm b₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxm) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.tau_ratios m (hm₀.trans hm) i).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle
  · intro b hb j_idx
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := b / b₀) (y := 2)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hb)) (by decide)
    have hb_lo : 2 ^ j * b₀ ≤ b := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj1; nlinarith
    have hb_hi : b ≤ 4 * (2 ^ j * b₀) := by
      have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2; rw [pow_succ'] at hlt; nlinarith
    have hxb := (hind j).2 b hb_lo hb_hi
    have htr := S.x_trace (2 ^ j * m₀) b (Nat.mul_pos (by positivity) hm₀) (hb₀.trans hb)
    have hterm : S.r_x b j_idx ^ (2 ^ j * m₀) ≤ exp (S.Xx (2 ^ j * m₀) b) - 1 :=
      (htr.summable.le_tsum j_idx fun k _ =>
        pow_nonneg (S.x_ratios b (hb₀.trans hb) k).1 _).trans_eq htr.tsum_eq
    have hle : (S.r_x b j_idx ^ m₀) ^ (2 ^ j) ≤ (C * x₀) ^ (2 ^ j) := by
      rw [← pow_mul, mul_comm m₀ (2 ^ j)]
      exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxb) 1).trans (hexp_y j))
    exact (pow_le_pow_iff_left₀ (pow_nonneg (S.x_ratios b (hb₀.trans hb) j_idx).1 _)
      (by linarith) (by positivity : (2 ^ j : ℕ) ≠ 0)).mp hle

/-! ## 4. Single-Box Casimir Criterion & Zero-Partition-Function Gap-Tail Bound -/

/-- **Single-Box 4-Corner Casimir Criterion (`single_box_4corner_casimir_criterion`)**:
Certifies a uniform-in-`L` spectral gap for ALL `m ≥ m₀` and ALL `b ≥ b₀` from JUST TWO
FINITE-BOX NUMBERS — `X_τ(m₀, b₀)` and the single ground-state Casimir difference
`Δ_Cas = E₀(2 m₀) - 2 E₀(m₀)` (ZERO partition functions evaluated on any `m > m₀`!).
If `4 * X_τ(m₀, b₀) + 3 * b₀ * Δ_Cas ≤ 1/4` AND `4 * b₀ * Δ_Cas + 2 * X_τ(m₀, b₀) ≤ 2/5`,
then `r_τ(m, i)^{b₀} ≤ 9/10` and `r_x(b, j)^{m₀} ≤ 9/10` uniformly for ALL `m ≥ m₀, b ≥ b₀`! -/
theorem SpinChain2D.single_box_4corner_casimir_criterion {m₀ b₀ : ℕ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀)
    (h_tau : 4 * S.Xtau m₀ b₀ + 3 * (b₀ : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) ≤ 1 / 4)
    (h_cas : 4 * (b₀ : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) + 2 * S.Xtau m₀ b₀ ≤ 2 / 5) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ 9 / 10) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ 9 / 10) := by
  have hcas_nn : 0 ≤ S.E₀ (2 * m₀) - 2 * S.E₀ m₀ :=
    sub_nonneg.mpr (S.ground_energy_doubling_ge hm₀)
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have h : exp (1 / 2 : ℝ) < 2 := by
      have h1 : (3 / 4 : ℝ) ^ 2 ≤ exp (-(1 / 2 : ℝ)) := by
        calc (3 / 4 : ℝ) ^ 2 ≤ (exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = exp (-(1 / 2 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 2 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h2
      norm_num at h2
      linarith
    calc (1 / 2 : ℝ) = log (exp (1 / 2 : ℝ)) := (log_exp _).symm
      _ < log 2 := log_lt_log (exp_pos _) h
  have hexp4 : exp (1 / 4 : ℝ) ≤ 103 / 80 := by
    have h64 : (63 / 64 : ℝ) ^ 16 ≤ exp (-(1 / 4 : ℝ)) := by
      calc (63 / 64 : ℝ) ^ 16 ≤ (exp (-(1 / 64 : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 64 : ℝ))]) 16
        _ = exp (-(1 / 4 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hmul := mul_le_mul_of_nonneg_right h64 (exp_pos (1 / 4 : ℝ)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    have hnum : (1 : ℝ) ≤ (63 / 64 : ℝ) ^ 16 * (103 / 80 : ℝ) := by norm_num
    have hpos : (0 : ℝ) < (63 / 64 : ℝ) ^ 16 := by positivity
    exact le_of_mul_le_mul_left (hmul.trans hnum) hpos
  have hupper4 : (2 / 5 : ℝ) ≤ 2 * (1 / 4 : ℝ) - log (1 + (exp (1 / 4 : ℝ) - 1) ^ 2) := by
    have he_nn : 0 ≤ exp (1 / 4 : ℝ) - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
    have hsq : (exp (1 / 4 : ℝ) - 1) ^ 2 ≤ (23 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ he_nn (by linarith) 2
    have hlog := log_one_add_le (sq_nonneg (exp (1 / 4 : ℝ) - 1))
    norm_num at hsq
    linarith
  have hinit_tau : ∀ m, m₀ ≤ m → m ≤ 4 * m₀ → S.Xtau m b₀ ≤ 1 / 4 := by
    intro m hm_lo hm_hi
    have hc := SpinChain2D.casimir_full_window_collapse S (r := 4) hm₀ (by norm_num) hb₀ hm_lo hm_hi
    push_cast at hc
    linarith
  have hinit_x : ∀ b, b₀ ≤ b → b ≤ 4 * b₀ → S.Xx m₀ b ≤ 1 / 4 := by
    intro b hb_lo hb_hi
    have hcw := S.casimir_spatial_window_bound hm₀ hb₀ hb_lo
    have hb_le : (b : ℝ) ≤ 4 * (b₀ : ℝ) := by exact_mod_cast hb_hi
    have hPsi_le : (b : ℝ) * (S.E₀ (2 * m₀) - 2 * S.E₀ m₀) + 2 * S.Xtau m₀ b₀ ≤ 2 / 5 := by
      have hmul := mul_le_mul_of_nonneg_right hb_le hcas_nn
      linarith
    exact purity_defect_invert (S.Xx_nonneg hm₀ (hb₀.trans hb_lo))
      (hcw.1.trans hPsi_le) (by linarith) (by norm_num) (by linarith)
      (hcw.2.trans hPsi_le) hupper4
  have hboot := SpinChain2D.dual_4corner_bootstrap_42 S hm₀ hb₀ (by norm_num) le_rfl hinit_tau hinit_x
  constructor
  · intro m hm i
    have h := hboot.1 m hm i
    norm_num at h
    exact h
  · intro b hb j
    have h := hboot.2 b hb j
    norm_num at h
    exact h

/-- **Exact Zero-Partition-Function Gap-Tail Bound (`zero_pf_gap_tail_bound`)**:
If every excited temporal Boltzmann ratio at ring length `2 m` satisfies `r_τ(m, i) ≤ q` (e.g.
`q = exp (-β₀ γ₀)` from a finite-size spectral gap `Δ(2 m) ≥ γ₀`), then for ANY `1 ≤ b₁ ≤ b₀`:
`exp (X_τ(m, b₀)) - 1 ≤ q ^ (b₀ - b₁) * (exp (X_τ(m, b₁)) - 1)`.
Combined with `subadditive_Z`, this bounds `X_τ(m, b₀)` purely from the finite-size gap `Δ` and a
small high-temperature block `B` (ZERO partition functions evaluated at `L ≥ L₀`!). -/
theorem SpinChain2D.zero_pf_gap_tail_bound {m b₁ b₀ : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hb₁ : 1 ≤ b₁) (h10 : b₁ ≤ b₀)
    (hgap : ∀ i, S.r_tau m i ≤ q) :
    exp (S.Xtau m b₀) - 1 ≤ q ^ (b₀ - b₁) * (exp (S.Xtau m b₁) - 1) := by
  have hb₀ : 1 ≤ b₀ := hb₁.trans h10
  have hpt : ∀ i, S.r_tau m i ^ b₀ ≤ q ^ (b₀ - b₁) * S.r_tau m i ^ b₁ := by
    intro i
    have hr_nn : 0 ≤ S.r_tau m i := (S.tau_ratios m hm i).1
    have hsplit : S.r_tau m i ^ b₀ = S.r_tau m i ^ (b₀ - b₁) * S.r_tau m i ^ b₁ := by
      rw [← pow_add, Nat.sub_add_cancel h10]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr_nn (hgap i) (b₀ - b₁)) (pow_nonneg hr_nn b₁)
  exact hasSum_le hpt (S.tau_trace m b₀ hm hb₀) ((S.tau_trace m b₁ hm hb₁).mul_left (q ^ (b₀ - b₁)))

/-- **Exact Sharp `log 2` Ceiling Theorem for 1+1D `SpinChain2D` (`dual_sharp_log2_ceiling`)**:
For EVERY `x₀ ∈ [0, log 2)` (arbitrarily close to the sharp 2-fold degeneracy ceiling `log 2`!),
there exist an integer scaling factor `s ≥ 2` and a uniform spectral decay factor `q < 1` such
that ANY bond-reflection-positive 1D spin chain with `X_τ(m, b₀) ≤ x₀` on `[m₀, 2 s m₀]` and
`X_x(m₀, b) ≤ x₀` on `[b₀, 2 s b₀]` obeys uniform-in-`L` spectral gap `r_τ(m, i)^{b₀} ≤ q < 1`
for ALL `m ≥ m₀` and uniform finite correlation length `r_x(b, j)^{m₀} ≤ q < 1` for ALL `b ≥ b₀`! -/
theorem SpinChain2D.dual_sharp_log2_ceiling {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀) (hx₀_lt : x₀ < log 2) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ {m₀ b₀ : ℕ}, 1 ≤ m₀ → 1 ≤ b₀ →
        (∀ m, m₀ ≤ m → m ≤ 2 * s * m₀ → S.Xtau m b₀ ≤ x₀) →
        (∀ b, b₀ ≤ b → b ≤ 2 * s * b₀ → S.Xx m₀ b ≤ x₀) →
        (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ q) ∧
        (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ q) := by
  rcases hx₀_nn.eq_or_lt with rfl | hx₀_pos
  · refine ⟨2, le_rfl, 0, le_rfl, zero_lt_one, ?_⟩
    intro m₀ b₀ hm₀ hb₀ htau hx
    have hboot := SpinChain2D.dual_4corner_bootstrap_42 S hm₀ hb₀ le_rfl (by norm_num)
      (fun m h1 h2 => htau m h1 (by omega)) (fun b h1 h2 => hx b h1 (by omega))
    simpa using hboot
  · set u : ℝ := exp x₀ - 1
    have hu_pos : 0 < u := sub_pos.mpr (one_lt_exp_iff.mpr hx₀_pos)
    have hu_lt1 : u < 1 := by
      have hexp : exp x₀ < 2 := by
        calc exp x₀ < exp (log 2) := exp_lt_exp.mpr hx₀_lt
          _ = 2 := exp_log (by norm_num)
      linarith
    set q : ℝ := (1 + u) / 2
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have hu_lt_q : u < q := by dsimp only [q]; linarith
    set C : ℝ := q / x₀
    have hC_pos : 0 < C := div_pos hq_pos hx₀_pos
    have hCx0 : C * x₀ = q := div_mul_cancel₀ q hx₀_pos.ne'
    set a : ℝ := u / q
    have ha_nn : 0 ≤ a := div_nonneg hu_pos.le hq_pos.le
    have ha_lt1 : a < 1 := (div_lt_one hq_pos).mpr hu_lt_q
    -- Pick `s ≥ 2` such that `C * (4 * s) * a ^ s ≤ 1`!
    have hlim : Tendsto (fun n : ℕ => (4 * C) * ((n : ℝ) ^ 1 * a ^ n)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 ha_nn ha_lt1
      simpa [mul_zero] using h1.const_mul (4 * C)
    have hev : ∀ᶠ n : ℕ in atTop, (4 * C) * ((n : ℝ) ^ 1 * a ^ n) < 1 :=
      hlim.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨s, hs_ge2, hs_lt⟩ := ((eventually_ge_atTop 2).and hev).exists
    have hs_bound : C * (4 * (s : ℝ) - 3) * a ^ s ≤ 1 := by
      have h1 : 4 * (s : ℝ) - 3 ≤ 4 * (s : ℝ) := by linarith
      have ha_pow_nn : 0 ≤ a ^ s := pow_nonneg ha_nn s
      have h2 : C * (4 * (s : ℝ) - 3) * a ^ s ≤ (4 * C) * ((s : ℝ) ^ 1 * a ^ s) := by
        rw [pow_one]
        have := mul_le_mul_of_nonneg_left h1 hC_pos.le
        have := mul_le_mul_of_nonneg_right this ha_pow_nn
        linarith
      linarith
    -- Convexity linear bound on `[0, x₀]`: `exp x - 1 ≤ a * (C * x)`!
    have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → exp x - 1 ≤ a * (C * x) := by
      intro x hx0 hxx0
      let t : ℝ := x / x₀
      have ht0 : 0 ≤ t := div_nonneg hx0 hx₀_pos.le
      have ht1 : t ≤ 1 := (div_le_one hx₀_pos).mpr hxx0
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x₀)
        (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      have harg : (1 - t) • (0 : ℝ) + t • x₀ = x := by
        simp only [smul_eq_mul, mul_zero, zero_add]; dsimp only [t]; field_simp [hx₀_pos.ne']
      rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
      have hrhs : (1 - t) + t * exp x₀ - 1 = a * (C * x) := by
        dsimp only [t, a, C, u]; field_simp [hx₀_pos.ne', hq_pos.ne']; ring
      linarith
    have hstep_s : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
        (4 * (s : ℝ) - 3) * log (1 + (exp x - 1) ^ s) ≤ (C * x) ^ s / C := by
      intro x hx0 hxx0
      have he := hexp_lin x hx0 hxx0
      have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
      have hl := log_one_add_le (pow_nonneg he_nn s)
      have hpow : (exp x - 1) ^ s ≤ a ^ s * (C * x) ^ s := by
        rw [← mul_pow]; exact pow_le_pow_left₀ he_nn he s
      have h4s_nn : 0 ≤ 4 * (s : ℝ) - 3 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
        linarith
      have hCx_nn : 0 ≤ (C * x) ^ s := pow_nonneg (mul_nonneg hC_pos.le hx0) s
      rw [le_div_iff₀ hC_pos]
      calc (4 * (s : ℝ) - 3) * log (1 + (exp x - 1) ^ s) * C
          ≤ (4 * (s : ℝ) - 3) * (a ^ s * (C * x) ^ s) * C := by
            have h1 : log (1 + (exp x - 1) ^ s) ≤ a ^ s * (C * x) ^ s := hl.trans hpow
            have h2 := mul_le_mul_of_nonneg_left h1 h4s_nn
            exact mul_le_mul_of_nonneg_right h2 hC_pos.le
        _ = (C * (4 * (s : ℝ) - 3) * a ^ s) * (C * x) ^ s := by ring
        _ ≤ 1 * (C * x) ^ s := mul_le_mul_of_nonneg_right hs_bound hCx_nn
        _ = (C * x) ^ s := one_mul _
    refine ⟨s, hs_ge2, q, hq_pos.le, hq_lt1, ?_⟩
    intro m₀ b₀ hm₀ hb₀ hinit_tau hinit_x
    let y : ℕ → ℝ := fun j => q ^ (s ^ j) / C
    have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ x₀ := by
      intro j
      dsimp only [y]
      have h1 : 1 ≤ s ^ j := Nat.one_le_pow j s (by omega)
      have hpow : q ^ (s ^ j) ≤ q := by
        calc q ^ (s ^ j) ≤ q ^ 1 := pow_le_pow_of_le_one hq_pos.le hq_lt1.le h1
          _ = q := pow_one q
      exact ⟨div_nonneg (pow_nonneg hq_pos.le _) hC_pos.le,
        (div_le_iff₀ hC_pos).mpr (by rw [mul_comm, hCx0]; exact hpow)⟩
    have hind : ∀ j : ℕ,
        (∀ m, s ^ j * m₀ ≤ m → m ≤ 2 * s * (s ^ j * m₀) → S.Xtau m (s ^ j * b₀) ≤ y j) ∧
        (∀ b, s ^ j * b₀ ≤ b → b ≤ 2 * s * (s ^ j * b₀) → S.Xx (s ^ j * m₀) b ≤ y j) := by
      intro j
      induction j with
      | zero =>
        have hy0 : y 0 = x₀ := by dsimp only [y]; rw [pow_zero, pow_one, div_eq_iff hC_pos.ne', mul_comm, hCx0]
        rw [hy0]; simpa using ⟨hinit_tau, hinit_x⟩
      | succ j ih =>
        set mj := s ^ j * m₀
        set bj := s ^ j * b₀
        have hs1 : 1 ≤ s := by omega
        have hsj1 : 1 ≤ s ^ j := Nat.one_le_pow j s (by omega)
        have hmj : 1 ≤ mj := Nat.mul_pos hsj1 hm₀
        have hbj : 1 ≤ bj := Nat.mul_pos hsj1 hb₀
        have hnext_m : s ^ (j + 1) * m₀ = s * mj := by dsimp only [mj]; rw [pow_succ']; ring
        have hnext_b : s ^ (j + 1) * b₀ = s * bj := by dsimp only [bj]; rw [pow_succ']; ring
        have hyj := hy_bound j
        have hphi_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ s) :=
          log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) s])
        have hy_step : (4 * (s : ℝ) - 3) * log (1 + (exp (y j) - 1) ^ s) ≤ y (j + 1) := by
          have hst := hstep_s (y j) hyj.1 hyj.2
          have heq : (C * y j) ^ s / C = y (j + 1) := by
            dsimp only [y]
            rw [mul_div_cancel₀ _ hC_pos.ne', ← pow_mul, ← pow_succ]
          linarith
        have h1_le_4s : (1 : ℝ) ≤ 4 * (s : ℝ) - 3 := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
          linarith
        have hsmj1 : 1 ≤ s * mj := Nat.mul_pos (by omega) hmj
        have hsbj1 : 1 ≤ s * bj := Nat.mul_pos (by omega) hbj
        have hmj_le_smj : mj ≤ s * mj := Nat.le_mul_of_pos_left mj (by omega)
        have hbj_le_sbj : bj ≤ s * bj := Nat.le_mul_of_pos_left bj (by omega)
        have hsmj_lt_2 : s * mj < 2 * s * mj := by
          have : 2 * s * mj = 2 * (s * mj) := by ring
          omega
        have hsbj_lt_2 : s * bj < 2 * s * bj := by
          have : 2 * s * bj = 2 * (s * bj) := by ring
          omega
        have h2smj1 : 1 ≤ 2 * s * mj := by omega
        have h2sbj1 : 1 ≤ 2 * s * bj := by omega
        rw [hnext_m, hnext_b]
        constructor
        · intro m hm_lo hm_hi
          by_cases hmid : m ≤ 2 * s * mj
          · have h1 := (S.Xtau_power (m := m) (b := bj) (s := s) (by omega) hbj hs1).trans
              (phi_mono (S.Xtau_nonneg (by omega) hbj) (ih.1 m (hmj_le_smj.trans hm_lo) hmid))
            have h2 := mul_le_mul_of_nonneg_right h1_le_4s hphi_nn
            linarith only [h1, h2, hy_step]
          · have hgrow := S.dual_space_grow (m₁ := s * mj) (m₂ := 2 * s * mj) (m₃ := m)
              (b := s * bj) hsmj1 hsmj_lt_2 (by omega) hsbj1
            have ht2 : S.Xtau (2 * s * mj) (s * bj) ≤ log (1 + (exp (y j) - 1) ^ s) :=
              (S.Xtau_power (s := s) h2smj1 hbj hs1).trans
                (phi_mono (S.Xtau_nonneg h2smj1 hbj) (ih.1 (2 * s * mj) (by omega) le_rfl))
            have hx1 : S.Xx (s * mj) (s * bj) ≤ log (1 + (exp (y j) - 1) ^ s) :=
              (S.Xx_power (s := s) hmj hsbj1 hs1).trans
                (phi_mono (S.Xx_nonneg hmj hsbj1) (ih.2 (s * bj) hbj_le_sbj (by omega)))
            have hsmj_pos : (0 : ℝ) < (s : ℝ) * (mj : ℝ) := by
              have h1 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
              have h2 : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
              positivity
            have hm_le : (m : ℝ) ≤ 2 * (s : ℝ) * ((s : ℝ) * (mj : ℝ)) := by
              have : m ≤ 2 * s * (s * mj) := hm_hi
              exact_mod_cast this
            have hc1 : (m : ℝ) - ((s * mj : ℕ) : ℝ) ≤ (2 * (s : ℝ) - 1) * ((s : ℝ) * (mj : ℝ)) := by
              push_cast; linarith only [hm_le]
            have hc2 : (m : ℝ) - ((2 * s * mj : ℕ) : ℝ) ≤ (2 * (s : ℝ) - 2) * ((s : ℝ) * (mj : ℝ)) := by
              push_cast; linarith only [hm_le]
            have hden : ((2 * s * mj : ℕ) : ℝ) - ((s * mj : ℕ) : ℝ) = (s : ℝ) * (mj : ℝ) := by
              push_cast; ring
            rw [hden] at hgrow
            have hnn1 : 0 ≤ (m : ℝ) - ((s * mj : ℕ) : ℝ) :=
              sub_nonneg.mpr (by exact_mod_cast (show s * mj ≤ m by omega))
            have hnn2 : 0 ≤ (m : ℝ) - ((2 * s * mj : ℕ) : ℝ) :=
              sub_nonneg.mpr (by exact_mod_cast (show 2 * s * mj ≤ m by omega))
            have hb1 : ((m : ℝ) - ((s * mj : ℕ) : ℝ)) * S.Xtau (2 * s * mj) (s * bj) ≤
                ((2 * (s : ℝ) - 1) * ((s : ℝ) * (mj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) :=
              (mul_le_mul_of_nonneg_left ht2 hnn1).trans (mul_le_mul_of_nonneg_right hc1 hphi_nn)
            have hb2 : ((m : ℝ) - ((2 * s * mj : ℕ) : ℝ)) * S.Xx (s * mj) (s * bj) ≤
                ((2 * (s : ℝ) - 2) * ((s : ℝ) * (mj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) :=
              (mul_le_mul_of_nonneg_left hx1 hnn2).trans (mul_le_mul_of_nonneg_right hc2 hphi_nn)
            have hstep_mul := mul_le_mul_of_nonneg_left hy_step hsmj_pos.le
            have hsum_eq :
                ((2 * (s : ℝ) - 1) * ((s : ℝ) * (mj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) +
                  ((2 * (s : ℝ) - 2) * ((s : ℝ) * (mj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) =
                ((s : ℝ) * (mj : ℝ)) * ((4 * (s : ℝ) - 3) * log (1 + (exp (y j) - 1) ^ s)) := by ring
            have hcomb : ((s : ℝ) * (mj : ℝ)) * S.Xtau m (s * bj) ≤
                ((s : ℝ) * (mj : ℝ)) * y (j + 1) := by
              linarith only [hgrow, hb1, hb2, hsum_eq, hstep_mul]
            exact le_of_mul_le_mul_left hcomb hsmj_pos
        · intro b hb_lo hb_hi
          by_cases hmid : b ≤ 2 * s * bj
          · have h1 := (S.Xx_power (m := mj) (b := b) (s := s) hmj (by omega) hs1).trans
              (phi_mono (S.Xx_nonneg hmj (by omega)) (ih.2 b (hbj_le_sbj.trans hb_lo) hmid))
            have h2 := mul_le_mul_of_nonneg_right h1_le_4s hphi_nn
            linarith only [h1, h2, hy_step]
          · have hgrow := S.dual_time_grow (m := s * mj) (b₁ := s * bj) (b₂ := 2 * s * bj) (b₃ := b)
              hsmj1 hsbj1 hsbj_lt_2 (by omega)
            have hx2 : S.Xx (s * mj) (2 * s * bj) ≤ log (1 + (exp (y j) - 1) ^ s) :=
              (S.Xx_power (s := s) hmj h2sbj1 hs1).trans
                (phi_mono (S.Xx_nonneg hmj h2sbj1) (ih.2 (2 * s * bj) (by omega) le_rfl))
            have ht1 : S.Xtau (s * mj) (s * bj) ≤ log (1 + (exp (y j) - 1) ^ s) :=
              (S.Xtau_power (s := s) hsmj1 hbj hs1).trans
                (phi_mono (S.Xtau_nonneg hsmj1 hbj) (ih.1 (s * mj) hmj_le_smj (by omega)))
            have hsbj_pos : (0 : ℝ) < (s : ℝ) * (bj : ℝ) := by
              have h1 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
              have h2 : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
              positivity
            have hb_le : (b : ℝ) ≤ 2 * (s : ℝ) * ((s : ℝ) * (bj : ℝ)) := by
              have : b ≤ 2 * s * (s * bj) := hb_hi
              exact_mod_cast this
            have hc1 : (b : ℝ) - ((s * bj : ℕ) : ℝ) ≤ (2 * (s : ℝ) - 1) * ((s : ℝ) * (bj : ℝ)) := by
              push_cast; linarith only [hb_le]
            have hc2 : (b : ℝ) - ((2 * s * bj : ℕ) : ℝ) ≤ (2 * (s : ℝ) - 2) * ((s : ℝ) * (bj : ℝ)) := by
              push_cast; linarith only [hb_le]
            have hden : ((2 * s * bj : ℕ) : ℝ) - ((s * bj : ℕ) : ℝ) = (s : ℝ) * (bj : ℝ) := by
              push_cast; ring
            rw [hden] at hgrow
            have hnn1 : 0 ≤ (b : ℝ) - ((s * bj : ℕ) : ℝ) :=
              sub_nonneg.mpr (by exact_mod_cast (show s * bj ≤ b by omega))
            have hnn2 : 0 ≤ (b : ℝ) - ((2 * s * bj : ℕ) : ℝ) :=
              sub_nonneg.mpr (by exact_mod_cast (show 2 * s * bj ≤ b by omega))
            have hb1 : ((b : ℝ) - ((s * bj : ℕ) : ℝ)) * S.Xx (s * mj) (2 * s * bj) ≤
                ((2 * (s : ℝ) - 1) * ((s : ℝ) * (bj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) :=
              (mul_le_mul_of_nonneg_left hx2 hnn1).trans (mul_le_mul_of_nonneg_right hc1 hphi_nn)
            have hb2 : ((b : ℝ) - ((2 * s * bj : ℕ) : ℝ)) * S.Xtau (s * mj) (s * bj) ≤
                ((2 * (s : ℝ) - 2) * ((s : ℝ) * (bj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) :=
              (mul_le_mul_of_nonneg_left ht1 hnn2).trans (mul_le_mul_of_nonneg_right hc2 hphi_nn)
            have hstep_mul := mul_le_mul_of_nonneg_left hy_step hsbj_pos.le
            have hsum_eq :
                ((2 * (s : ℝ) - 1) * ((s : ℝ) * (bj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) +
                  ((2 * (s : ℝ) - 2) * ((s : ℝ) * (bj : ℝ))) * log (1 + (exp (y j) - 1) ^ s) =
                ((s : ℝ) * (bj : ℝ)) * ((4 * (s : ℝ) - 3) * log (1 + (exp (y j) - 1) ^ s)) := by ring
            have hcomb : ((s : ℝ) * (bj : ℝ)) * S.Xx (s * mj) b ≤
                ((s : ℝ) * (bj : ℝ)) * y (j + 1) := by
              linarith only [hgrow, hb1, hb2, hsum_eq, hstep_mul]
            exact le_of_mul_le_mul_left hcomb hsbj_pos
    have hexp_y : ∀ j : ℕ, exp (y j) - 1 ≤ q ^ (s ^ j) := by
      intro j
      have hyj := hy_bound j
      have h1 := hexp_lin (y j) hyj.1 hyj.2
      have hCy : C * y j = q ^ (s ^ j) := mul_div_cancel₀ _ hC_pos.ne'
      rw [hCy] at h1
      have h2 : a * q ^ (s ^ j) ≤ 1 * q ^ (s ^ j) :=
        mul_le_mul_of_nonneg_right ha_lt1.le (pow_nonneg hq_pos.le _)
      linarith only [h1, h2]
    constructor
    · intro m hm i
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := m / m₀) (y := s)
        ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)) (by omega)
      have hsj1 : 1 ≤ s ^ j := Nat.one_le_pow j s (by omega)
      have hm_lo : s ^ j * m₀ ≤ m := (Nat.le_div_iff_mul_le (by omega)).mp hj1
      have hm_hi : m ≤ 2 * s * (s ^ j * m₀) := by
        have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2
        rw [pow_succ'] at hlt
        have h1 : s * s ^ j * m₀ = s * (s ^ j * m₀) := by ring
        have h2 : 2 * s * (s ^ j * m₀) = 2 * (s * (s ^ j * m₀)) := by ring
        omega
      have hxm := (hind j).1 m hm_lo hm_hi
      have htr := S.tau_trace m (s ^ j * b₀) (hm₀.trans hm) (Nat.mul_pos hsj1 hb₀)
      have hterm : S.r_tau m i ^ (s ^ j * b₀) ≤ exp (S.Xtau m (s ^ j * b₀)) - 1 :=
        (htr.summable.le_tsum i fun k _ =>
          pow_nonneg (S.tau_ratios m (hm₀.trans hm) k).1 _).trans_eq htr.tsum_eq
      have hle : (S.r_tau m i ^ b₀) ^ (s ^ j) ≤ q ^ (s ^ j) := by
        rw [← pow_mul, mul_comm b₀ (s ^ j)]
        exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxm) 1).trans (hexp_y j))
      exact (pow_le_pow_iff_left₀ (pow_nonneg (S.tau_ratios m (hm₀.trans hm) i).1 _)
        hq_pos.le (by omega : s ^ j ≠ 0)).mp hle
    · intro b hb j_idx
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := b / b₀) (y := s)
        ((Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hb)) (by omega)
      have hsj1 : 1 ≤ s ^ j := Nat.one_le_pow j s (by omega)
      have hb_lo : s ^ j * b₀ ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp hj1
      have hb_hi : b ≤ 2 * s * (s ^ j * b₀) := by
        have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mp hj2
        rw [pow_succ'] at hlt
        have h1 : s * s ^ j * b₀ = s * (s ^ j * b₀) := by ring
        have h2 : 2 * s * (s ^ j * b₀) = 2 * (s * (s ^ j * b₀)) := by ring
        omega
      have hxb := (hind j).2 b hb_lo hb_hi
      have htr := S.x_trace (s ^ j * m₀) b (Nat.mul_pos hsj1 hm₀) (hb₀.trans hb)
      have hterm : S.r_x b j_idx ^ (s ^ j * m₀) ≤ exp (S.Xx (s ^ j * m₀) b) - 1 :=
        (htr.summable.le_tsum j_idx fun k _ =>
          pow_nonneg (S.x_ratios b (hb₀.trans hb) k).1 _).trans_eq htr.tsum_eq
      have hle : (S.r_x b j_idx ^ m₀) ^ (s ^ j) ≤ q ^ (s ^ j) := by
        rw [← pow_mul, mul_comm m₀ (s ^ j)]
        exact hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxb) 1).trans (hexp_y j))
      exact (pow_le_pow_iff_left₀ (pow_nonneg (S.x_ratios b (hb₀.trans hb) j_idx).1 _)
        hq_pos.le (by omega : s ^ j ≠ 0)).mp hle

end CrossAxis1D

end HaldaneFull.CrossAxisBootstrap
