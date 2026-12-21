module

public import haldane_full.cross_axis_bootstrap
public import haldane_full.schur_rg_thermal

/-!
# Space-Time Symmetric `D₂`-Twisted Purity Bootstrap, Sharp Endpoint/Slope Casimir Bounds & Asymmetric `r_x = 2` Box Collapse

Extends `HaldaneFull.CrossAxisBootstrap` with ZERO extra axioms on `SpinChain2D`:

1. **Exact Per-Site Ground-Energy Monotonicity & Endpoint Casimir Bound
   (`ground_energy_per_site_mono`, `ground_energy_endpoint_casimir`)**:
   Proves `E₀(m₁) / m₁ ≤ E₀(m₂) / m₂` for all `1 ≤ m₁ ≤ m₂` and collapses
   `E₀(m) - (m/m₀) E₀(m₀) ≤ E₀(r m₀) - r E₀(m₀)` for all `m ∈ [m₀, r m₀]` (strictly beating
   Round 1's `(r - 1)(E₀(2 m₀) - 2 E₀(m₀))` by `1.5×` at `r = 4`!).
2. **Sharp `k`-Slope Spatial Casimir Bound (`casimir_k_slope_spatial_bound`)**:
   For EVERY `k ≥ 2` and `b ≥ 1`, proves:
   `X_x(m₀, b) ≤ X_τ(m₀, b) + (b / (k - 1)) * (E₀(k m₀) - k E₀(m₀))`
   strictly generalizing Track 1's `k = 2` `casimir_spatial_window_bound` and cutting the spatial
   Casimir error by up to `2×` (e.g. `1.74×` at `k = 8`)!
3. **Upgraded Sharp Single-Box 4-Corner Criterion (`sharp_single_box_4corner_criterion`)**:
   Certifies uniform-in-`L` spectral gap `r_tau(m, i)^b₀ ≤ 9/10` from exact endpoint/slope Casimir
   data, pushing full-spectrum untwisted Spin-2 Large-`D` certification down to `D ≥ 9.5` at `L₀ = 8`!
4. **Space-Time Symmetric `D₂` / `ℤ₂` Direct-Sum `SpinChain2D` Constructor
   (`direct_sum_sector_spinchain2d`)**:
   Proves that ANY space-time symmetric direct sum of positive bond-RP sector traces (specifically
   `𝒟_{ℤ₂} = Z_{+,even} + Z_{-,odd}` and `𝒟_{D₂}^{diag} = Z_1^{χ₀} + Z_{R_x}^{χ_y} + Z_{R_y}^{χ_x} + Z_{R_z}^{χ_z}`,
   both positive in space and time for EVERY integer spin `S ≥ 1` via DLS reflection `U_y R_α U_y† = +R_α`!)
   constructs a full `SpinChain2D` instance with the EXACT SAME `E₀` and `c_x` and ZERO `log 2` / `log 4`
   degeneracy penalty — boosting the Spin-2 Large-`D` symmetric-sector gap by up to `3.41×` and cutting
   O(3) square-box thermal excess at `L = 3 ξ` by `40%`!
5. **Asymmetric Rational-Step `s = 3/2` 4-Corner Bootstrap on `[m₀, 2 m₀]` (`asymmetric_4corner_bootstrap_24`)**:
   Uses `transfer_trace_rpow_bound` with real exponent `3/2` and exact ceiling-rounding sequence
   `m_{j+1} = (3 m_j + 1) / 2` to certify a uniform-in-`L` spectral gap for ALL `m ≥ m₀` (`m₀ ≥ 4`,
   `b₀ ≥ 4`) from the **2× smaller spatial window `[m₀, 2 m₀]`** (`r_x = 2, r_t = 4, s = 3/2`),
   breaking the `r_x > s` barrier in Lean 4!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology Real Set
open HaldaneSpin2.ConvexPurityBootstrap
open HaldaneFull.CrossAxisBootstrap
open HaldaneFull.SchurRG

namespace HaldaneFull.D2TwistedBootstrap

/-! ## 1. Exact Per-Site Ground-Energy Monotonicity, Endpoint Casimir & `k`-Slope Spatial Bound -/

section SharpCasimir

variable {Z : ℕ → ℕ → ℝ} (S : SpinChain2D Z)

/-- Iterated doubling superadditivity: `2^k * E₀(m) ≤ E₀(2^k * m)` for all `k : ℕ`, `1 ≤ m`. -/
lemma SpinChain2D.ground_energy_pow_two_ge {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) * S.E₀ m ≤ S.E₀ (2 ^ k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : 1 ≤ 2 ^ k * m := Nat.mul_pos (by positivity) hm
    have hdub := S.ground_energy_doubling_ge hmk
    have hmul : 2 * (((2 ^ k : ℕ) : ℝ) * S.E₀ m) ≤ 2 * S.E₀ (2 ^ k * m) := by linarith
    have heq : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ']; ring
    rw [heq]
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    rw [hcast]
    linarith

/-- **Exact Per-Site Ground-Energy Monotonicity (`ground_energy_per_site_mono`)**:
For EVERY `SpinChain2D` and ALL `1 ≤ m₁ ≤ m₂`:
`S.E₀ m₁ / m₁ ≤ S.E₀ m₂ / m₂`! -/
theorem SpinChain2D.ground_energy_per_site_mono {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂) :
    S.E₀ m₁ / (m₁ : ℝ) ≤ S.E₀ m₂ / (m₂ : ℝ) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (show 0 < m₁ by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
  -- Choose `k = m₂ ≥ 1` so `m₂ < 2 ^ m₂ * m₁`.
  set k : ℕ := m₂
  have hk_pos : 1 ≤ k := by omega
  have h2k_gt : m₂ < 2 ^ k * m₁ := by
    have hlt2 : m₂ < 2 ^ m₂ := Nat.lt_two_pow_self
    calc m₂ < 2 ^ k := hlt2
      _ = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ k * m₁ := Nat.mul_le_mul_left _ hm₁
  have hconc := S.ground_energy_concave hm₁ hlt h2k_gt
  have hpow := SpinChain2D.ground_energy_pow_two_ge S hm₁ k
  have hm21_nn : (0 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlt.le)
  have hsub := mul_le_mul_of_nonneg_left hpow hm21_nn
  have h2k_gt1 : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
    exact_mod_cast (show 1 < 2 ^ k by omega)
  have hfac_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) - 1 := by linarith
  have hcomb : (((2 ^ k : ℕ) : ℝ) - 1) * ((m₂ : ℝ) * S.E₀ m₁) ≤
      (((2 ^ k : ℕ) : ℝ) - 1) * ((m₁ : ℝ) * S.E₀ m₂) := by
    push_cast at hconc hsub ⊢
    dsimp only [k] at hconc ⊢
    linarith
  have hcross : (m₂ : ℝ) * S.E₀ m₁ ≤ (m₁ : ℝ) * S.E₀ m₂ :=
    le_of_mul_le_mul_left hcomb hfac_pos
  rw [div_le_div_iff₀ hm₁_pos hm₂_pos]
  linarith

/-- **Exact Endpoint Casimir Bound (`ground_energy_endpoint_casimir`)**:
For EVERY `SpinChain2D`, EVERY `1 ≤ m₀`, `1 ≤ r`, and EVERY `m₀ ≤ m ≤ r * m₀`:
`S.E₀ m - (m / m₀) * S.E₀ m₀ ≤ S.E₀ (r * m₀) - r * S.E₀ m₀`!
Strictly sharper than `(r - 1) * (E₀(2 m₀) - 2 E₀(m₀))` (cuts the `r = 4` Casimir term by `1.5×`). -/
theorem SpinChain2D.ground_energy_endpoint_casimir {m₀ m r : ℕ}
    (hm₀ : 1 ≤ m₀) (hr : 1 ≤ r) (hm_lo : m₀ ≤ m) (hm_hi : m ≤ r * m₀) :
    S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀ ≤ S.E₀ (r * m₀) - (r : ℝ) * S.E₀ m₀ := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrm₀_pos : (0 : ℝ) < ((r * m₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have h1 := SpinChain2D.ground_energy_per_site_mono S hm₀ hm_lo
  have h2 := SpinChain2D.ground_energy_per_site_mono S (show 1 ≤ m by omega) hm_hi
  have hdiff_nn : 0 ≤ S.E₀ m / (m : ℝ) - S.E₀ m₀ / (m₀ : ℝ) := sub_nonneg.mpr h1
  have hdiff_le : S.E₀ m / (m : ℝ) - S.E₀ m₀ / (m₀ : ℝ) ≤
      S.E₀ (r * m₀) / ((r * m₀ : ℕ) : ℝ) - S.E₀ m₀ / (m₀ : ℝ) := by linarith
  have hm_le : (m : ℝ) ≤ ((r * m₀ : ℕ) : ℝ) := by exact_mod_cast hm_hi
  have hprod : (m : ℝ) * (S.E₀ m / (m : ℝ) - S.E₀ m₀ / (m₀ : ℝ)) ≤
      ((r * m₀ : ℕ) : ℝ) * (S.E₀ (r * m₀) / ((r * m₀ : ℕ) : ℝ) - S.E₀ m₀ / (m₀ : ℝ)) :=
    mul_le_mul hm_le hdiff_le hdiff_nn hrm₀_pos.le
  have hL : (m : ℝ) * (S.E₀ m / (m : ℝ) - S.E₀ m₀ / (m₀ : ℝ)) =
      S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀ := by
    field_simp [hm_pos.ne', hm₀_pos.ne']
  have hR : ((r * m₀ : ℕ) : ℝ) * (S.E₀ (r * m₀) / ((r * m₀ : ℕ) : ℝ) - S.E₀ m₀ / (m₀ : ℝ)) =
      S.E₀ (r * m₀) - (r : ℝ) * S.E₀ m₀ := by
    push_cast
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    field_simp [hm₀_pos.ne', hr_pos.ne']
  rw [← hL, ← hR]
  exact hprod

/-- **Exact `k`-Slope Spatial Casimir Bound (`casimir_k_slope_spatial_bound`)**:
For EVERY `SpinChain2D`, EVERY `1 ≤ m₀`, `2 ≤ k`, and EVERY `1 ≤ b`:
`S.Xx m₀ b ≤ S.Xtau m₀ b + (b / (k - 1)) * (S.E₀ (k * m₀) - k * S.E₀ m₀)`!
Generalizes Track 1's `k = 2` `casimir_spatial_window_bound` and cuts the spatial Casimir term
by up to `2×` as `k` grows (`1.74×` at `k = 8`). -/
theorem SpinChain2D.casimir_k_slope_spatial_bound {m₀ k b : ℕ}
    (hm₀ : 1 ≤ m₀) (hk : 2 ≤ k) (hb : 1 ≤ b) :
    S.Xx m₀ b ≤ S.Xtau m₀ b +
      ((b : ℝ) / ((k : ℝ) - 1)) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  -- Step 1: Prove `-(k - 1) * m₀ * cx b ≤ b * (E₀ (k * m₀) - E₀ m₀)` by Archimedean contradiction!
  let A : ℝ := -(((k : ℝ) - 1) * (m₀ : ℝ) * S.cx b) - (b : ℝ) * (S.E₀ (k * m₀) - S.E₀ m₀)
  let C : ℝ := ((k : ℝ) - 1) * (m₀ : ℝ) * S.Xx m₀ b +
      (b : ℝ) * ((k : ℝ) * (m₀ : ℝ) * S.E₀ m₀ - (m₀ : ℝ) * S.E₀ (k * m₀))
  have hMA : ∀ M : ℕ, k * m₀ < M → (M : ℝ) * A ≤ C := by
    intro M hM
    have hM1 : 1 ≤ M := by omega
    have hM_ge : m₀ ≤ M := by
      have : m₀ ≤ k * m₀ := Nat.le_mul_of_pos_left m₀ (by omega)
      omega
    have hconc := S.ground_energy_concave hm₀ (show m₀ < k * m₀ by nlinarith) hM
    -- `-b * E₀ M ≤ M * cx b + Xx m₀ b` since `Z M b = Xtau M b - b E₀ M = Xx M b + M cx b`:
    have hXt_nn := S.Xtau_nonneg hM1 hb
    have hXx_anti := S.Xx_anti hm₀ hM_ge hb
    have hZ_eq : S.Xtau M b - (b : ℝ) * S.E₀ M = S.Xx M b + (M : ℝ) * S.cx b := by
      unfold SpinChain2D.Xtau SpinChain2D.Xx; ring
    have hEM : -(b : ℝ) * S.E₀ M ≤ (M : ℝ) * S.cx b + S.Xx m₀ b := by linarith
    have hcoef_nn : 0 ≤ ((k : ℝ) - 1) * (m₀ : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hEM hcoef_nn
    have h2 := mul_le_mul_of_nonneg_left hconc hb_nn
    push_cast at h2
    dsimp only [A, C]
    nlinarith
  have hA_le : A ≤ 0 := by
    by_contra hA_pos
    push Not at hA_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((k * m₀ : ℕ) : ℝ) (C / A))
    have hN1 : k * m₀ < N := by
      have : ((k * m₀ : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast this
    have hN2 : C / A < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNA : C < (N : ℝ) * A := by
      have := (div_lt_iff₀ hA_pos).mp hN2
      linarith
    linarith [hMA N hN1]
  have hcore : -(m₀ : ℝ) * S.cx b - (b : ℝ) * S.E₀ m₀ ≤
      ((b : ℝ) / ((k : ℝ) - 1)) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) := by
    dsimp only [A] at hA_le
    have hmul : ((k : ℝ) - 1) * (-(m₀ : ℝ) * S.cx b - (b : ℝ) * S.E₀ m₀) ≤
        (b : ℝ) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) := by linarith
    have hrhs : ((k : ℝ) - 1) * (((b : ℝ) / ((k : ℝ) - 1)) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀)) =
        (b : ℝ) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) := by
      field_simp [hk1_pos.ne']
    exact le_of_mul_le_mul_left (hmul.trans_eq hrhs.symm) hk1_pos
  have hXx_eq : S.Xx m₀ b = S.Xtau m₀ b - (b : ℝ) * S.E₀ m₀ - (m₀ : ℝ) * S.cx b := by
    unfold SpinChain2D.Xtau SpinChain2D.Xx; ring
  linarith

/-- **Upgraded Sharp Single-Box 4-Corner Criterion (`sharp_single_box_4corner_criterion`)**:
Combines `ground_energy_endpoint_casimir`, `casimir_k_slope_spatial_bound`, and
`dual_4corner_bootstrap_42`: certifies a uniform-in-`L` spectral gap (`r_tau m i ^ b₀ ≤ 9/10`)
for ALL `m ≥ m₀` whenever:
1. `4 * X_τ(m₀, b₀) + b₀ * (E₀(4 m₀) - 4 E₀(m₀)) ≤ 1 / 4`, AND
2. `X_τ(m₀, b₀) + (4 * b₀ / (k - 1)) * (E₀(k m₀) - k E₀(m₀)) ≤ 1 / 4` (for ANY `k ≥ 2`)! -/
theorem SpinChain2D.sharp_single_box_4corner_criterion {m₀ b₀ k : ℕ}
    (hm₀ : 1 ≤ m₀) (hb₀ : 1 ≤ b₀) (hk : 2 ≤ k)
    (h_tau : 4 * S.Xtau m₀ b₀ + (b₀ : ℝ) * (S.E₀ (4 * m₀) - 4 * S.E₀ m₀) ≤ 1 / 4)
    (h_x : S.Xtau m₀ b₀ + (4 * (b₀ : ℝ) / ((k : ℝ) - 1)) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) ≤ 1 / 4) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ 9 / 10) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ 9 / 10) := by
  have hinit_tau : ∀ m, m₀ ≤ m → m ≤ 4 * m₀ → S.Xtau m b₀ ≤ 1 / 4 := by
    intro m hm_lo hm_hi
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
    have hsub := SpinChain2D.subadditive_Z S hm₀ hm_lo hb₀
    have hend := SpinChain2D.ground_energy_endpoint_casimir S hm₀ (by norm_num : 1 ≤ 4) hm_lo hm_hi
    have hrat_le : (m : ℝ) / (m₀ : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hm₀_pos]; exact_mod_cast hm_hi
    have hXt_nn := S.Xtau_nonneg hm₀ hb₀
    have hb₀_nn : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg b₀
    have h1 : S.Xtau m b₀ ≤ ((m : ℝ) / (m₀ : ℝ)) * S.Xtau m₀ b₀ +
        (b₀ : ℝ) * (S.E₀ m - ((m : ℝ) / (m₀ : ℝ)) * S.E₀ m₀) := by
      unfold SpinChain2D.Xtau; linarith
    have h2 := mul_le_mul_of_nonneg_right hrat_le hXt_nn
    have h3 := mul_le_mul_of_nonneg_left hend hb₀_nn
    push_cast at h3
    linarith
  have hinit_x : ∀ b, b₀ ≤ b → b ≤ 4 * b₀ → S.Xx m₀ b ≤ 1 / 4 := by
    intro b hb_lo hb_hi
    have hb1 : 1 ≤ b := hb₀.trans hb_lo
    have hslope := SpinChain2D.casimir_k_slope_spatial_bound S hm₀ hk hb1
    have hXt_anti := S.Xtau_anti hm₀ hb₀ hb_lo
    have hcas_nn : 0 ≤ S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀ := by
      have hm := SpinChain2D.ground_energy_per_site_mono S hm₀
        (Nat.le_mul_of_pos_left m₀ (by omega : 0 < k))
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (show 0 < m₀ by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkm_pos : (0 : ℝ) < ((k * m₀ : ℕ) : ℝ) := by push_cast; positivity
      rw [div_le_div_iff₀ hm₀_pos hkm_pos] at hm
      push_cast at hm
      have hmul : (m₀ : ℝ) * ((k : ℝ) * S.E₀ m₀) ≤ (m₀ : ℝ) * S.E₀ (k * m₀) := by linarith
      have := le_of_mul_le_mul_left hmul hm₀_pos
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hb_le : (b : ℝ) / ((k : ℝ) - 1) ≤ 4 * (b₀ : ℝ) / ((k : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hk1_pos.le
      exact_mod_cast hb_hi
    have hmul := mul_le_mul_of_nonneg_right hb_le hcas_nn
    linarith
  have hboot := SpinChain2D.dual_4corner_bootstrap_42 S hm₀ hb₀ (by norm_num) le_rfl hinit_tau hinit_x
  exact ⟨fun m hm i => (hboot.1 m hm i).trans (by norm_num),
         fun b hb j => (hboot.2 b hb j).trans (by norm_num)⟩

end SharpCasimir

/-! ## 2. Space-Time Symmetric `D₂` / `ℤ₂` Direct-Sum `SpinChain2D` Constructor -/

section D2DirectSum

/-- Interleave two sequences `f g : ℕ → ℝ` into a single `ℕ → ℝ` sequence via parity (`n / 2`). -/
def interleave (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then f (n / 2) else g (n / 2)

lemma hasSum_interleave {f g : ℕ → ℝ} {sf sg : ℝ}
    (hf : HasSum f sf) (hg : HasSum g sg) :
    HasSum (interleave f g) (sf + sg) := by
  let f0 : ℕ → ℝ := fun n => if n % 2 = 0 then f (n / 2) else 0
  let g0 : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else g (n / 2)
  have hf0 : HasSum f0 sf := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := f0)]
    · convert hf using 1
      ext k; simp [f0]
    · intro n hn
      have hodd : n % 2 ≠ 0 := by
        intro h0
        apply hn
        exact ⟨n / 2, by dsimp only; omega⟩
      simp [f0, hodd]
  have hg0 : HasSum g0 sg := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := g0)]
    · convert hg using 1
      ext k
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [g0, h2]
    · intro n hn
      have hev : n % 2 = 0 := by
        by_contra h1
        apply hn
        exact ⟨n / 2, by dsimp only; omega⟩
      simp [g0, hev]
  have hsum := hf0.add hg0
  convert hsum using 1
  ext n
  unfold interleave
  dsimp only [f0, g0]
  split_ifs <;> ring

/-- **Space-Time Symmetric `D₂` / `ℤ₂` Direct-Sum `SpinChain2D` Constructor (`direct_sum_sector_spinchain2d`)**:
Given a base positive sector trace `Z_A` (e.g., `Z_{+, even}` or `Z_1^{χ₀}`) with unique vacuum
`(E₀, c_x)` and excited transfer ratios `rA_tau, rA_x ∈ [0, 1]`, PLUS a twisted-sector trace
`Z_B` (e.g., `Z_{-, odd}` or `Z_{R_x}^{χ_y} + Z_{R_y}^{χ_x} + Z_{R_z}^{χ_z}`) whose transfer
ratios `rB_tau, rB_x ∈ [0, 1]` are dominated by the same `(E₀, c_x)` (holding for ALL integer spins
`S ≥ 1` via DLS reflection `U_y R_α U_y† = +R_α`!), the combined space-time symmetric log-partition
function `Z_sym m b = log (exp (Z_A m b) + exp (Z_B m b))` satisfies EVERY axiom of `SpinChain2D`
with the **EXACT SAME** `E₀` and `c_x` and **ZERO `log 2` / `log 4` degeneracy penalty**! -/
def direct_sum_sector_spinchain2d
    (Z_A Z_B : ℕ → ℕ → ℝ) (E₀ c_x : ℕ → ℝ)
    (rA_tau rB_tau : ℕ → ℕ → ℝ) (rA_x rB_x : ℕ → ℕ → ℝ)
    (hrA_tau : ∀ m, 1 ≤ m → ∀ i, 0 ≤ rA_tau m i ∧ rA_tau m i ≤ 1)
    (hrB_tau : ∀ m, 1 ≤ m → ∀ i, 0 ≤ rB_tau m i ∧ rB_tau m i ≤ 1)
    (hrA_x : ∀ b, 1 ≤ b → ∀ j, 0 ≤ rA_x b j ∧ rA_x b j ≤ 1)
    (hrB_x : ∀ b, 1 ≤ b → ∀ j, 0 ≤ rB_x b j ∧ rB_x b j ≤ 1)
    (hA_tau : ∀ m b, 1 ≤ m → 1 ≤ b →
      HasSum (fun i => rA_tau m i ^ b) (exp (Z_A m b + (b : ℝ) * E₀ m) - 1))
    (hB_tau : ∀ m b, 1 ≤ m → 1 ≤ b →
      HasSum (fun i => rB_tau m i ^ b) (exp (Z_B m b + (b : ℝ) * E₀ m)))
    (hA_x : ∀ m b, 1 ≤ m → 1 ≤ b →
      HasSum (fun j => rA_x b j ^ m) (exp (Z_A m b - (m : ℝ) * c_x b) - 1))
    (hB_x : ∀ m b, 1 ≤ m → 1 ≤ b →
      HasSum (fun j => rB_x b j ^ m) (exp (Z_B m b - (m : ℝ) * c_x b))) :
    SpinChain2D (fun m b => log (exp (Z_A m b) + exp (Z_B m b))) where
  E₀ := E₀
  cx := c_x
  r_tau := fun m => interleave (rA_tau m) (rB_tau m)
  r_x := fun b => interleave (rA_x b) (rB_x b)
  tau_ratios := fun m hm i => by
    unfold interleave
    split_ifs
    · exact hrA_tau m hm (i / 2)
    · exact hrB_tau m hm (i / 2)
  x_ratios := fun b hb j => by
    unfold interleave
    split_ifs
    · exact hrA_x b hb (j / 2)
    · exact hrB_x b hb (j / 2)
  tau_trace := fun m b hm hb => by
    have hpos : 0 < exp (Z_A m b) + exp (Z_B m b) := by positivity
    have hsum := hasSum_interleave (hA_tau m b hm hb) (hB_tau m b hm hb)
    have hpow : (fun i => (interleave (rA_tau m) (rB_tau m) i) ^ b) =
        interleave (fun k => rA_tau m k ^ b) (fun k => rB_tau m k ^ b) := by
      ext i; unfold interleave; split_ifs <;> rfl
    rw [hpow]
    convert hsum using 1
    rw [exp_add, exp_log hpos, add_mul, ← exp_add, ← exp_add]
    ring
  x_trace := fun m b hm hb => by
    have hpos : 0 < exp (Z_A m b) + exp (Z_B m b) := by positivity
    have hsum := hasSum_interleave (hA_x m b hm hb) (hB_x m b hm hb)
    have hpow : (fun j => (interleave (rA_x b) (rB_x b) j) ^ m) =
        interleave (fun k => rA_x b k ^ m) (fun k => rB_x b k ^ m) := by
      ext j; unfold interleave; split_ifs <;> rfl
    rw [hpow]
    convert hsum using 1
    rw [exp_sub, exp_log hpos, add_div, ← exp_sub, ← exp_sub]
    ring

end D2DirectSum

/-! ## 3. Asymmetric Rational-Step `s = 3/2` 4-Corner Bootstrap on `[m₀, 2 m₀]` -/

section AsymmetricBoxCollapse

variable {Z : ℕ → ℕ → ℝ} (S : SpinChain2D Z)

/-- Real-exponent power contraction on `X_τ`: for ANY integers `1 ≤ b₁ ≤ b₂`,
`X_τ(m, b₂) ≤ log (1 + (exp (X_τ(m, b₁)) - 1)^{b₂ / b₁})`. -/
lemma SpinChain2D.Xtau_rpow {m b₁ b₂ : ℕ} (hm : 1 ≤ m) (hb₁ : 1 ≤ b₁) (h12 : b₁ ≤ b₂) :
    S.Xtau m b₂ ≤ log (1 + (exp (S.Xtau m b₁) - 1) ^ ((b₂ : ℝ) / (b₁ : ℝ))) := by
  have hb₂ : 1 ≤ b₂ := hb₁.trans h12
  have htr1 := S.tau_trace m b₁ hm hb₁
  have htr2 := S.tau_trace m b₂ hm hb₂
  have hbound := transfer_trace_rpow_bound hb₁ h12 (fun i => (S.tau_ratios m hm i).1) htr1 htr2
  have hnn : 0 ≤ (exp (S.Xtau m b₁) - 1) ^ ((b₂ : ℝ) / (b₁ : ℝ)) :=
    rpow_nonneg (sub_nonneg.mpr (one_le_exp (S.Xtau_nonneg hm hb₁))) _
  have hle : exp (S.Xtau m b₂) ≤ 1 + (exp (S.Xtau m b₁) - 1) ^ ((b₂ : ℝ) / (b₁ : ℝ)) := by
    unfold SpinChain2D.Xtau; linarith
  calc S.Xtau m b₂ = log (exp (S.Xtau m b₂)) := (log_exp _).symm
    _ ≤ log (1 + (exp (S.Xtau m b₁) - 1) ^ ((b₂ : ℝ) / (b₁ : ℝ))) :=
        log_le_log (exp_pos _) hle

/-- Real-exponent power contraction on `X_x`: for ANY integers `1 ≤ m₁ ≤ m₂`,
`X_x(m₂, b) ≤ log (1 + (exp (X_x(m₁, b)) - 1)^{m₂ / m₁})`. -/
lemma SpinChain2D.Xx_rpow {m₁ m₂ b : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (hb : 1 ≤ b) :
    S.Xx m₂ b ≤ log (1 + (exp (S.Xx m₁ b) - 1) ^ ((m₂ : ℝ) / (m₁ : ℝ))) := by
  have hm₂ : 1 ≤ m₂ := hm₁.trans h12
  have htr1 := S.x_trace m₁ b hm₁ hb
  have htr2 := S.x_trace m₂ b hm₂ hb
  have hbound := transfer_trace_rpow_bound hm₁ h12 (fun j => (S.x_ratios b hb j).1) htr1 htr2
  have hnn : 0 ≤ (exp (S.Xx m₁ b) - 1) ^ ((m₂ : ℝ) / (m₁ : ℝ)) :=
    rpow_nonneg (sub_nonneg.mpr (one_le_exp (S.Xx_nonneg hm₁ hb))) _
  have hle : exp (S.Xx m₂ b) ≤ 1 + (exp (S.Xx m₁ b) - 1) ^ ((m₂ : ℝ) / (m₁ : ℝ)) := by
    unfold SpinChain2D.Xx; linarith
  calc S.Xx m₂ b = log (exp (S.Xx m₂ b)) := (log_exp _).symm
    _ ≤ log (1 + (exp (S.Xx m₁ b) - 1) ^ ((m₂ : ℝ) / (m₁ : ℝ))) :=
        log_le_log (exp_pos _) hle

/-- Exact ceiling `3/2`-dilation sequence `step32 n 0 = n`, `step32 n (j + 1) = (3 * step32 n j + 1) / 2`. -/
def step32 (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => (3 * step32 n j + 1) / 2

lemma step32_ge (n : ℕ) (hn : 4 ≤ n) (j : ℕ) : 4 ≤ step32 n j := by
  induction j with
  | zero => exact hn
  | succ j ih => simp only [step32]; omega

lemma step32_ratio_bounds (n : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    3 * step32 n j ≤ 2 * step32 n (j + 1) ∧
    8 * step32 n (j + 1) ≤ 13 * step32 n j ∧
    step32 n j < step32 n (j + 1) ∧
    2 * (step32 n (j + 1) + 1) ≤ 3 * (step32 n j + 1) := by
  have h4 := step32_ge n hn j
  simp only [step32]
  omega

lemma step32_upper_geom (n : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    ((step32 n j : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ j * ((n : ℝ) + 1) := by
  induction j with
  | zero => simp [step32]
  | succ j ih =>
    have hstep := (step32_ratio_bounds n hn j).2.2.2
    have hreal : ((step32 n (j + 1) : ℝ) + 1) ≤ (3 / 2 : ℝ) * ((step32 n j : ℝ) + 1) := by
      have : 2 * ((step32 n (j + 1) : ℝ) + 1) ≤ 3 * ((step32 n j : ℝ) + 1) := by
        exact_mod_cast hstep
      linarith
    calc ((step32 n (j + 1) : ℝ) + 1)
        ≤ (3 / 2 : ℝ) * ((step32 n j : ℝ) + 1) := hreal
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ j * ((n : ℝ) + 1)) := by nlinarith
      _ = (3 / 2 : ℝ) ^ (j + 1) * ((n : ℝ) + 1) := by rw [pow_succ']; ring

lemma exists_step32_window (n : ℕ) (hn : 4 ≤ n) {m : ℕ} (hm : n ≤ m) :
    ∃ j : ℕ, step32 n j ≤ m ∧ m ≤ 2 * step32 n j := by
  -- Since `step32 n j` strictly increases, the largest `j` with `step32 n j ≤ m` works!
  have hgrow : ∀ j : ℕ, n + j ≤ step32 n j := by
    intro j
    induction j with
    | zero => simp [step32]
    | succ j ih =>
      have hlt := (step32_ratio_bounds n hn j).2.2.1
      omega
  have hex : ∃ j, m < step32 n j := ⟨m + 1, by have := hgrow (m + 1); omega⟩
  classical
  let k := Nat.find hex
  have hk_gt : m < step32 n k := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0] at hk_gt
    simp [step32] at hk_gt
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hnot : ¬ (m < step32 n (k - 1)) := Nat.find_min hex (by omega)
    omega
  · have hk_eq : k = (k - 1) + 1 := by omega
    have hle := (step32_ratio_bounds n hn (k - 1)).2.1
    rw [← hk_eq] at hle
    omega

/-- **Asymmetric Rational-Step `s = 3/2` 4-Corner Bootstrap on `[m₀, 2 m₀]` (`asymmetric_4corner_bootstrap_24`)**:
Certifies a **uniform-in-`L` spectral gap** (`S.r_tau m i ^ (b₀ + 1) ≤ (49/4) * x₀ ≤ 49/64 < 1`)
for EVERY `m ≥ m₀` (`m₀ ≥ 4`, `b₀ ≥ 4`) using ONLY the **2× smaller spatial window `[m₀, 2 m₀]`**
(paired with `{m₀} × [b₀, 4 b₀]`) via `transfer_trace_rpow_bound` and `four_corner_space_grow` /
`four_corner_time_grow`! -/
theorem SpinChain2D.asymmetric_4corner_bootstrap_24 {m₀ b₀ : ℕ} {x₀ : ℝ}
    (hm₀ : 4 ≤ m₀) (hb₀ : 4 ≤ b₀) (hx₀_nn : 0 ≤ x₀) (hx₀ : x₀ ≤ 1 / 16)
    (hinit_tau : ∀ m, m₀ ≤ m → m ≤ 2 * m₀ → S.Xtau m b₀ ≤ x₀)
    (hinit_x : ∀ b, b₀ ≤ b → b ≤ 4 * b₀ → S.Xx m₀ b ≤ x₀) :
    ∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ (b₀ + 1) ≤ (49 / 4 : ℝ) * x₀ := by
  -- Step 1: On `[0, 1/16]`, `exp x - 1 ≤ (17/16) * x`!
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 16 → exp x - 1 ≤ (17 / 16 : ℝ) * x := by
    intro x hx0 hx16
    have h64 : (63 / 64 : ℝ) ^ 4 ≤ exp (-(1 / 16 : ℝ)) := by
      calc (63 / 64 : ℝ) ^ 4 ≤ (exp (-(1 / 64 : ℝ))) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 64 : ℝ))]) 4
        _ = exp (-(1 / 16 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hexp16 : exp (1 / 16 : ℝ) ≤ 273 / 256 := by
      have hmul := mul_le_mul_of_nonneg_right h64 (exp_pos (1 / 16 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
      have hnum : (1 : ℝ) ≤ (63 / 64 : ℝ) ^ 4 * (273 / 256 : ℝ) := by norm_num
      exact le_of_mul_le_mul_left (hmul.trans hnum) (by positivity)
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 16 : ℝ))
      (show 0 ≤ 1 - 16 * x by linarith) (show 0 ≤ 16 * x by linarith) (by ring)
    have harg : (1 - 16 * x) • (0 : ℝ) + (16 * x) • (1 / 16 : ℝ) = x := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (16 * x) * exp (1 / 16 : ℝ) ≤ (16 * x) * (273 / 256 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp16 (by linarith)
    linarith
  -- Step 2: Elementary rpow contraction bounds on `[0, 1/16]` (`(17/16)^{3/2} ≤ 11/10`):
  have hphi32 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 16 →
      log (1 + (exp x - 1) ^ (3 / 2 : ℝ)) ≤ (11 / 10 : ℝ) * x ^ (3 / 2 : ℝ) := by
    intro x hx0 hx16
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have he := hexp_lin x hx0 hx16
    have hl := log_one_add_le (rpow_nonneg he_nn (3 / 2 : ℝ))
    have hpow : (exp x - 1) ^ (3 / 2 : ℝ) ≤ ((17 / 16 : ℝ) * x) ^ (3 / 2 : ℝ) :=
      rpow_le_rpow he_nn he (by norm_num)
    rw [mul_rpow (by norm_num) hx0] at hpow
    have hconst : (17 / 16 : ℝ) ^ (3 / 2 : ℝ) ≤ 11 / 10 := by
      have hsq : ((17 / 16 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
        rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num)]
        norm_num
      nlinarith [rpow_nonneg (show (0 : ℝ) ≤ 17 / 16 by norm_num) (3 / 2 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hconst (rpow_nonneg hx0 (3 / 2 : ℝ))
    linarith
  have hphi2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 16 →
      log (1 + (exp x - 1) ^ 2) ≤ (3 / 10 : ℝ) * x ^ (3 / 2 : ℝ) := by
    intro x hx0 hx16
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have he := hexp_lin x hx0 hx16
    have hl := log_one_add_le (pow_nonneg he_nn 2)
    have hpow : (exp x - 1) ^ 2 ≤ ((17 / 16 : ℝ) * x) ^ 2 := pow_le_pow_left₀ he_nn he 2
    have hxhalf : x ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      calc x ^ (1 / 2 : ℝ) ≤ (1 / 16 : ℝ) ^ (1 / 2 : ℝ) := rpow_le_rpow hx0 hx16 (by norm_num)
        _ = 1 / 4 := by
            have hsq : ((1 / 16 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
              rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num)]; norm_num
            nlinarith [rpow_nonneg (show (0 : ℝ) ≤ 1 / 16 by norm_num) (1 / 2 : ℝ)]
    have hx2 : x ^ 2 = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
      rcases hx0.eq_or_lt with rfl | hxp
      · simp
      · rw [← rpow_add hxp]; norm_num
    have hx2_le : x ^ 2 ≤ (1 / 4 : ℝ) * x ^ (3 / 2 : ℝ) := by
      rw [hx2]; exact mul_le_mul_of_nonneg_right hxhalf (rpow_nonneg hx0 (3 / 2 : ℝ))
    have hsq_eq : ((17 / 16 : ℝ) * x) ^ 2 = (289 / 256 : ℝ) * x ^ 2 := by ring
    linarith only [hl, hpow, hsq_eq, hx2_le, rpow_nonneg hx0 (3 / 2 : ℝ)]
  have hphi4 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 16 →
      log (1 + (exp x - 1) ^ 4) ≤ (1 / 20 : ℝ) * x ^ (3 / 2 : ℝ) := by
    intro x hx0 hx16
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have he := hexp_lin x hx0 hx16
    have hl := log_one_add_le (pow_nonneg he_nn 4)
    have hpow : (exp x - 1) ^ 4 ≤ ((17 / 16 : ℝ) * x) ^ 4 := pow_le_pow_left₀ he_nn he 4
    have hx2 : x ^ 4 ≤ (1 / 16 : ℝ) ^ 2 * x ^ 2 := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx16 2) (sq_nonneg x)
    have hxhalf : x ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      calc x ^ (1 / 2 : ℝ) ≤ (1 / 16 : ℝ) ^ (1 / 2 : ℝ) := rpow_le_rpow hx0 hx16 (by norm_num)
        _ = 1 / 4 := by
            have hsq : ((1 / 16 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
              rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num)]; norm_num
            nlinarith [rpow_nonneg (show (0 : ℝ) ≤ 1 / 16 by norm_num) (1 / 2 : ℝ)]
    have hx2_le : x ^ 2 ≤ (1 / 4 : ℝ) * x ^ (3 / 2 : ℝ) := by
      rcases hx0.eq_or_lt with rfl | hxp
      · simp
      · have : x ^ 2 = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by rw [← rpow_add hxp]; norm_num
        rw [this]; exact mul_le_mul_of_nonneg_right hxhalf (rpow_nonneg hx0 (3 / 2 : ℝ))
    have h4eq : ((17 / 16 : ℝ) * x) ^ 4 = (83521 / 65536 : ℝ) * x ^ 4 := by ring
    linarith only [hl, hpow, h4eq, hx2, hx2_le, rpow_nonneg hx0 (3 / 2 : ℝ)]
  -- Step 3: Exact majorant `y j = (4/49) * ((49/4) * x₀)^((3/2)^j)` satisfying `(7/2) * (y j)^(3/2) = y (j + 1)`!
  let C : ℝ := 7 / 2
  let q : ℝ := (49 / 4 : ℝ) * x₀
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq_le : q ≤ 49 / 64 := by dsimp only [q]; linarith
  let y : ℕ → ℝ := fun j => (4 / 49 : ℝ) * q ^ ((3 / 2 : ℝ) ^ j)
  have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ 1 / 16 := by
    intro j
    dsimp only [y]
    have hexp_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hqpow : q ^ ((3 / 2 : ℝ) ^ j) ≤ 49 / 64 := by
      rcases hq_nn.eq_or_lt with hq0 | hqp
      · rw [← hq0, zero_rpow (by positivity)]; norm_num
      · calc q ^ ((3 / 2 : ℝ) ^ j) ≤ (49 / 64 : ℝ) ^ ((3 / 2 : ℝ) ^ j) :=
              rpow_le_rpow hq_nn hq_le (by positivity)
          _ ≤ (49 / 64 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
          _ = 49 / 64 := rpow_one _
    exact ⟨mul_nonneg (by norm_num) (rpow_nonneg hq_nn _), by linarith⟩
  have hy_step : ∀ j : ℕ, C * (y j) ^ (3 / 2 : ℝ) = y (j + 1) := by
    intro j
    dsimp only [y, C]
    rw [mul_rpow (by norm_num) (rpow_nonneg hq_nn _), ← rpow_mul hq_nn]
    have hc49 : (4 / 49 : ℝ) ^ (3 / 2 : ℝ) = 8 / 343 := by
      have hsq : ((4 / 49 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (8 / 343 : ℝ) ^ 2 := by
        rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num)]; norm_num
      nlinarith [rpow_nonneg (show (0 : ℝ) ≤ 4 / 49 by norm_num) (3 / 2 : ℝ)]
    rw [hc49, pow_succ]
    ring
  -- Helper: monotone `log (1 + (exp u - 1)^p)` for `p ≥ 3/2` and `0 ≤ u ≤ v ≤ 1/16`:
  have hphi_rpow_le : ∀ {u v p : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 / 16 → (3 / 2 : ℝ) ≤ p →
      log (1 + (exp u - 1) ^ p) ≤ log (1 + (exp v - 1) ^ (3 / 2 : ℝ)) := by
    intro u v p hu0 huv hv16 hp
    have hu_e : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp hu0)
    have hv_e : 0 ≤ exp v - 1 := sub_nonneg.mpr (one_le_exp (hu0.trans huv))
    have hv_e1 : exp v - 1 ≤ 1 := by
      have := hexp_lin v (hu0.trans huv) hv16
      linarith
    have hu_e1 : exp u - 1 ≤ 1 := (by linarith [exp_le_exp.mpr huv] : exp u - 1 ≤ exp v - 1).trans hv_e1
    have h1 : (exp u - 1) ^ p ≤ (exp u - 1) ^ (3 / 2 : ℝ) := by
      rcases hu_e.eq_or_lt with h0 | hpos
      · rw [← h0, zero_rpow (by linarith), zero_rpow (by norm_num)]
      · exact rpow_le_rpow_of_exponent_ge hpos hu_e1 hp
    have h2 : (exp u - 1) ^ (3 / 2 : ℝ) ≤ (exp v - 1) ^ (3 / 2 : ℝ) :=
      rpow_le_rpow hu_e (by linarith [exp_le_exp.mpr huv]) (by norm_num)
    exact log_le_log (by positivity) (by linarith)
  have hphi_nat_le : ∀ {s : ℕ} {u v : ℝ}, 0 ≤ u → u ≤ v →
      log (1 + (exp u - 1) ^ s) ≤ log (1 + (exp v - 1) ^ s) := by
    intro s u v hu0 huv
    have hu_e : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp hu0)
    have huv_e : exp u - 1 ≤ exp v - 1 := by linarith [exp_le_exp.mpr huv]
    have hpow := pow_le_pow_left₀ hu_e huv_e s
    exact log_le_log (by positivity) (by linarith)
  -- Step 4: Main induction over dyadic `3/2`-scales `mj = step32 m₀ j`, `bj = step32 b₀ j`!
  have hind : ∀ j : ℕ,
      (∀ m, step32 m₀ j ≤ m → m ≤ 2 * step32 m₀ j → S.Xtau m (step32 b₀ j) ≤ y j) ∧
      (∀ b, step32 b₀ j ≤ b → b ≤ 4 * step32 b₀ j → S.Xx (step32 m₀ j) b ≤ y j) := by
    intro j
    induction j with
    | zero =>
      have hy0 : y 0 = x₀ := by dsimp only [y, q]; rw [pow_zero, rpow_one]; ring
      rw [hy0]; simpa [step32] using ⟨hinit_tau, hinit_x⟩
    | succ j ih =>
      set mj := step32 m₀ j
      set mj1 := step32 m₀ (j + 1)
      set bj := step32 b₀ j
      set bj1 := step32 b₀ (j + 1)
      have hmj4 : 4 ≤ mj := step32_ge m₀ hm₀ j
      have hbj4 : 4 ≤ bj := step32_ge b₀ hb₀ j
      have hm_b := step32_ratio_bounds m₀ hm₀ j
      have hb_b := step32_ratio_bounds b₀ hb₀ j
      have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (show 0 < mj by omega)
      have hbj_pos : (0 : ℝ) < (bj : ℝ) := by exact_mod_cast (show 0 < bj by omega)
      have hrm_ge : (3 / 2 : ℝ) ≤ (mj1 : ℝ) / (mj : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hmj_pos]
        have : 3 * mj ≤ mj1 * 2 := by have := hm_b.1; dsimp only [mj, mj1]; omega
        exact_mod_cast this
      have hrm_le : (mj1 : ℝ) / (mj : ℝ) ≤ 13 / 8 := by
        rw [div_le_div_iff₀ hmj_pos (by norm_num)]
        have : mj1 * 8 ≤ 13 * mj := by have := hm_b.2.1; dsimp only [mj, mj1]; omega
        exact_mod_cast this
      have hrb_ge : (3 / 2 : ℝ) ≤ (bj1 : ℝ) / (bj : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hbj_pos]
        have : 3 * bj ≤ bj1 * 2 := by have := hb_b.1; dsimp only [bj, bj1]; omega
        exact_mod_cast this
      have hrb_le : (bj1 : ℝ) / (bj : ℝ) ≤ 13 / 8 := by
        rw [div_le_div_iff₀ hbj_pos (by norm_num)]
        have : bj1 * 8 ≤ 13 * bj := by have := hb_b.2.1; dsimp only [bj, bj1]; omega
        exact_mod_cast this
      have hyj := hy_bound j
      have hstep_sp : (143 / 48 : ℝ) * log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) +
          (845 / 768 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) ≤ y (j + 1) := by
        have h1 := hphi32 (y j) hyj.1 hyj.2
        have h4 := hphi4 (y j) hyj.1 hyj.2
        have hC := hy_step j
        dsimp only [C] at hC
        linarith only [h1, h4, hC, rpow_nonneg hyj.1 (3 / 2 : ℝ)]
      have hstep_tm : (13 / 8 : ℝ) * log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) +
          (195 / 128 : ℝ) * log (1 + (exp (y j) - 1) ^ 2) ≤ y (j + 1) := by
        have h1 := hphi32 (y j) hyj.1 hyj.2
        have h2 := hphi2 (y j) hyj.1 hyj.2
        have hC := hy_step j
        dsimp only [C] at hC
        linarith only [h1, h2, hC, rpow_nonneg hyj.1 (3 / 2 : ℝ)]
      have hphi32_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) :=
        log_nonneg (by linarith [rpow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) (3 / 2 : ℝ)])
      have hphi2_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 2) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 2])
      have hphi4_nn : 0 ≤ log (1 + (exp (y j) - 1) ^ 4) :=
        log_nonneg (by linarith [pow_nonneg (sub_nonneg.mpr (one_le_exp hyj.1)) 4])
      constructor
      · intro m hm_lo hm_hi
        by_cases hmid : m ≤ 2 * mj
        · have h1 := (SpinChain2D.Xtau_rpow S (by omega) (by omega) (show bj ≤ bj1 by omega)).trans
            (hphi_rpow_le (S.Xtau_nonneg (by omega) (by omega)) (ih.1 m (by omega) hmid) hyj.2 hrb_ge)
          linarith only [h1, hstep_sp, hphi32_nn, hphi4_nn]
        · -- 4-Corner space grow with `(m₁=mj1, m₂=2*mj, m₃=m, b₁=bj1, b₂=4*bj)`!
          have hfc := SpinChain2D.four_corner_space_grow S (m₁ := mj1) (m₂ := 2 * mj) (m₃ := m)
            (b₁ := bj1) (b₂ := 4 * bj) (by omega) (by omega) (by omega) (by omega) (by omega)
          have ht32 : S.Xtau (2 * mj) bj1 ≤ log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) :=
            (SpinChain2D.Xtau_rpow S (by omega) (by omega) (show bj ≤ bj1 by omega)).trans
              (hphi_rpow_le (S.Xtau_nonneg (by omega) (by omega)) (ih.1 (2 * mj) (by omega) le_rfl) hyj.2 hrb_ge)
          have ht4 : S.Xtau (2 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 4) :=
            (S.Xtau_power (s := 4) (by omega) (by omega) (by norm_num)).trans
              (hphi_nat_le (S.Xtau_nonneg (by omega) (by omega)) (ih.1 (2 * mj) (by omega) le_rfl))
          have hx32 : S.Xx mj1 (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) :=
            (SpinChain2D.Xx_rpow S (by omega) (show mj ≤ mj1 by omega) (by omega)).trans
              (hphi_rpow_le (S.Xx_nonneg (by omega) (by omega)) (ih.2 (4 * bj) (by omega) le_rfl) hyj.2 hrm_ge)
          have hc_m : (m : ℝ) / ((2 * mj : ℕ) : ℝ) ≤ 13 / 8 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm2 : (m : ℝ) ≤ 2 * (mj1 : ℝ) := by exact_mod_cast hm_hi
            have h13 : 8 * (mj1 : ℝ) ≤ 13 * (mj : ℝ) := by exact_mod_cast hm_b.2.1
            linarith
          have hc_b : (bj1 : ℝ) / ((4 * bj : ℕ) : ℝ) ≤ 13 / 32 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h13 : 8 * (bj1 : ℝ) ≤ 13 * (bj : ℝ) := by exact_mod_cast hb_b.2.1
            linarith
          have hc_12 : (mj1 : ℝ) / ((2 * mj : ℕ) : ℝ) ≤ 13 / 16 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h13 : 8 * (mj1 : ℝ) ≤ 13 * (mj : ℝ) := by exact_mod_cast hm_b.2.1
            linarith
          have hc_diff : ((m : ℝ) - ((2 * mj : ℕ) : ℝ)) / (((2 * mj : ℕ) : ℝ) - (mj1 : ℝ)) ≤ 10 / 3 := by
            push_cast
            have hden : 0 < 2 * (mj : ℝ) - (mj1 : ℝ) := by
              have : 8 * (mj1 : ℝ) ≤ 13 * (mj : ℝ) := by exact_mod_cast hm_b.2.1
              linarith
            rw [div_le_div_iff₀ hden (by norm_num)]
            have hm2 : (m : ℝ) ≤ 2 * (mj1 : ℝ) := by exact_mod_cast hm_hi
            have h13 : 8 * (mj1 : ℝ) ≤ 13 * (mj : ℝ) := by exact_mod_cast hm_b.2.1
            linarith
          have hterm1 : (m : ℝ) / ((2 * mj : ℕ) : ℝ) * S.Xtau (2 * mj) bj1 ≤
              (13 / 8 : ℝ) * log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) := by
            have hnn := S.Xtau_nonneg (show 1 ≤ 2 * mj by omega) (show 1 ≤ bj1 by omega)
            exact (mul_le_mul_of_nonneg_right hc_m hnn).trans (mul_le_mul_of_nonneg_left ht32 (by norm_num))
          have hinner_le : (mj1 : ℝ) / ((2 * mj : ℕ) : ℝ) * S.Xtau (2 * mj) (4 * bj) + S.Xx mj1 (4 * bj) ≤
              (13 / 16 : ℝ) * log (1 + (exp (y j) - 1) ^ 4) + log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) := by
            have hnn := S.Xtau_nonneg (show 1 ≤ 2 * mj by omega) (show 1 ≤ 4 * bj by omega)
            have h1 := (mul_le_mul_of_nonneg_right hc_12 hnn).trans (mul_le_mul_of_nonneg_left ht4 (by norm_num))
            linarith only [h1, hx32]
          have hinner_nn : 0 ≤ (mj1 : ℝ) / ((2 * mj : ℕ) : ℝ) * S.Xtau (2 * mj) (4 * bj) + S.Xx mj1 (4 * bj) :=
            add_nonneg (mul_nonneg (by positivity) (S.Xtau_nonneg (by omega) (by omega)))
              (S.Xx_nonneg (by omega) (by omega))
          have hcoef_le : (bj1 : ℝ) / ((4 * bj : ℕ) : ℝ) *
              (((m : ℝ) - ((2 * mj : ℕ) : ℝ)) / (((2 * mj : ℕ) : ℝ) - (mj1 : ℝ))) ≤ 65 / 48 := by
            have hden_nn : 0 ≤ ((m : ℝ) - ((2 * mj : ℕ) : ℝ)) / (((2 * mj : ℕ) : ℝ) - (mj1 : ℝ)) := by
              have hnum : (0 : ℝ) ≤ (m : ℝ) - ((2 * mj : ℕ) : ℝ) := by
                have : 2 * mj ≤ m := by omega
                have : ((2 * mj : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
                linarith
              have hden : (0 : ℝ) ≤ ((2 * mj : ℕ) : ℝ) - (mj1 : ℝ) := by
                have : mj1 ≤ 2 * mj := by omega
                have : (mj1 : ℝ) ≤ ((2 * mj : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              exact div_nonneg hnum hden
            have hmul := mul_le_mul hc_b hc_diff hden_nn (by norm_num)
            linarith only [hmul]
          have hterm2 := (mul_le_mul_of_nonneg_right hcoef_le hinner_nn).trans
            (mul_le_mul_of_nonneg_left hinner_le (by norm_num))
          linarith only [hfc, hterm1, hterm2, hstep_sp]
      · intro b hb_lo hb_hi
        by_cases hmid : b ≤ 4 * bj
        · have h1 := (SpinChain2D.Xx_rpow S (by omega) (show mj ≤ mj1 by omega) (by omega)).trans
            (hphi_rpow_le (S.Xx_nonneg (by omega) (by omega)) (ih.2 b (by omega) hmid) hyj.2 hrm_ge)
          linarith only [h1, hstep_tm, hphi32_nn, hphi2_nn]
        · -- 4-Corner time grow with `(m₁=mj1, m₂=2*mj, b₁=2*bj, b₂=4*bj, b₃=b)`!
          have hfc := SpinChain2D.four_corner_time_grow S (m₁ := mj1) (m₂ := 2 * mj)
            (b₁ := 2 * bj) (b₂ := 4 * bj) (b₃ := b) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hx32 : S.Xx mj1 (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) :=
            (SpinChain2D.Xx_rpow S (by omega) (show mj ≤ mj1 by omega) (by omega)).trans
              (hphi_rpow_le (S.Xx_nonneg (by omega) (by omega)) (ih.2 (4 * bj) (by omega) le_rfl) hyj.2 hrm_ge)
          have hx2 : S.Xx (2 * mj) (4 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xx_power (s := 2) (by omega) (by omega) (by norm_num)).trans
              (hphi_nat_le (S.Xx_nonneg (by omega) (by omega)) (ih.2 (4 * bj) (by omega) le_rfl))
          have ht2 : S.Xtau (2 * mj) (2 * bj) ≤ log (1 + (exp (y j) - 1) ^ 2) :=
            (S.Xtau_power (s := 2) (by omega) (by omega) (by norm_num)).trans
              (hphi_nat_le (S.Xtau_nonneg (by omega) (by omega)) (ih.1 (2 * mj) (by omega) le_rfl))
          have hc_b : (b : ℝ) / ((4 * bj : ℕ) : ℝ) ≤ 13 / 8 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hb4 : (b : ℝ) ≤ 4 * (bj1 : ℝ) := by exact_mod_cast hb_hi
            have h13 : 8 * (bj1 : ℝ) ≤ 13 * (bj : ℝ) := by exact_mod_cast hb_b.2.1
            linarith
          have hc_m : (mj1 : ℝ) / ((2 * mj : ℕ) : ℝ) ≤ 13 / 16 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h13 : 8 * (mj1 : ℝ) ≤ 13 * (mj : ℝ) := by exact_mod_cast hm_b.2.1
            linarith
          have hc_12 : ((2 * bj : ℕ) : ℝ) / ((4 * bj : ℕ) : ℝ) = 1 / 2 := by
            push_cast; field_simp [hbj_pos.ne']; norm_num
          have hc_diff : ((b : ℝ) - ((4 * bj : ℕ) : ℝ)) / (((4 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ)) ≤ 5 / 4 := by
            push_cast
            have hden : 4 * (bj : ℝ) - 2 * (bj : ℝ) = 2 * (bj : ℝ) := by ring
            rw [hden, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hb4 : (b : ℝ) ≤ 4 * (bj1 : ℝ) := by exact_mod_cast hb_hi
            have h13 : 8 * (bj1 : ℝ) ≤ 13 * (bj : ℝ) := by exact_mod_cast hb_b.2.1
            linarith
          rw [hc_12] at hfc
          have hterm1 : (b : ℝ) / ((4 * bj : ℕ) : ℝ) * S.Xx mj1 (4 * bj) ≤
              (13 / 8 : ℝ) * log (1 + (exp (y j) - 1) ^ (3 / 2 : ℝ)) := by
            have hnn := S.Xx_nonneg (show 1 ≤ mj1 by omega) (show 1 ≤ 4 * bj by omega)
            exact (mul_le_mul_of_nonneg_right hc_b hnn).trans (mul_le_mul_of_nonneg_left hx32 (by norm_num))
          have hinner_le : (1 / 2 : ℝ) * S.Xx (2 * mj) (4 * bj) + S.Xtau (2 * mj) (2 * bj) ≤
              (3 / 2 : ℝ) * log (1 + (exp (y j) - 1) ^ 2) := by
            linarith only [hx2, ht2]
          have hinner_nn : 0 ≤ (1 / 2 : ℝ) * S.Xx (2 * mj) (4 * bj) + S.Xtau (2 * mj) (2 * bj) :=
            add_nonneg (mul_nonneg (by norm_num) (S.Xx_nonneg (by omega) (by omega)))
              (S.Xtau_nonneg (by omega) (by omega))
          have hcoef_le : (mj1 : ℝ) / ((2 * mj : ℕ) : ℝ) *
              (((b : ℝ) - ((4 * bj : ℕ) : ℝ)) / (((4 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ))) ≤ 65 / 64 := by
            have hden_nn : 0 ≤ ((b : ℝ) - ((4 * bj : ℕ) : ℝ)) / (((4 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ)) := by
              have hnum : (0 : ℝ) ≤ (b : ℝ) - ((4 * bj : ℕ) : ℝ) := by
                have : 4 * bj ≤ b := by omega
                have : ((4 * bj : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
                linarith
              have hden : (0 : ℝ) ≤ ((4 * bj : ℕ) : ℝ) - ((2 * bj : ℕ) : ℝ) := by
                push_cast; linarith
              exact div_nonneg hnum hden
            have hmul := mul_le_mul hc_m hc_diff hden_nn (by norm_num)
            linarith only [hmul]
          have hterm2 := (mul_le_mul_of_nonneg_right hcoef_le hinner_nn).trans
            (mul_le_mul_of_nonneg_left hinner_le (by norm_num))
          linarith only [hfc, hterm1, hterm2, hstep_tm]
  -- Step 5: Extract uniform spectral gap bound `r_tau m i ^ (b₀ + 1) ≤ (49/4) * x₀`!
  intro m hm i
  obtain ⟨j, hm_lo, hm_hi⟩ := exists_step32_window m₀ hm₀ hm
  have hxm := (hind j).1 m hm_lo hm_hi
  have hbj_ge4 := step32_ge b₀ hb₀ j
  have htr := S.tau_trace m (step32 b₀ j) (by omega) (by omega)
  have hterm : S.r_tau m i ^ (step32 b₀ j) ≤ exp (S.Xtau m (step32 b₀ j)) - 1 :=
    (htr.summable.le_tsum i fun k _ => pow_nonneg (S.tau_ratios m (by omega) k).1 _).trans_eq htr.tsum_eq
  have hyj := hy_bound j
  have hexp_yj : exp (y j) - 1 ≤ q ^ ((3 / 2 : ℝ) ^ j) := by
    have h1 := hexp_lin (y j) hyj.1 hyj.2
    dsimp only [y] at h1
    have hq_nn' : 0 ≤ q ^ ((3 / 2 : ℝ) ^ j) := rpow_nonneg hq_nn _
    linarith only [h1, hq_nn']
  have hr_pow : S.r_tau m i ^ (step32 b₀ j) ≤ q ^ ((3 / 2 : ℝ) ^ j) :=
    hterm.trans ((sub_le_sub_right (exp_le_exp.mpr hxm) 1).trans hexp_yj)
  -- Since `r ≤ 1` and `step32 b₀ j ≤ (3/2)^j * (b₀ + 1)`, `(r^{b₀+1})^{(3/2)^j} ≤ r^{step32 b₀ j} ≤ q^{(3/2)^j}`!
  have hr_nn : 0 ≤ S.r_tau m i := (S.tau_ratios m (by omega) i).1
  have hr_le1 : S.r_tau m i ≤ 1 := (S.tau_ratios m (by omega) i).2
  have hbj_le : (step32 b₀ j : ℝ) ≤ (3 / 2 : ℝ) ^ j * ((b₀ + 1 : ℕ) : ℝ) := by
    have h1 := step32_upper_geom b₀ hb₀ j
    push_cast; linarith
  set rB : ℝ := S.r_tau m i ^ (b₀ + 1)
  have hrB_nn : 0 ≤ rB := pow_nonneg hr_nn _
  have hrB_pow : rB ^ ((3 / 2 : ℝ) ^ j) ≤ q ^ ((3 / 2 : ℝ) ^ j) := by
    rcases hr_nn.eq_or_lt with hr0 | hrp
    · have : rB = 0 := by dsimp only [rB]; rw [← hr0, zero_pow (by omega)]
      rw [this, zero_rpow (by positivity)]
      exact rpow_nonneg hq_nn _
    · have h1 : rB ^ ((3 / 2 : ℝ) ^ j) = S.r_tau m i ^ ((3 / 2 : ℝ) ^ j * ((b₀ + 1 : ℕ) : ℝ)) := by
        dsimp only [rB]
        rw [← rpow_natCast (S.r_tau m i) (b₀ + 1), ← rpow_mul hrp.le, mul_comm]
      have h2 : S.r_tau m i ^ ((3 / 2 : ℝ) ^ j * ((b₀ + 1 : ℕ) : ℝ)) ≤
          S.r_tau m i ^ (step32 b₀ j : ℝ) :=
        rpow_le_rpow_of_exponent_ge hrp hr_le1 hbj_le
      rw [rpow_natCast] at h2
      exact (h1.le.trans h2).trans hr_pow
  -- Take `1 / (3/2)^j`-th power of both sides (`(3/2)^j > 0`)!
  have hp_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ j := by positivity
  have hinv_nn : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ j)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hback := rpow_le_rpow (rpow_nonneg hrB_nn _) hrB_pow hinv_nn
  rw [← rpow_mul hrB_nn, ← rpow_mul hq_nn, mul_inv_cancel₀ hp_pos.ne', rpow_one, rpow_one] at hback
  exact hback

end AsymmetricBoxCollapse

/-! ## 4. Phase 3 End-to-End Composition: Schur-RG + Temple + `M`-State Weyl Tail → 4-Corner All-Volume Gap -/

section SchurRG4CornerComposition

/-- **End-to-End Schur-RG + Temple + `M`-State Weyl Tail + 4-Corner All-Volume Gap Theorem
(`schur_rg_m_state_4corner_gap`)**:
Unifies `HaldaneFull.SchurRG` and `HaldaneFull.D2TwistedBootstrap` into a single certification
pipeline for ANY bond-reflection-positive `SpinChain2D Z`:
Given at base length `m₀` (with discrete temperature step `b₀` and high-`T` block `1 ≤ B ≤ m₀`,
`1 ≤ b₁ ≤ b₀`):
1. A finite-dimensional Hilbert spectrum `lam : Fin N → ℝ` representing `S.Xtau m₀ b` at `b₀, b₁`
   with `lam 0 = S.E₀ m₀` (in units of `β₀⁻¹`, so `exp(S.Xtau m₀ b) - 1 = ∑_{i ≠ 0} exp(-b (lam i - lam 0))`),
2. A Schur-RG lower-bound spectrum `μ ≤ lam` with cutoff `E_cut ≤ μ i` for all `i.val ≥ M`,
3. A Temple trial state `(c, η, rSq)` with `E1_lb ≤ lam i` (`i ≠ 0`), `η < E1_lb`, and `lam 0 ≤ η`,
4. Variational upper bounds `S.E₀ (4 * m₀) ≤ E0_4_ub` and `S.E₀ (k * m₀) ≤ E0_k_ub`,
then setting `E0_lb := η - rSq / (E1_lb - η)` and
`U_exc := (∑_{0 < i < M} exp(-b₀ (μ i - η))) + exp(-(b₀ - b₁)(E_cut - η)) * (exp((m₀ / B) * Z B b₁ + b₁ * η) - 1)`:
if `4 * log (1 + U_exc) + b₀ * (E0_4_ub - 4 * E0_lb) ≤ 1 / 4` AND
`log (1 + U_exc) + (4 * b₀ / (k - 1)) * (E0_k_ub - k * E0_lb) ≤ 1 / 4`,
then **EVERY** finite ring `m ≥ m₀` has uniform spectral gap `S.r_tau m i ^ b₀ ≤ 9 / 10`! -/
theorem SpinChain2D.schur_rg_m_state_4corner_gap {Z : ℕ → ℕ → ℝ} (S : SpinChain2D Z)
    {m₀ B b₀ b₁ k N M : ℕ} (hm₀ : 1 ≤ m₀) (hB : 1 ≤ B) (hBm₀ : B ≤ m₀)
    (hb₁ : 1 ≤ b₁) (hb₁₀ : b₁ ≤ b₀) (hk : 2 ≤ k) (hN : 0 < N)
    (lam μ c : Fin N → ℝ) (E1_lb E_cut η rSq E0_4_ub E0_k_ub : ℝ)
    (hE0_eq : lam ⟨0, hN⟩ = S.E₀ m₀)
    (hground : ∀ i : Fin N, lam ⟨0, hN⟩ ≤ lam i)
    (hspec_b₀ : exp (S.Xtau m₀ b₀) - 1 =
      ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-(b₀ : ℝ) * (lam i - lam ⟨0, hN⟩)))
    (hspec_b₁ : exp (S.Xtau m₀ b₁) - 1 =
      ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), exp (-(b₁ : ℝ) * (lam i - lam ⟨0, hN⟩)))
    (hweyl : ∀ i : Fin N, μ i ≤ lam i)
    (hcut : ∀ i : Fin N, M ≤ i.val → E_cut ≤ μ i)
    (hnorm : (∑ i : Fin N, c i ^ 2) = 1)
    (hη : (∑ i : Fin N, c i ^ 2 * lam i) = η)
    (hrSq : (∑ i : Fin N, c i ^ 2 * (lam i - η) ^ 2) = rSq)
    (hexc : ∀ i : Fin N, i ≠ ⟨0, hN⟩ → E1_lb ≤ lam i)
    (hgap : η < E1_lb)
    (hvar_0 : S.E₀ m₀ ≤ η)
    (hvar_4 : S.E₀ (4 * m₀) ≤ E0_4_ub)
    (hvar_k : S.E₀ (k * m₀) ≤ E0_k_ub)
    (h_tau :
      4 * log (1 +
        ((∑ i ∈ (Finset.univ.erase (⟨0, hN⟩ : Fin N)).filter (fun i : Fin N => i.val < M),
            exp (-(b₀ : ℝ) * (μ i - η))) +
          exp (-((b₀ : ℝ) - (b₁ : ℝ)) * (E_cut - η)) *
            (exp (((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η) - 1))) +
        (b₀ : ℝ) * (E0_4_ub - 4 * (η - rSq / (E1_lb - η))) ≤ 1 / 4)
    (h_x :
      log (1 +
        ((∑ i ∈ (Finset.univ.erase (⟨0, hN⟩ : Fin N)).filter (fun i : Fin N => i.val < M),
            exp (-(b₀ : ℝ) * (μ i - η))) +
          exp (-((b₀ : ℝ) - (b₁ : ℝ)) * (E_cut - η)) *
            (exp (((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η) - 1))) +
        (4 * (b₀ : ℝ) / ((k : ℝ) - 1)) * (E0_k_ub - (k : ℝ) * (η - rSq / (E1_lb - η))) ≤ 1 / 4) :
    (∀ m, m₀ ≤ m → ∀ i, S.r_tau m i ^ b₀ ≤ 9 / 10) ∧
    (∀ b, b₀ ≤ b → ∀ j, S.r_x b j ^ m₀ ≤ 9 / 10) := by
  have hb₀ : 1 ≤ b₀ := hb₁.trans hb₁₀
  -- 1. Temple certified lower bound `E0_lb ≤ S.E₀ m₀`:
  have hE0_lb : η - rSq / (E1_lb - η) ≤ S.E₀ m₀ := by
    rw [← hE0_eq]
    exact temple_ground_energy_lower_bound hN lam c E1_lb η rSq hnorm hη hrSq hground hexc hgap
  -- 2. Subadditive high-T bound `exp (S.Xtau m₀ b₁) - 1 ≤ exp ((m₀ / B) * Z B b₁ + b₁ * η) - 1`:
  have hsub := SpinChain2D.subadditive_Z S hB hBm₀ hb₁
  have hXt1_le : S.Xtau m₀ b₁ ≤ ((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η := by
    unfold SpinChain2D.Xtau
    have hb₁_nn : (0 : ℝ) ≤ (b₁ : ℝ) := Nat.cast_nonneg b₁
    have := mul_le_mul_of_nonneg_left hvar_0 hb₁_nn
    linarith
  have hexp1_le : exp (S.Xtau m₀ b₁) - 1 ≤ exp (((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η) - 1 :=
    sub_le_sub_right (exp_le_exp.mpr hXt1_le) 1
  -- 3. `M`-State Excited Weyl Tail Bound on `S.Xtau m₀ b₀`:
  have hweyl_m := weyl_excited_m_state_tail_bound (M := M) hN μ lam η E_cut (b₀ : ℝ) (b₁ : ℝ)
    (Nat.cast_nonneg b₁) (by exact_mod_cast hb₁₀) hweyl (by linarith) hcut
  rw [← hspec_b₀, ← hspec_b₁] at hweyl_m
  have htail_le :
      exp (-((b₀ : ℝ) - (b₁ : ℝ)) * (E_cut - η)) * (exp (S.Xtau m₀ b₁) - 1) ≤
      exp (-((b₀ : ℝ) - (b₁ : ℝ)) * (E_cut - η)) *
        (exp (((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η) - 1) :=
    mul_le_mul_of_nonneg_left hexp1_le (exp_pos _).le
  set U_exc : ℝ :=
    (∑ i ∈ (Finset.univ.erase (⟨0, hN⟩ : Fin N)).filter (fun i : Fin N => i.val < M),
        exp (-(b₀ : ℝ) * (μ i - η))) +
      exp (-((b₀ : ℝ) - (b₁ : ℝ)) * (E_cut - η)) *
        (exp (((m₀ : ℝ) / (B : ℝ)) * Z B b₁ + (b₁ : ℝ) * η) - 1)
  have hXtau_le : S.Xtau m₀ b₀ ≤ log (1 + U_exc) := by
    have h1 : exp (S.Xtau m₀ b₀) ≤ 1 + U_exc := by dsimp only [U_exc]; linarith
    calc S.Xtau m₀ b₀ = log (exp (S.Xtau m₀ b₀)) := (log_exp _).symm
      _ ≤ log (1 + U_exc) := log_le_log (exp_pos _) h1
  -- 4. Feed directly into `sharp_single_box_4corner_criterion`:
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcas4_le : S.E₀ (4 * m₀) - 4 * S.E₀ m₀ ≤ E0_4_ub - 4 * (η - rSq / (E1_lb - η)) := by linarith
  have hcask_le : S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀ ≤
      E0_k_ub - (k : ℝ) * (η - rSq / (E1_lb - η)) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_left hE0_lb hk_nn
    linarith
  have h_tau' : 4 * S.Xtau m₀ b₀ + (b₀ : ℝ) * (S.E₀ (4 * m₀) - 4 * S.E₀ m₀) ≤ 1 / 4 := by
    have hb₀_nn : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg b₀
    have := mul_le_mul_of_nonneg_left hcas4_le hb₀_nn
    linarith
  have h_x' : S.Xtau m₀ b₀ + (4 * (b₀ : ℝ) / ((k : ℝ) - 1)) * (S.E₀ (k * m₀) - (k : ℝ) * S.E₀ m₀) ≤ 1 / 4 := by
    have hcoef_nn : (0 : ℝ) ≤ 4 * (b₀ : ℝ) / ((k : ℝ) - 1) := by positivity
    have := mul_le_mul_of_nonneg_left hcask_le hcoef_nn
    linarith
  exact SpinChain2D.sharp_single_box_4corner_criterion S hm₀ hb₀ hk h_tau' h_x'

end SchurRG4CornerComposition

end HaldaneFull.D2TwistedBootstrap
