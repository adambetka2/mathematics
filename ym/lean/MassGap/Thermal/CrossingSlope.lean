module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real Filter Topology Set

namespace YMMassGap.Thermal.CrossingSlope

def theta (D : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ) (α : ℝ) (N p : ℕ) : ENNReal :=
  sInf {x : ENNReal | ∃ t : ℕ, 3 ≤ t ∧ Ψ t (b N p) ≤ α ∧ x = ENNReal.ofReal ((t : ℝ) / D N)}

def Theta (D : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ) (α : ℝ) : ENNReal :=
  Filter.liminf (fun p : ℕ => Filter.liminf (fun N : ℕ => theta D b Ψ α N p) atTop) atTop

lemma theta_le_of_witness {D : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ} {α : ℝ}
    {N p t : ℕ} (ht : 3 ≤ t) (hΨ : Ψ t (b N p) ≤ α) :
    theta D b Ψ α N p ≤ ENNReal.ofReal ((t : ℝ) / D N) :=
  sInf_le ⟨t, ht, hΨ, rfl⟩

theorem theta_pos_of_finite_mass_bound {Θ : ENNReal} {m : ℝ}
    (hgap : ∀ h : ℝ, 0 < h → Θ < ENNReal.ofReal h → Real.log (125 / 98) / h ≤ m) :
    0 < Θ := by
  by_contra h0
  have hΘ0 : Θ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hlog : 0 < Real.log (125 / 98) := Real.log_pos (by norm_num)
  let h : ℝ := Real.log (125 / 98) / (max m 0 + 1)
  have hh_pos : 0 < h := div_pos hlog (by positivity)
  have hlt : Θ < ENNReal.ofReal h := by
    rw [hΘ0]; exact ENNReal.ofReal_pos.mpr hh_pos
  have hle := hgap h hh_pos hlt
  have heq : Real.log (125 / 98) / h = max m 0 + 1 := by
    dsimp only [h]; field_simp [hlog.ne', (show (0 : ℝ) < max m 0 + 1 by positivity).ne']
  rw [heq] at hle
  linarith [le_max_left m 0]

theorem mass_lower_bound_from_Theta {Θ : ENNReal} {m : ℝ}
    (hpos : 0 < Θ) (htop : Θ ≠ ⊤)
    (hgap : ∀ h : ℝ, 0 < h → Θ < ENNReal.ofReal h → Real.log (125 / 98) / h ≤ m) :
    Real.log (125 / 98) / Θ.toReal ≤ m := by
  have hθ_pos : 0 < Θ.toReal := ENNReal.toReal_pos hpos.ne' htop
  have hlim : Tendsto (fun n : ℕ => Real.log (125 / 98) / (Θ.toReal + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.log (125 / 98) / Θ.toReal)) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ => Θ.toReal + 1 / ((n : ℝ) + 1)) atTop (𝓝 (Θ.toReal + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hden
    exact tendsto_const_nhds.div hden hθ_pos.ne'
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  have h1n : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hh_pos : 0 < Θ.toReal + 1 / ((n : ℝ) + 1) := by linarith
  have hlt : Θ < ENNReal.ofReal (Θ.toReal + 1 / ((n : ℝ) + 1)) := by
    calc Θ = ENNReal.ofReal Θ.toReal := (ENNReal.ofReal_toReal htop).symm
      _ < ENNReal.ofReal (Θ.toReal + 1 / ((n : ℝ) + 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff hh_pos).mpr (by linarith)
  exact hgap _ hh_pos hlt

theorem theta_zero_of_unbounded_slope_excess
    {D : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ} {b_star : ℕ → ℝ} {α σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η)
    (hD_gt1 : ∀ N, 1 < D N)
    (hD_top : Tendsto D atTop atTop)
    (hD_gentle : Tendsto (fun N : ℕ => Real.log (D (N + 1)) / Real.log (D N)) atTop (𝓝 1))
    (hb_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, |b N p / Real.log (D N) - σ| < ε)
    (hcross : ∀ t : ℕ, 3 ≤ t → ∀ β : ℝ, 0 < β → β < b_star t → Ψ t β < α)
    (hexcess : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ 3 ≤ t ∧ σ + η < b_star t / Real.log (t : ℝ)) :
    Theta D b Ψ α = 0 := by
  let γ : ℝ := η / (4 * σ)
  have hγ_pos : 0 < γ := div_pos hη (by positivity)
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hγ_σ : (1 + γ) * σ = σ + η / 4 := by dsimp only [γ]; field_simp [hσ.ne']
  let εb : ℝ := min (σ / 2) (η / (4 * (1 + γ)))
  have hεb_pos : 0 < εb := lt_min (by positivity) (by positivity)
  have hεb_le1 : εb ≤ σ / 2 := min_le_left _ _
  have hεb_le2 : εb ≤ η / (4 * (1 + γ)) := min_le_right _ _
  let κ : ℝ := η / (2 * (σ + η / 2))
  have hκ_pos : 0 < κ := div_pos hη (by positivity)
  have hprod_le : (σ + εb) * ((1 + γ) * (1 + κ)) ≤ σ + η := by
    have h1 : (1 + γ) * (σ + εb) ≤ σ + η / 2 := by
      have hmul : (1 + γ) * εb ≤ η / 4 := by
        have := mul_le_mul_of_nonneg_left hεb_le2 h1γ_pos.le
        have heq : (1 + γ) * (η / (4 * (1 + γ))) = η / 4 := by field_simp [h1γ_pos.ne']
        linarith
      linarith [hγ_σ]
    have h2 : (σ + η / 2) * (1 + κ) = σ + η := by
      dsimp only [κ]; field_simp [(show (0 : ℝ) < σ + η / 2 by positivity).ne']; ring
    calc (σ + εb) * ((1 + γ) * (1 + κ))
        = ((1 + γ) * (σ + εb)) * (1 + κ) := by ring
      _ ≤ (σ + η / 2) * (1 + κ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = σ + η := h2
  obtain ⟨N₀, hN₀⟩ := hb_unif εb hεb_pos
  have hg_ev := (Metric.tendsto_atTop.mp hD_gentle) κ hκ_pos
  rcases hg_ev with ⟨N₁, hN₁⟩

  have hcofinal : ∀ ε > 0, ∀ N_min : ℕ, ∃ N ≥ N_min, ∀ p : ℕ,
      theta D b Ψ α N p ≤ ENNReal.ofReal ε := fun ε hε N_min => by
    let N_base : ℕ := max N₀ (max N₁ N_min)
    let M_base : ℝ := (Finset.range (N_base + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_base)⟩ D
    have hM_ge : ∀ k ≤ N_base, D k ≤ M_base := fun k hk =>
      Finset.le_sup' D (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

    have hlim_pow : Tendsto (fun t : ℕ => ((t : ℝ)) ^ (1 + γ)) atTop atTop :=
      (tendsto_rpow_atTop h1γ_pos).comp tendsto_natCast_atTop_atTop
    have hlim_neg : Tendsto (fun t : ℕ => ((t : ℝ)) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    obtain ⟨T₁, hT₁⟩ := (tendsto_atTop.mp hlim_pow (M_base + 1)).exists_forall_of_atTop
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hlim_neg) ε hε
    obtain ⟨t, ht_ge, ht3, hslope⟩ := hexcess (max T₁ (max T₂ 3))
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht_gt1
    have ht_pow_big : M_base < (t : ℝ) ^ (1 + γ) := by
      have h1 := hT₁ t (le_trans (le_max_left _ _) ht_ge)
      linarith
    have ht_neg_le : (t : ℝ) ^ (-γ) ≤ ε := by
      have h1 := hT₂ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge)
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)] at h1
      exact h1.le

    have hex_N : ∃ N : ℕ, (t : ℝ) ^ (1 + γ) ≤ D N :=
      ((tendsto_atTop.mp hD_top) ((t : ℝ) ^ (1 + γ))).exists
    classical
    let N : ℕ := Nat.find hex_N
    have hDN_ge : (t : ℝ) ^ (1 + γ) ≤ D N := Nat.find_spec hex_N
    have hN_gt_base : N_base < N := by
      by_contra hle; push Not at hle
      linarith [hM_ge N hle]
    have hN_ge_min : N_min ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt_base.le
    have hN_ge_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN_gt_base.le
    have hNm1_ge_N1 : N₁ ≤ N - 1 := by
      have h1 : N₁ ≤ N_base := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hNm1_lt : D (N - 1) < (t : ℝ) ^ (1 + γ) :=
      not_le.mp (Nat.find_min hex_N (by omega : N - 1 < N))
    have hlogDN_pos : 0 < Real.log (D N) := Real.log_pos (hD_gt1 N)
    have hlogDNm1_pos : 0 < Real.log (D (N - 1)) := Real.log_pos (hD_gt1 (N - 1))
    have hlog_prev : Real.log (D (N - 1)) < (1 + γ) * Real.log (t : ℝ) := by
      have h1 := Real.log_lt_log (lt_trans zero_lt_one (hD_gt1 (N - 1))) hNm1_lt
      rwa [Real.log_rpow ht_pos] at h1
    have hg_step : Real.log (D N) / Real.log (D (N - 1)) < 1 + κ := by
      have h1 := hN₁ (N - 1) hNm1_ge_N1
      rw [show N - 1 + 1 = N by omega, Real.dist_eq, abs_lt] at h1
      linarith [h1.2]
    have hlogDN_lt : Real.log (D N) < (1 + γ) * (1 + κ) * Real.log (t : ℝ) := by
      have h1 : Real.log (D N) < (1 + κ) * Real.log (D (N - 1)) := by
        have := (div_lt_iff₀ hlogDNm1_pos).mp hg_step; linarith
      have h2 : (1 + κ) * Real.log (D (N - 1)) < (1 + κ) * ((1 + γ) * Real.log (t : ℝ)) :=
        mul_lt_mul_of_pos_left hlog_prev (by positivity)
      linarith
    have htd_le : (t : ℝ) / D N ≤ ε := by
      have hD_pos : 0 < D N := lt_trans zero_lt_one (hD_gt1 N)
      have h1 : (t : ℝ) / D N ≤ (t : ℝ) / (t : ℝ) ^ (1 + γ) :=
        div_le_div_of_nonneg_left ht_pos.le (Real.rpow_pos_of_pos ht_pos _) hDN_ge
      have h2 : (t : ℝ) / (t : ℝ) ^ (1 + γ) = (t : ℝ) ^ (-γ) := by
        calc (t : ℝ) / (t : ℝ) ^ (1 + γ)
            = (t : ℝ) ^ (1 : ℝ) / (t : ℝ) ^ (1 + γ) := by rw [Real.rpow_one]
          _ = (t : ℝ) ^ (1 - (1 + γ)) := (Real.rpow_sub ht_pos 1 (1 + γ)).symm
          _ = (t : ℝ) ^ (-γ) := by congr 1; ring
      linarith
    refine ⟨N, hN_ge_min, fun p => ?_⟩
    have hb_bd := abs_lt.mp (hN₀ N hN_ge_N0 p)
    have hb_pos : 0 < b N p := by
      have h1 : σ / 2 < b N p / Real.log (D N) := by linarith [hb_bd.1]
      have h2 : 0 < b N p / Real.log (D N) := lt_trans (by positivity) h1
      exact (div_pos_iff_of_pos_right hlogDN_pos).mp h2
    have hb_lt_star : b N p < b_star t := by
      have h1 : b N p < (σ + εb) * Real.log (D N) := by
        have := (div_lt_iff₀ hlogDN_pos).mp (by linarith [hb_bd.2] : b N p / Real.log (D N) < σ + εb)
        linarith
      have h2 : (σ + εb) * Real.log (D N) < (σ + εb) * ((1 + γ) * (1 + κ) * Real.log (t : ℝ)) :=
        mul_lt_mul_of_pos_left hlogDN_lt (by positivity)
      have h3 : (σ + εb) * ((1 + γ) * (1 + κ) * Real.log (t : ℝ)) ≤ (σ + η) * Real.log (t : ℝ) := by
        have := mul_le_mul_of_nonneg_right hprod_le hlogt_pos.le
        linarith
      have h4 : (σ + η) * Real.log (t : ℝ) < b_star t := (lt_div_iff₀ hlogt_pos).mp hslope
      linarith
    have hΨ_lt : Ψ t (b N p) < α := hcross t ht3 (b N p) hb_pos hb_lt_star
    exact le_trans (theta_le_of_witness ht3 hΨ_lt.le) (ENNReal.ofReal_le_ofReal htd_le)

  have hinner_zero : ∀ p : ℕ, Filter.liminf (fun N : ℕ => theta D b Ψ α N p) atTop = 0 := fun p => by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hfreq : ∃ᶠ N : ℕ in atTop, theta D b Ψ α N p ≤ (ε : ENNReal) := by
      rw [Filter.frequently_atTop]
      intro N_min
      obtain ⟨N, hN, hle⟩ := hcofinal (ε : ℝ) (by exact_mod_cast hε) N_min
      refine ⟨N, hN, ?_⟩
      simpa [ENNReal.ofReal_coe_nnreal] using hle p
    exact Filter.liminf_le_of_frequently_le' hfreq
  unfold Theta
  simp_rw [hinner_zero]
  exact Filter.liminf_const 0

theorem crossing_slope_obstruction
    {D : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ} {b_star : ℕ → ℝ} {α σ : ℝ}
    (hσ : 0 < σ)
    (hD_gt1 : ∀ N, 1 < D N)
    (hD_top : Tendsto D atTop atTop)
    (hD_gentle : Tendsto (fun N : ℕ => Real.log (D (N + 1)) / Real.log (D N)) atTop (𝓝 1))
    (hb_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, |b N p / Real.log (D N) - σ| < ε)
    (hcross : ∀ t : ℕ, 3 ≤ t → ∀ β : ℝ, 0 < β → β < b_star t → Ψ t β < α)
    (hTheta_pos : 0 < Theta D b Ψ α) :
    (∀ η > 0, ∀ᶠ t : ℕ in atTop, b_star t / Real.log (t : ℝ) ≤ σ + η) ∧
    Filter.limsup (fun t : ℕ => (b_star t / Real.log (t : ℝ) : EReal)) atTop ≤ (σ : EReal) := by
  have hev : ∀ η > 0, ∀ᶠ t : ℕ in atTop, b_star t / Real.log (t : ℝ) ≤ σ + η := fun η hη => by
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    have hexcess : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ 3 ≤ t ∧ σ + η < b_star t / Real.log (t : ℝ) := fun T => by
      obtain ⟨t, ht, hgt⟩ := hnot (max T 3)
      exact ⟨t, le_trans (le_max_left _ _) ht, le_trans (le_max_right _ _) ht, hgt⟩
    have h0 := theta_zero_of_unbounded_slope_excess hσ hη hD_gt1 hD_top hD_gentle hb_unif hcross hexcess
    rw [h0] at hTheta_pos
    exact lt_irrefl 0 hTheta_pos
  refine ⟨hev, ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_

  have hle_eta : ∀ η > 0, Filter.limsup (fun t : ℕ => (b_star t / Real.log (t : ℝ) : EReal)) atTop ≤
      ((σ + η : ℝ) : EReal) := fun η hη => by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    exact (hev η hη).mono fun t ht => EReal.coe_le_coe_iff.mpr ht
  cases y with
  | bot => exact absurd hy (not_lt.mpr bot_le)
  | top => exact le_top
  | coe r =>
    have hσr : σ < r := EReal.coe_lt_coe_iff.mp hy
    have hη : 0 < r - σ := sub_pos.mpr hσr
    have h := hle_eta (r - σ) hη
    rwa [show σ + (r - σ) = r by ring] at h

theorem crossing_slope_limsup_le
    {D : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ} {b_star : ℕ → ℝ} {α σ : ℝ}
    (hσ : 0 < σ)
    (hD_gt1 : ∀ N, 1 < D N)
    (hD_top : Tendsto D atTop atTop)
    (hD_gentle : Tendsto (fun N : ℕ => Real.log (D (N + 1)) / Real.log (D N)) atTop (𝓝 1))
    (hb_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, |b N p / Real.log (D N) - σ| < ε)
    (hcross : ∀ t : ℕ, 3 ≤ t → ∀ β : ℝ, 0 < β → β < b_star t → Ψ t β < α)
    (hTheta_pos : 0 < Theta D b Ψ α)
    (hbd_below : Filter.IsBoundedUnder (· ≥ ·) atTop (fun t : ℕ => b_star t / Real.log (t : ℝ))) :
    Filter.limsup (fun t : ℕ => b_star t / Real.log (t : ℝ)) atTop ≤ σ := by
  have hev := (crossing_slope_obstruction hσ hD_gt1 hD_top hD_gentle hb_unif hcross hTheta_pos).1
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact Filter.limsup_le_of_le hbd_below.isCoboundedUnder_le (hev η hη)

end YMMassGap.Thermal.CrossingSlope
