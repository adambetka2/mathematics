module

public import MassGap.Thermal.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumTarget.Assembly

theorem crossing_shift_obstruction
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K : ℝ}
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop, b p N ≤ f (D N))
    (hf_mono : MonotoneOn f (Ici x₀))
    (hf_shift : ∀ c : ℝ, 1 ≤ c → ∃ M : ℝ, ∀ᶠ x in atTop, f (c * x) ≤ f x + M)
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∃ L : ℝ, ∀ᶠ t : ℕ in atTop, bStar t ≤ f t + L := by
  by_contra hno
  have hfreq : ∀ L : ℝ, ∃ᶠ t : ℕ in atTop, f t + L < bStar t := by
    intro L
    rw [Filter.Frequently]
    intro hev
    apply hno
    exact ⟨L, hev.mono fun t ht => not_lt.mp ht⟩
  have hall : ∀ h : ℝ, 0 < h → h ∈ Final.thermalSteps D Z := by
    intro h hh
    refine ⟨hh, ?_⟩
    let c : ℝ := max 1 (K / h)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc_kh : K / h ≤ c := le_max_right _ _
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    obtain ⟨M, hM_ev⟩ := hf_shift c hc1
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hM_ev
    obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp hD_ratio
    obtain ⟨N_x, hN_x⟩ := eventually_atTop.mp (hD_lim.eventually (eventually_ge_atTop (max x₀ 1)))
    filter_upwards [hb_le, hcross] with p hp_b hp_c
    obtain ⟨N_b, hN_b⟩ := eventually_atTop.mp hp_b
    obtain ⟨N_c, hN_c⟩ := eventually_atTop.mp hp_c
    rw [frequently_atTop]
    intro N_target
    let N₀ : ℕ := max (max N_target N_r) (max N_x (max N_b N_c))
    let B₀ : ℝ := ∑ m ∈ Finset.range (N₀ + 1), h * (D m : ℝ)
    have hB₀ : ∀ m ≤ N₀, h * (D m : ℝ) ≤ B₀ := by
      intro m hm
      dsimp only [B₀]
      refine Finset.single_le_sum (f := fun j => h * (D j : ℝ)) (fun j _ => by positivity) ?_
      exact Finset.mem_range.mpr (by omega)
    let T₀ : ℝ := max 3 (max x₀ (max x₁ (B₀ + 1)))
    obtain ⟨t, ht_ge, ht_star⟩ := frequently_atTop.mp (hfreq M) (Nat.ceil T₀)
    have ht_real : T₀ ≤ (t : ℝ) :=
      (Nat.le_ceil T₀).trans (by exact_mod_cast ht_ge)
    have ht3 : 3 ≤ t := by
      have h3 : (3 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ht_real
      exact_mod_cast h3
    have ht_x₀ : x₀ ≤ (t : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_real
    have ht_x₁ : x₁ ≤ (t : ℝ) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht_real
    have ht_B₀ : B₀ < (t : ℝ) := by
      have h1 : B₀ + 1 ≤ (t : ℝ) :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht_real
      linarith
    have hex : ∃ N : ℕ, (t : ℝ) ≤ h * (D N : ℝ) := by
      obtain ⟨N, hN⟩ := (hD_lim.eventually (eventually_ge_atTop ((t : ℝ) / h))).exists
      exact ⟨N, by linarith [(div_le_iff₀ hh).mp hN]⟩
    classical
    let N : ℕ := Nat.find hex
    have hN_spec : (t : ℝ) ≤ h * (D N : ℝ) := Nat.find_spec hex
    have hN_gt : N₀ < N := by
      by_contra hle
      have hle' : N ≤ N₀ := not_lt.mp hle
      have h1 : h * (D N : ℝ) ≤ B₀ := hB₀ N hle'
      linarith
    have hN_pos : 1 ≤ N := by omega
    have hNm1_lt : h * (D (N - 1) : ℝ) < (t : ℝ) :=
      lt_of_not_ge (Nat.find_min hex (by omega : N - 1 < N))
    have hNm1_ge_Nr : N_r ≤ N - 1 := by omega
    have hDN_le : (D N : ℝ) ≤ K * (D (N - 1) : ℝ) := by
      have h := hN_r (N - 1) hNm1_ge_Nr
      rwa [show N - 1 + 1 = N by omega] at h
    have hDN_ct : (D N : ℝ) ≤ c * (t : ℝ) := by
      have h1 : K * (D (N - 1) : ℝ) = (K / h) * (h * (D (N - 1) : ℝ)) := by
        field_simp [hh.ne']
      have h2 : (K / h) * (h * (D (N - 1) : ℝ)) ≤ c * (h * (D (N - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_kh (by positivity)
      have h3 : c * (h * (D (N - 1) : ℝ)) ≤ c * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hNm1_lt.le hc_pos.le
      linarith
    have hDN_x₀ : x₀ ≤ (D N : ℝ) :=
      (le_max_left x₀ 1).trans (hN_x N (by omega))
    have hct_x₀ : x₀ ≤ c * (t : ℝ) := hDN_x₀.trans hDN_ct
    have hf_DN : f (D N : ℝ) ≤ f (c * (t : ℝ)) := hf_mono hDN_x₀ hct_x₀ hDN_ct
    have hf_ct : f (c * (t : ℝ)) ≤ f (t : ℝ) + M := hx₁ (t : ℝ) ht_x₁
    have hb_N : b p N ≤ f (D N : ℝ) := hN_b N (by omega)
    have hb_star : b p N ≤ bStar t := by linarith
    have hdef : ThermalBridge.defect (Z p N) t ≤ 1 / 1000 :=
      hN_c N (by omega) t ht3 hb_star
    exact ⟨N, by omega, t, ht3, hN_spec, hdef⟩
  have good : (Final.thermalSteps D Z).Nonempty := ⟨1, hall 1 zero_lt_one⟩
  have hfloor := (Final.thermal_floor Q hd good link).1
  have hbdd : BddBelow (Final.thermalSteps D Z) := ⟨0, fun _ hx => hx.1.le⟩
  have hle : sInf (Final.thermalSteps D Z) ≤ sInf (Final.thermalSteps D Z) / 2 :=
    csInf_le hbdd (hall (sInf (Final.thermalSteps D Z) / 2) (half_pos hfloor))
  linarith

theorem crossing_log_obstruction
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K σ : ℝ} (hσ_pos : 0 < σ)
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop, b p N ≤ σ * Real.log (D N))
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∃ L : ℝ, ∀ᶠ t : ℕ in atTop, bStar t ≤ σ * Real.log t + L := by
  refine crossing_shift_obstruction Q hd link hD_lim hD_ratio
    (f := fun x => σ * Real.log x) (x₀ := 1) hb_le ?_ ?_ hcross
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hxy) hσ_pos.le
  · intro c hc
    refine ⟨σ * Real.log c, eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [Real.log_mul hc_pos.ne' hx_pos.ne', mul_add, add_comm]

theorem crossing_slope_le
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K σ : ℝ} (hσ_pos : 0 < σ)
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop, b p N ≤ σ * Real.log (D N))
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, bStar t ≤ (σ + ε) * Real.log t := by
  obtain ⟨L, hL⟩ := crossing_log_obstruction Q hd link hD_lim hσ_pos hD_ratio
    hb_le hcross
  intro ε hε
  have hlog_lim : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ t : ℕ in atTop, L / ε ≤ Real.log (t : ℝ) :=
    hlog_lim.eventually (eventually_ge_atTop (L / ε))
  filter_upwards [hL, hbig] with t ht hlog
  have hL_le : L ≤ ε * Real.log (t : ℝ) := by linarith [(div_le_iff₀ hε).mp hlog]
  linarith

theorem crossing_twoloop_obstruction
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K σ τ : ℝ} (hσ_pos : 0 < σ) (hτ_nn : 0 ≤ τ)
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      b p N ≤ σ * Real.log (D N) + τ * Real.log (Real.log (D N)))
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∃ L : ℝ, ∀ᶠ t : ℕ in atTop,
      bStar t ≤ σ * Real.log t + τ * Real.log (Real.log t) + L := by
  refine crossing_shift_obstruction Q hd link hD_lim hD_ratio
    (f := fun x => σ * Real.log x + τ * Real.log (Real.log x)) (x₀ := Real.exp 1) hb_le ?_ ?_ hcross
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlogx_ge1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hloglog_le : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hlogx_ge1) hlog_le
    have h1 := mul_le_mul_of_nonneg_left hlog_le hσ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hloglog_le hτ_nn
    linarith
  · intro c hc
    refine ⟨σ * Real.log c + τ * Real.log 2,
      eventually_atTop.mpr ⟨max (Real.exp 1) c, fun x hx => ?_⟩⟩
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hx_e : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
    have hx_c : c ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
    have hlogx_ge1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_e
    have hlogc_le : Real.log c ≤ Real.log x := Real.log_le_log hc_pos hx_c
    have hmul : Real.log (c * x) = Real.log c + Real.log x :=
      Real.log_mul hc_pos.ne' hx_pos.ne'
    have hle2 : Real.log (c * x) ≤ 2 * Real.log x := by linarith
    have hlogcx_pos : 0 < Real.log (c * x) := by
      have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
      linarith
    have hll : Real.log (Real.log (c * x)) ≤ Real.log 2 + Real.log (Real.log x) := by
      have h1 := Real.log_le_log hlogcx_pos hle2
      rw [Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one hlogx_ge1).ne'] at h1
      exact h1
    have h2 := mul_le_mul_of_nonneg_left hll hτ_nn
    rw [hmul] at h2 ⊢
    linarith

theorem no_control_of_finite_crossing
    {b C : ℝ} {Φ v : ℝ → ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt Φ (v x) x)
    (hm : MonotoneOn Φ (Icc 0 b))
    (hcross : ∃ᶠ n : ℕ in atTop, ThermalBridge.Wilson.high ≤ ThermalBridge.Wilson.P n b) :
    ¬ ∀ᶠ n : ℕ in atTop, ThermalBridge.Wilson.Control n b C v := by
  intro hctrl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hctrl
  let thresh : ℝ := max (ThermalBridge.Wilson.attenuation ThermalBridge.Wilson.high)
    (Real.exp (Φ b - Φ 0 - ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt thresh
  obtain ⟨n, hn_ge, hbad⟩ := frequently_atTop.mp hcross (max N₀ N₁)
  have hctrl_n : ThermalBridge.Wilson.Control n b C v := hN₀ n ((le_max_left N₀ N₁).trans hn_ge)
  have hn_gt : thresh < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_right N₀ N₁).trans hn_ge)
  have hlo : Real.exp (-(n : ℝ)) < ThermalBridge.Wilson.high := by
    have h1 : ThermalBridge.Wilson.attenuation ThermalBridge.Wilson.high < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hn_gt
    rw [← Real.lt_log_iff_exp_lt (by unfold ThermalBridge.Wilson.high; norm_num)]
    unfold ThermalBridge.Wilson.attenuation at h1
    linarith
  have hsp := ThermalBridge.Wilson.single_passage hC hb hd hm hctrl_n hlo hbad
  have h2 : Real.exp (Φ b - Φ 0 - ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_pos : 0 < (n : ℝ) := lt_trans (Real.exp_pos _) h2
  have hlog := (Real.lt_log_iff_exp_lt hn_pos).mpr h2
  linarith

end YMMassGap.ContinuumTarget.Assembly
