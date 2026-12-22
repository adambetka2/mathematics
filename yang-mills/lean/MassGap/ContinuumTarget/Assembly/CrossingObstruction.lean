module

public import MassGap.Thermal.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumTarget.Assembly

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
