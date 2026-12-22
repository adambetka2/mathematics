module

public import MassGap.NonabelianRigidity.ShellFisher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Filter Topology intervalIntegral
open YMMassGap.NonabelianRigidity.ShellFisher

namespace YMMassGap.NonabelianRigidity.IRCFTObstruction

theorem trace_ode_integral {A L : ℝ → ℝ} {T R : ℝ}
    (hode : ∀ t ∈ Set.uIcc T R, HasDerivAt (fun s => A s / s) (-L t / t ^ 2) t)
    (hL_int : IntervalIntegrable (fun t => L t / t ^ 2) volume T R) :
    ∫ t in T..R, L t / t ^ 2 = A T / T - A R / R := by
  have hneg : ∀ t ∈ Set.uIcc T R, HasDerivAt (fun s => -(A s / s)) (L t / t ^ 2) t := by
    intro t ht
    convert (hode t ht).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hneg hL_int]
  ring

theorem trace_feedback_obstruction {A L : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : c < A T)
    (hode : ∀ t ≥ T, HasDerivAt (fun s => A s / s) (-L t / t ^ 2) t)
    (hL_cont : ∀ R ≥ T, IntervalIntegrable (fun t => L t / t ^ 2) volume T R)
    (hlim : Tendsto (fun t => A t / t) atTop (nhds 0)) :
    ∃ t > T, c < L t := by
  by_contra hno
  push Not at hno

  have hbound : ∀ R ≥ T, A T / T - A R / R ≤ c * (1 / T - 1 / R) := by
    intro R hR
    have h1 := trace_ode_integral
      (fun t ht => hode t (by rw [Set.uIcc_of_le hR] at ht; exact ht.1))
      (hL_cont R hR)
    have hint_inv : ∫ t in T..R, c / t ^ 2 = c * (1 / T - 1 / R) := by
      have hd : ∀ t ∈ Set.uIcc T R, HasDerivAt (fun s => -c / s) (c / t ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
        have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
        have hcm := hinv.const_mul (-c)
        have hfun : (fun s : ℝ => -c * s⁻¹) = (fun s => -c / s) := by
          funext s; simp [div_eq_mul_inv]
        rw [hfun] at hcm
        convert hcm using 1
        field_simp [ht0]
      have hci : IntervalIntegrable (fun t => c / t ^ 2) volume T R := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.div (continuous_id.continuousOn.pow 2) ?_
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        exact pow_ne_zero 2 (lt_of_lt_of_le hT ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
      ring

    have hle : ∫ t in T..R, L t / t ^ 2 ≤ ∫ t in T..R, c / t ^ 2 := by
      have hci : IntervalIntegrable (fun t => c / t ^ 2) volume T R := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.div (continuous_id.continuousOn.pow 2) ?_
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        exact pow_ne_zero 2 (lt_of_lt_of_le hT ht.1).ne'
      rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
      refine setIntegral_mono_on ((hL_cont R hR).1) hci.1 measurableSet_Ioc fun t ht => ?_
      have ht_pos : 0 < t := lt_trans hT ht.1
      exact div_le_div_of_nonneg_right (hno t ht.1) (sq_nonneg t)
    linarith

  have hLHS : Tendsto (fun R => A T / T - A R / R) atTop (nhds (A T / T - 0)) :=
    tendsto_const_nhds.sub hlim
  have hRHS : Tendsto (fun R => c * (1 / T - 1 / R)) atTop (nhds (c * (1 / T - 0))) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.congr (fun x => by simp [one_div])
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  have hlim_le : A T / T - 0 ≤ c * (1 / T - 0) :=
    le_of_tendsto_of_tendsto hLHS hRHS (eventually_ge_atTop T |>.mono hbound)
  have hcontr : A T / T ≤ c / T := by
    have h1 : A T / T - 0 = A T / T := sub_zero _
    have h2 : c * (1 / T - 0) = c / T := by ring
    linarith
  have hstrict : c / T < A T / T := div_lt_div_of_pos_right hc hT
  linarith

theorem fisher_obstruction {x Vm6 VarQ : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : c < x T)
    (hode : ∀ t ≥ T, HasDerivAt (fun s => x s / s) (-Vm6 t / t ^ 2) t)
    (hVm6_int : ∀ R ≥ T, IntervalIntegrable (fun t => Vm6 t / t ^ 2) volume T R)
    (hfisher : ∀ t ≥ T, Vm6 t ≤ VarQ t)
    (hlim : Tendsto (fun t => x t / t) atTop (nhds 0)) :
    ∃ t > T, c < Vm6 t ∧ c < VarQ t := by
  obtain ⟨t, ht, hct⟩ := trace_feedback_obstruction hT hc hode hVm6_int hlim
  exact ⟨t, ht, hct, lt_of_lt_of_le hct (hfisher t ht.le)⟩

theorem rigidity_criterion_excludes_ir_cft {A L : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : c < A T)
    (hode : ∀ t ≥ T, HasDerivAt (fun s => A s / s) (-L t / t ^ 2) t)
    (hL_int : ∀ R ≥ T, IntervalIntegrable (fun t => L t / t ^ 2) volume T R)
    (hcrit : ∀ t ≥ T, L t ≤ c) :
    (∀ R ≥ T, c / R + (A T - c) / T ≤ A R / R) ∧
    ¬ Tendsto (fun t => A t / t) atTop (nhds 0) := by
  have hlower : ∀ R ≥ T, c / R + (A T - c) / T ≤ A R / R := by
    intro R hR
    have h1 := trace_ode_integral
      (fun t ht => hode t (by rw [Set.uIcc_of_le hR] at ht; exact ht.1))
      (hL_int R hR)
    have hci : IntervalIntegrable (fun t => c / t ^ 2) volume T R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuous_id.continuousOn.pow 2) ?_
      intro t ht; rw [Set.uIcc_of_le hR] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le hT ht.1).ne'
    have hint_inv : ∫ t in T..R, c / t ^ 2 = c * (1 / T - 1 / R) := by
      have hd : ∀ t ∈ Set.uIcc T R, HasDerivAt (fun s => -c / s) (c / t ^ 2) t := by
        intro t ht; rw [Set.uIcc_of_le hR] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
        have hcm := (hasDerivAt_inv ht0).const_mul (-c)
        have hfun : (fun s : ℝ => -c * s⁻¹) = (fun s => -c / s) := by
          funext s; simp [div_eq_mul_inv]
        rw [hfun] at hcm
        convert hcm using 1; field_simp [ht0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]; ring
    have hle : ∫ t in T..R, L t / t ^ 2 ≤ ∫ t in T..R, c / t ^ 2 := by
      refine intervalIntegral.integral_mono_on hR (hL_int R hR) hci fun t ht => ?_
      exact div_le_div_of_nonneg_right (hcrit t ht.1) (sq_nonneg t)
    have hident : c / R + (A T - c) / T = A T / T - c * (1 / T - 1 / R) := by ring
    linarith
  refine ⟨hlower, fun hlim => ?_⟩
  obtain ⟨t, ht, hct⟩ := trace_feedback_obstruction hT hc hode hL_int hlim
  linarith [hcrit t ht.le]

def swD0 (t : ℝ) : ℝ := t ^ (-3 : ℤ) * besselK 3 t

def swD2 (ε t : ℝ) : ℝ := 48 * ε * t ^ (-8 : ℤ)

def swD (ε t : ℝ) : ℝ := swD0 t + swD2 ε t

def swNegC (t : ℝ) : ℝ := (3 / 5 : ℝ) * t ^ (-2 : ℤ) * besselK 2 t

def swX (t : ℝ) : ℝ := (3 / 5 : ℝ) * t ^ (-1 : ℤ) * besselK 1 t

def swK (ε t : ℝ) : ℝ := t ^ (-1 : ℤ) * besselK 1 t + 8 * swD2 ε t

def swA (ε t : ℝ) : ℝ := swNegC t / swD ε t

def swXbar (ε t : ℝ) : ℝ := (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) / swD ε t

def swQ (ε t : ℝ) : ℝ := swX t / swD ε t - (swA ε t) ^ 2

def swB (ε t : ℝ) : ℝ := swXbar ε t + 2 - swA ε t

def swL (ε t : ℝ) : ℝ := swQ ε t - swA ε t * (swB ε t - 1)

def swVm6 (ε t : ℝ) : ℝ := swK ε t / swD ε t - swXbar ε t * (swXbar ε t + 1)

lemma swD0_pos {t : ℝ} (ht : 0 < t) : 0 < swD0 t := by
  unfold swD0
  have h1 : 0 < t ^ (-3 : ℤ) := zpow_pos ht _
  exact mul_pos h1 (besselK_pos 3 ht)

lemma swD2_nonneg {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : 0 ≤ swD2 ε t := by
  unfold swD2
  have h1 : 0 ≤ t ^ (-8 : ℤ) := (zpow_pos ht _).le
  positivity

lemma swD_pos {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : 0 < swD ε t := by
  unfold swD
  linarith [swD0_pos ht, swD2_nonneg hε ht]

lemma swA_pos {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : 0 < swA ε t := by
  unfold swA swNegC
  have h1 : 0 < t ^ (-2 : ℤ) := zpow_pos ht _
  have hnum : 0 < (3 / 5 : ℝ) * t ^ (-2 : ℤ) * besselK 2 t :=
    mul_pos (mul_pos (by norm_num) h1) (besselK_pos 2 ht)
  exact div_pos hnum (swD_pos hε ht)

lemma hasDerivAt_swD0 {t : ℝ} (ht : 0 < t) :
    HasDerivAt swD0 (-(6 * swD0 t + t ^ (-2 : ℤ) * besselK 2 t) / t) t := by
  unfold swD0
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-3 : ℤ)) ((-3 : ℝ) * t ^ (-4 : ℤ)) t := by
    simpa using hasDerivAt_zpow (-3 : ℤ) t (Or.inl ht.ne')
  have hK := hasDerivAt_besselK 3 ht
  convert hpow.mul hK using 1
  have hrec := besselK_recurrence 3 ht
  norm_num at hrec
  have hK4 : t * besselK 4 t = t * besselK 2 t + 6 * besselK 3 t := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have h31 : (3 + 1 : ℝ) = 4 := by norm_num
  have h3m1 : (3 - 1 : ℝ) = 2 := by norm_num
  rw [h31, h3m1]
  simp only [zpow_neg, zpow_ofNat]
  field_simp [ht0]
  linear_combination hK4

lemma hasDerivAt_t2K2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s ^ (-2 : ℤ) * besselK 2 s)
      (-(4 * (t ^ (-2 : ℤ) * besselK 2 t) + t ^ (-1 : ℤ) * besselK 1 t) / t) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-2 : ℤ)) ((-2 : ℝ) * t ^ (-3 : ℤ)) t := by
    simpa using hasDerivAt_zpow (-2 : ℤ) t (Or.inl ht.ne')
  have hK := hasDerivAt_besselK 2 ht
  convert hpow.mul hK using 1
  have hrec := besselK_recurrence 2 ht
  norm_num at hrec
  have hK3 : t * besselK 3 t = t * besselK 1 t + 4 * besselK 2 t := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have h2m1 : (2 - 1 : ℝ) = 1 := by norm_num
  rw [h21, h2m1]
  simp only [zpow_neg, zpow_ofNat]
  field_simp [ht0]
  linear_combination hK3

lemma hasDerivAt_swD2 (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (swD2 ε) (-8 * swD2 ε t / t) t := by
  unfold swD2
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-8 : ℤ)) ((-8 : ℝ) * t ^ (-9 : ℤ)) t := by
    simpa using hasDerivAt_zpow (-8 : ℤ) t (Or.inl ht.ne')
  convert hpow.const_mul (48 * ε) using 1
  have ht0 : t ≠ 0 := ht.ne'
  rw [zpow_neg, zpow_neg]
  norm_cast
  field_simp [ht0]

theorem sw_hasDerivAt_A_div_t {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    HasDerivAt (fun s => swA ε s / s) (-swL ε t / t ^ 2) t := by
  have hD_pos : 0 < swD ε t := swD_pos hε ht
  have hD_deriv : HasDerivAt (swD ε) (-(6 + swXbar ε t) * swD ε t / t) t := by
    unfold swD
    convert (hasDerivAt_swD0 ht).add (hasDerivAt_swD2 ε ht) using 1
    have hsum_ne : swD0 t + swD2 ε t ≠ 0 := hD_pos.ne'
    unfold swXbar swD
    field_simp [ht.ne', hsum_ne]
    ring
  have hC_deriv : HasDerivAt swNegC (-(4 * swNegC t + swX t) / t) t := by
    unfold swNegC swX
    have h1 := (hasDerivAt_t2K2 ht).const_mul (3 / 5 : ℝ)
    have hfun : (fun s => (3 / 5 : ℝ) * (s ^ (-2 : ℤ) * besselK 2 s)) =
        (fun s => (3 / 5 : ℝ) * s ^ (-2 : ℤ) * besselK 2 s) := by funext s; ring
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hA_deriv : HasDerivAt (swA ε)
      ((-(4 * swNegC t + swX t) / t * swD ε t -
        swNegC t * (-(6 + swXbar ε t) * swD ε t / t)) / (swD ε t) ^ 2) t := by
    unfold swA
    exact hC_deriv.div hD_deriv hD_pos.ne'
  have hdiv : HasDerivAt (fun s => swA ε s / s)
      (((-(4 * swNegC t + swX t) / t * swD ε t -
        swNegC t * (-(6 + swXbar ε t) * swD ε t / t)) / (swD ε t) ^ 2 * t -
        swA ε t * 1) / t ^ 2) t :=
    hA_deriv.div (hasDerivAt_id t) ht.ne'
  convert hdiv using 1
  unfold swL swQ swB swA
  field_simp [ht.ne', hD_pos.ne']
  ring

theorem sw_hasDerivAt_x_div_t {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    HasDerivAt (fun s => swXbar ε s / s) (-swVm6 ε t / t ^ 2) t := by
  have hD_pos : 0 < swD ε t := swD_pos hε ht
  have hD_deriv : HasDerivAt (swD ε) (-(6 + swXbar ε t) * swD ε t / t) t := by
    unfold swD
    convert (hasDerivAt_swD0 ht).add (hasDerivAt_swD2 ε ht) using 1
    have hsum_ne : swD0 t + swD2 ε t ≠ 0 := hD_pos.ne'
    unfold swXbar swD
    field_simp [ht.ne', hsum_ne]
    ring
  have hnum_deriv : HasDerivAt (fun s => s ^ (-2 : ℤ) * besselK 2 s + 2 * swD2 ε s)
      (-(4 * (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) + swK ε t) / t) t := by
    convert (hasDerivAt_t2K2 ht).add ((hasDerivAt_swD2 ε ht).const_mul 2) using 1
    unfold swK
    ring
  have hx_deriv : HasDerivAt (swXbar ε)
      ((-(4 * (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) + swK ε t) / t * swD ε t -
        (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) * (-(6 + swXbar ε t) * swD ε t / t)) /
        (swD ε t) ^ 2) t := by
    unfold swXbar
    exact hnum_deriv.div hD_deriv hD_pos.ne'
  have hdiv : HasDerivAt (fun s => swXbar ε s / s)
      (((-(4 * (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) + swK ε t) / t * swD ε t -
        (t ^ (-2 : ℤ) * besselK 2 t + 2 * swD2 ε t) * (-(6 + swXbar ε t) * swD ε t / t)) /
        (swD ε t) ^ 2 * t - swXbar ε t * 1) / t ^ 2) t :=
    hx_deriv.div (hasDerivAt_id t) ht.ne'
  convert hdiv using 1
  unfold swVm6 swXbar
  field_simp [ht.ne', hD_pos.ne']
  ring

theorem sw_at_zero_strict_neg {t : ℝ} (ht : 0 < t) :
    swVm6 0 t = VShell t - 6 ∧
    swL 0 t = (3 / 5 : ℝ) * (VShell t - 6) ∧
    swL 0 t < 0 ∧
    swVm6 0 t < 0 := by
  have hK3 : besselK 3 t ≠ 0 := (besselK_pos 3 ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hD0_eq : swD 0 t = t ^ (-3 : ℤ) * besselK 3 t := by simp [swD, swD0, swD2]
  have hx0 : swXbar 0 t = xShell t := by
    unfold swXbar xShell swD swD0 swD2
    simp only [mul_zero, zero_mul, add_zero]
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht0, hK3]
  have hA0 : swA 0 t = (3 / 5 : ℝ) * xShell t := by
    unfold swA swNegC xShell swD swD0 swD2
    simp only [mul_zero, zero_mul, add_zero]
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht0, hK3]
  have hK0 : swK 0 t / swD 0 t = u2Shell t := by
    unfold swK u2Shell swD swD0 swD2
    simp only [mul_zero, zero_mul, add_zero]
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht0, hK3]
  have hX0 : swX 0 / swD 0 t = swX 0 / swD 0 t := rfl
  have hXt : swX t / swD 0 t = (3 / 5 : ℝ) * u2Shell t := by
    unfold swX u2Shell swD swD0 swD2
    simp only [mul_zero, zero_mul, add_zero]
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht0, hK3]
  have hVm6 : swVm6 0 t = VShell t - 6 := by
    unfold swVm6 VShell
    rw [hK0, hx0]; ring
  have hL : swL 0 t = (3 / 5 : ℝ) * (VShell t - 6) := by
    unfold swL swQ swB VShell
    rw [hXt, hA0, hx0]; ring
  have hVlt : VShell t - 6 < 0 := by linarith [VShell_lt_six ht]
  exact ⟨hVm6, hL, by linarith, by linarith⟩

theorem seiberg_witten_finite_time_trap {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    ∃ ε > 0, ∀ t ∈ Set.Icc T₁ T₂,
      0 < swA ε t ∧ swL ε t < 0 ∧ swVm6 ε t < 0 := by

  have hK_cont : ∀ ν : ℝ, ContinuousOn (besselK ν) (Set.Ioi 0) :=
    fun ν t ht => (hasDerivAt_besselK ν ht).continuousAt.continuousWithinAt
  have hsub : Set.Icc T₁ T₂ ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le hT₁ ht.1
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ => swD p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swD swD0 swD2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (-3 : ℤ) * besselK 3 p.2)
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine (ContinuousOn.zpow₀ continuous_snd.continuousOn (-3) ?_).mul
        ((hK_cont 3).comp continuous_snd.continuousOn (fun p hp => hsub hp.2))
      intro p hp; left; exact (hsub hp.2).ne'
    have h2 : ContinuousOn (fun p : ℝ × ℝ => 48 * p.1 * p.2 ^ (-8 : ℤ))
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine (continuousOn_const.mul continuous_fst.continuousOn).mul
        (ContinuousOn.zpow₀ continuous_snd.continuousOn (-8) ?_)
      intro p hp; left; exact (hsub hp.2).ne'
    exact h1.add h2
  have hD_ne : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Icc T₁ T₂, swD p.1 p.2 ≠ 0 :=
    fun p hp => (swD_pos hp.1 (hsub hp.2)).ne'
  have hA_cont : ContinuousOn (fun p : ℝ × ℝ => swA p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swA swNegC
    have hnum : ContinuousOn (fun p : ℝ × ℝ => (3 / 5 : ℝ) * p.2 ^ (-2 : ℤ) * besselK 2 p.2)
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine (continuousOn_const.mul
        (ContinuousOn.zpow₀ continuous_snd.continuousOn (-2) ?_)).mul
        ((hK_cont 2).comp continuous_snd.continuousOn (fun p hp => hsub hp.2))
      intro p hp; left; exact (hsub hp.2).ne'
    exact hnum.div hD_cont hD_ne
  have hXbar_cont : ContinuousOn (fun p : ℝ × ℝ => swXbar p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swXbar swD2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (-2 : ℤ) * besselK 2 p.2)
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine (ContinuousOn.zpow₀ continuous_snd.continuousOn (-2) ?_).mul
        ((hK_cont 2).comp continuous_snd.continuousOn (fun p hp => hsub hp.2))
      intro p hp; left; exact (hsub hp.2).ne'
    have h2 : ContinuousOn (fun p : ℝ × ℝ => 2 * (48 * p.1 * p.2 ^ (-8 : ℤ)))
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine continuousOn_const.mul ((continuousOn_const.mul continuous_fst.continuousOn).mul
        (ContinuousOn.zpow₀ continuous_snd.continuousOn (-8) ?_))
      intro p hp; left; exact (hsub hp.2).ne'
    exact (h1.add h2).div hD_cont hD_ne
  have hX_cont : ContinuousOn (fun p : ℝ × ℝ => swX p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swX
    refine (continuousOn_const.mul
      (ContinuousOn.zpow₀ continuous_snd.continuousOn (-1) ?_)).mul
      ((hK_cont 1).comp continuous_snd.continuousOn (fun p hp => hsub hp.2))
    intro p hp; left; exact (hsub hp.2).ne'
  have hKtot_cont : ContinuousOn (fun p : ℝ × ℝ => swK p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swK swD2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (-1 : ℤ) * besselK 1 p.2)
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine (ContinuousOn.zpow₀ continuous_snd.continuousOn (-1) ?_).mul
        ((hK_cont 1).comp continuous_snd.continuousOn (fun p hp => hsub hp.2))
      intro p hp; left; exact (hsub hp.2).ne'
    have h2 : ContinuousOn (fun p : ℝ × ℝ => 8 * (48 * p.1 * p.2 ^ (-8 : ℤ)))
        (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
      refine continuousOn_const.mul ((continuousOn_const.mul continuous_fst.continuousOn).mul
        (ContinuousOn.zpow₀ continuous_snd.continuousOn (-8) ?_))
      intro p hp; left; exact (hsub hp.2).ne'
    exact h1.add h2
  have hL_cont : ContinuousOn (fun p : ℝ × ℝ => swL p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swL swQ swB
    exact ((hX_cont.div hD_cont hD_ne).sub (hA_cont.pow 2)).sub
      (hA_cont.mul (((hXbar_cont.add continuousOn_const).sub hA_cont).sub continuousOn_const))
  have hVm6_cont : ContinuousOn (fun p : ℝ × ℝ => swVm6 p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := by
    unfold swVm6
    exact (hKtot_cont.div hD_cont hD_ne).sub (hXbar_cont.mul (hXbar_cont.add continuousOn_const))

  let M : ℝ × ℝ → ℝ := fun p => max (swL p.1 p.2) (swVm6 p.1 p.2)
  have hM_cont : ContinuousOn M (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) := hL_cont.sup hVm6_cont
  have hM_neg_zero : ∀ t ∈ Set.Icc T₁ T₂, M (0, t) < 0 := fun t ht => by
    have ⟨_, _, hL0, hV0⟩ := sw_at_zero_strict_neg (hsub ht)
    exact max_lt hL0 hV0

  have hopen : ∀ t ∈ Set.Icc T₁ T₂, ∃ δ > 0, ∃ U ∈ nhds t,
      ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ s ∈ U ∩ Set.Icc T₁ T₂, M (ε, s) < 0 := by
    intro t ht
    have hc := hM_cont (0, t) ⟨le_rfl, ht⟩
    have hlt := hM_neg_zero t ht
    have hmem : M ⁻¹' Set.Iio 0 ∈ nhdsWithin (0, t) (Set.Ici 0 ×ˢ Set.Icc T₁ T₂) :=
      hc.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hlt)
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V, hV, W, hW, hVW⟩ := hmem
    rw [Metric.mem_nhdsWithin_iff] at hV
    obtain ⟨r, hr, hrV⟩ := hV
    rw [mem_nhdsWithin] at hW
    obtain ⟨U, hU_open, htU, hUW⟩ := hW
    refine ⟨r / 2, by positivity, U, hU_open.mem_nhds htU, fun ε hε s hs => ?_⟩
    have hεV : ε ∈ V := hrV ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]; linarith [hε.2], hε.1⟩
    have hsW : s ∈ W := hUW ⟨hs.1, hs.2⟩
    exact hVW ⟨hεV, hsW⟩

  choose δ hδ U hU hball using hopen
  have hcov : Set.Icc T₁ T₂ ⊆ ⋃ t : Set.Icc T₁ T₂, interior (U t.1 t.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.mpr (hU t ht)⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Set.Icc T₁ T₂ => interior (U t.1 t.2))
    (fun _ => isOpen_interior) hcov
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hT₁_in : T₁ ∈ Set.Icc T₁ T₂ := ⟨le_rfl, hT⟩
    have := hF hT₁_in
    simp [hemp] at this
  let ε₀ : ℝ := F.inf' hFne (fun t => δ t.1 t.2)
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hFne).mpr fun t _ => hδ t.1 t.2
  refine ⟨ε₀, hε₀_pos, fun t ht => ?_⟩
  have hmem := hF ht
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨u, huF, htu⟩ := hmem
  have hε_le : ε₀ ≤ δ u.1 u.2 := Finset.inf'_le (fun v : Set.Icc T₁ T₂ => δ v.1 v.2) huF
  have hMlt : M (ε₀, t) < 0 := hball u.1 u.2 ε₀ ⟨hε₀_pos.le, hε_le⟩ t ⟨interior_subset htu, ht⟩
  exact ⟨swA_pos hε₀_pos.le (hsub ht), (le_max_left _ _).trans_lt hMlt,
    (le_max_right _ _).trans_lt hMlt⟩

lemma tendsto_pow_mul_exp_neg_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  exact h

lemma tendsto_pow_mul_besselK (ν : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * besselK ν t) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_pow_mul_exp_neg_atTop k).const_mul (Real.exp 1 * besselK ν 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg (by linarith) _) (besselK_pos ν (by linarith)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hdec := besselK_exp_decay ν ht
    have hexp : Real.exp (-(t - 1)) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hdec
    have h1 := mul_le_mul_of_nonneg_left hdec (pow_nonneg (by linarith : (0 : ℝ) ≤ t) k)
    linarith

theorem seiberg_witten_ir_collapse {ε : ℝ} (hε : 0 < ε) :
    Tendsto (swA ε) atTop (nhds 0) ∧
    Tendsto (swXbar ε) atTop (nhds 2) ∧
    Tendsto (swVm6 ε) atTop (nhds 2) ∧
    Tendsto (swL ε) atTop (nhds 0) ∧
    Tendsto (fun t => swA ε t / t) atTop (nhds 0) ∧
    Tendsto (fun t => swXbar ε t / t) atTop (nhds 0) := by
  have hc : (48 * ε : ℝ) ≠ 0 := by positivity

  have hD0_r : Tendsto (fun t => swD0 t / swD2 ε t) atTop (nhds 0) := by
    have h := (tendsto_pow_mul_besselK 3 5).div_const (48 * ε)
    simp only [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold swD0 swD2
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht.ne', hc]
  have hK2_r : Tendsto (fun t => (t ^ (-2 : ℤ) * besselK 2 t) / swD2 ε t) atTop (nhds 0) := by
    have h := (tendsto_pow_mul_besselK 2 6).div_const (48 * ε)
    simp only [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold swD2
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht.ne', hc]
  have hK1_r : Tendsto (fun t => (t ^ (-1 : ℤ) * besselK 1 t) / swD2 ε t) atTop (nhds 0) := by
    have h := (tendsto_pow_mul_besselK 1 7).div_const (48 * ε)
    simp only [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold swD2
    rw [zpow_neg, zpow_neg]; norm_cast
    field_simp [ht.ne', hc]
  have hden : Tendsto (fun t => swD ε t / swD2 ε t) atTop (nhds 1) := by
    have h := hD0_r.add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd2 : swD2 ε t ≠ 0 := by unfold swD2; positivity
    unfold swD
    field_simp [hd2]
  have hA : Tendsto (swA ε) atTop (nhds 0) := by
    have h := ((hK2_r.const_mul (3 / 5 : ℝ)).div hden one_ne_zero)
    simp only [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd2 : swD2 ε t ≠ 0 := by unfold swD2; positivity
    simp only [Pi.div_apply, swA, swNegC]
    field_simp [hd2]
  have hXbar : Tendsto (swXbar ε) atTop (nhds 2) := by
    have h := ((hK2_r.add (tendsto_const_nhds (x := (2 : ℝ)))).div hden one_ne_zero)
    simp only [zero_add, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd2 : swD2 ε t ≠ 0 := by unfold swD2; positivity
    simp only [Pi.div_apply, swXbar]
    field_simp [hd2]
  have hKdivD : Tendsto (fun t => swK ε t / swD ε t) atTop (nhds 8) := by
    have h := ((hK1_r.add (tendsto_const_nhds (x := (8 : ℝ)))).div hden one_ne_zero)
    simp only [zero_add, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd2 : swD2 ε t ≠ 0 := by unfold swD2; positivity
    simp only [Pi.div_apply, swK]
    field_simp [hd2]
  have hXdivD : Tendsto (fun t => swX t / swD ε t) atTop (nhds 0) := by
    have h := ((hK1_r.const_mul (3 / 5 : ℝ)).div hden one_ne_zero)
    simp only [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd2 : swD2 ε t ≠ 0 := by unfold swD2; positivity
    simp only [Pi.div_apply, swX]
    field_simp [hd2]
  have hVm6 : Tendsto (swVm6 ε) atTop (nhds 2) := by
    unfold swVm6
    have h := hKdivD.sub (hXbar.mul (hXbar.add (tendsto_const_nhds (x := (1 : ℝ)))))
    convert h using 2; norm_num
  have hL : Tendsto (swL ε) atTop (nhds 0) := by
    unfold swL swQ swB
    have h := (hXdivD.sub (hA.pow 2)).sub
      (hA.mul (((hXbar.add (tendsto_const_nhds (x := (2 : ℝ)))).sub hA).sub
        (tendsto_const_nhds (x := (1 : ℝ)))))
    convert h using 2; norm_num
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hAdiv : Tendsto (fun t => swA ε t / t) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hA.mul hinv
  have hXdiv : Tendsto (fun t => swXbar ε t / t) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hXbar.mul hinv
  exact ⟨hA, hXbar, hVm6, hL, hAdiv, hXdiv⟩

theorem seiberg_witten_L_spike {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    (∀ c < swA ε T, ∃ t > T, c < swL ε t) ∧
    (∀ c < swXbar ε T, ∃ t > T, c < swVm6 ε t) := by
  obtain ⟨_, _, _, _, hAdiv, hXdiv⟩ := seiberg_witten_ir_collapse hε
  have hK_cont : ∀ ν : ℝ, ContinuousOn (besselK ν) (Set.Ioi 0) :=
    fun ν t ht => (hasDerivAt_besselK ν ht).continuousAt.continuousWithinAt
  have hL_cont : ∀ R ≥ T, IntervalIntegrable (fun t => swL ε t / t ^ 2) volume T R := by
    intro R hR
    have hsub : Set.uIcc T R ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hR]; intro t ht; exact lt_of_lt_of_le hT ht.1
    refine ContinuousOn.intervalIntegrable ?_
    have hD_c : ContinuousOn (swD ε) (Set.uIcc T R) := by
      unfold swD swD0 swD2
      exact ((ContinuousOn.zpow₀ continuousOn_id (-3) (fun t ht => Or.inl (hsub ht).ne')).mul
        ((hK_cont 3).mono hsub)).add
        (continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-8) (fun t ht => Or.inl (hsub ht).ne')))
    have hD_ne : ∀ t ∈ Set.uIcc T R, swD ε t ≠ 0 := fun t ht => (swD_pos hε.le (hsub ht)).ne'
    have hA_c : ContinuousOn (swA ε) (Set.uIcc T R) := by
      unfold swA swNegC
      exact ((continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-2)
        (fun t ht => Or.inl (hsub ht).ne'))).mul ((hK_cont 2).mono hsub)).div hD_c hD_ne
    have hX_c : ContinuousOn swX (Set.uIcc T R) := by
      unfold swX
      exact (continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-1)
        (fun t ht => Or.inl (hsub ht).ne'))).mul ((hK_cont 1).mono hsub)
    have hXb_c : ContinuousOn (swXbar ε) (Set.uIcc T R) := by
      unfold swXbar swD2
      exact (((ContinuousOn.zpow₀ continuousOn_id (-2) (fun t ht => Or.inl (hsub ht).ne')).mul
        ((hK_cont 2).mono hsub)).add (continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.zpow₀ continuousOn_id (-8) (fun t ht => Or.inl (hsub ht).ne'))))).div hD_c hD_ne
    have hLc : ContinuousOn (swL ε) (Set.uIcc T R) := by
      unfold swL swQ swB
      exact ((hX_c.div hD_c hD_ne).sub (hA_c.pow 2)).sub
        (hA_c.mul (((hXb_c.add continuousOn_const).sub hA_c).sub continuousOn_const))
    exact hLc.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (hsub ht).ne')
  have hV_cont : ∀ R ≥ T, IntervalIntegrable (fun t => swVm6 ε t / t ^ 2) volume T R := by
    intro R hR
    have hsub : Set.uIcc T R ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hR]; intro t ht; exact lt_of_lt_of_le hT ht.1
    refine ContinuousOn.intervalIntegrable ?_
    have hD_c : ContinuousOn (swD ε) (Set.uIcc T R) := by
      unfold swD swD0 swD2
      exact ((ContinuousOn.zpow₀ continuousOn_id (-3) (fun t ht => Or.inl (hsub ht).ne')).mul
        ((hK_cont 3).mono hsub)).add
        (continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-8) (fun t ht => Or.inl (hsub ht).ne')))
    have hD_ne : ∀ t ∈ Set.uIcc T R, swD ε t ≠ 0 := fun t ht => (swD_pos hε.le (hsub ht)).ne'
    have hK_c : ContinuousOn (swK ε) (Set.uIcc T R) := by
      unfold swK swD2
      exact ((ContinuousOn.zpow₀ continuousOn_id (-1) (fun t ht => Or.inl (hsub ht).ne')).mul
        ((hK_cont 1).mono hsub)).add (continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.zpow₀ continuousOn_id (-8) (fun t ht => Or.inl (hsub ht).ne'))))
    have hXb_c : ContinuousOn (swXbar ε) (Set.uIcc T R) := by
      unfold swXbar swD2
      exact (((ContinuousOn.zpow₀ continuousOn_id (-2) (fun t ht => Or.inl (hsub ht).ne')).mul
        ((hK_cont 2).mono hsub)).add (continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.zpow₀ continuousOn_id (-8) (fun t ht => Or.inl (hsub ht).ne'))))).div hD_c hD_ne
    have hVc : ContinuousOn (swVm6 ε) (Set.uIcc T R) := by
      unfold swVm6
      exact (hK_c.div hD_c hD_ne).sub (hXb_c.mul (hXb_c.add continuousOn_const))
    exact hVc.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (hsub ht).ne')
  constructor
  · intro c hc
    exact trace_feedback_obstruction hT hc
      (fun t ht => sw_hasDerivAt_A_div_t hε.le (lt_of_lt_of_le hT ht)) hL_cont hAdiv
  · intro c hc
    exact trace_feedback_obstruction hT hc
      (fun t ht => sw_hasDerivAt_x_div_t hε.le (lt_of_lt_of_le hT ht)) hV_cont hXdiv

theorem banks_zaks_ir_collapse {D negC L : ℝ → ℝ} {c_IR C₀ γ T₀ : ℝ}
    (hc_IR : 0 < c_IR) (hC₀ : 0 ≤ C₀) (hγ : 0 < γ) (hT₀ : 0 < T₀)
    (hD_lb : ∀ t ≥ T₀, c_IR * t ^ (-8 : ℝ) ≤ D t)
    (hC_nn : ∀ t ≥ T₀, 0 ≤ negC t)
    (hC_ub : ∀ t ≥ T₀, negC t ≤ C₀ * t ^ (-(8 + 2 * γ) : ℝ))
    (hode : ∀ t ≥ T₀, HasDerivAt (fun s => (negC s / D s) / s) (-L t / t ^ 2) t)
    (hL_int : ∀ R ≥ T₀, IntervalIntegrable (fun t => L t / t ^ 2) volume T₀ R) :
    Tendsto (fun t => negC t / D t) atTop (nhds 0) ∧
    ∀ c < negC T₀ / D T₀, ∃ t > T₀, c < L t := by
  have hA_tendsto : Tendsto (fun t => negC t / D t) atTop (nhds 0) := by
    have hpow : Tendsto (fun t : ℝ => (C₀ / c_IR) * t ^ (-(2 * γ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (-(2 * γ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by positivity : 0 < 2 * γ)
      simpa using h1.const_mul (C₀ / c_IR)
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards [eventually_ge_atTop T₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT₀ ht
      have hD_pos : 0 < D t := lt_of_lt_of_le (mul_pos hc_IR (rpow_pos_of_pos ht_pos _)) (hD_lb t ht)
      exact div_nonneg (hC_nn t ht) hD_pos.le
    · filter_upwards [eventually_ge_atTop T₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT₀ ht
      have hlb_pos : 0 < c_IR * t ^ (-8 : ℝ) := mul_pos hc_IR (rpow_pos_of_pos ht_pos _)
      have hD_pos : 0 < D t := lt_of_lt_of_le hlb_pos (hD_lb t ht)
      calc negC t / D t
          ≤ (C₀ * t ^ (-(8 + 2 * γ))) / (c_IR * t ^ (-8 : ℝ)) :=
            div_le_div₀ (by positivity) (hC_ub t ht) hlb_pos (hD_lb t ht)
        _ = (C₀ / c_IR) * t ^ (-(2 * γ)) := by
            have hadd : t ^ (-(8 + 2 * γ) : ℝ) = t ^ (-8 : ℝ) * t ^ (-(2 * γ) : ℝ) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            rw [hadd]
            have hrp : t ^ (-8 : ℝ) ≠ 0 := (rpow_pos_of_pos ht_pos _).ne'
            field_simp [hc_IR.ne', hrp]
  have hAdiv : Tendsto (fun t => (negC t / D t) / t) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hA_tendsto.mul tendsto_inv_atTop_zero
  exact ⟨hA_tendsto, fun c hc => trace_feedback_obstruction hT₀ hc hode hL_int hAdiv⟩

end YMMassGap.NonabelianRigidity.IRCFTObstruction
