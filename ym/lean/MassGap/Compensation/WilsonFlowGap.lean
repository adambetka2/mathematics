module

public import MassGap.Compensation.Strain
public import MassGap.Compensation.Dilation
public import MassGap.NonabelianRigidity.Wilson4DGap
public import MassGap.NonabelianRigidity.MultiscaleRG
public import MassGap.ClayTrack.GroupCurvature
public import MassGap.RotationShear.Contraction

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.NonabelianRigidity YMMassGap.ClayTrack
open YMMassGap.RotationShear

namespace YMMassGap.Compensation

theorem su2_strong_coupling_anchor :
    0 < 1 / (10 * Real.sqrt 3) ∧
    1 / (10 * Real.sqrt 3) < Real.sqrt 3 / 9 ∧
    su2PoincareGap4D (1 / (10 * Real.sqrt 3)) = 21 / 10 ∧
    ∀ β : ℝ, β ≤ 1 / (10 * Real.sqrt 3) → (21 / 10 : ℝ) ≤ su2PoincareGap4D β := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · unfold su2PoincareGap4D
    field_simp [hs3.ne']
    ring
  · intro β hβ
    unfold su2PoincareGap4D
    have hmul : 3 * Real.sqrt 3 * β ≤ 3 * Real.sqrt 3 * (1 / (10 * Real.sqrt 3)) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have hval : 3 * Real.sqrt 3 * (1 / (10 * Real.sqrt 3)) = 3 / 10 := by
      field_simp [hs3.ne']
    linarith

theorem su2_wilson_strain_flow_propagation {f Γ c S : ℝ → ℝ} {β₀ β₁ : ℝ}
    (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (h01 : β₀ ≤ β₁)
    (hanchor : su2PoincareGap4D β₀ ≤ f β₀)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S β) β)
    (dΓ : ∀ β ∈ Icc β₀ β₁, HasDerivAt Γ (c β) β)
    (hstretch : ∀ β ∈ Icc β₀ β₁, S β ≤ c β * f β) :
    3 * (1 - 3 * Real.sqrt 3 * β₀) * Real.exp (-2 * (Γ β₁ - Γ β₀)) ≤ f β₁ ∧ 0 < f β₁ := by
  have hpos0 : 0 < su2PoincareGap4D β₀ := su2PoincareGap4D_pos hβ₀_lt
  have hprop := LieFrame.strain_gap_lower_bound h01 df dΓ hstretch
  have hle : su2PoincareGap4D β₀ * Real.exp (-2 * (Γ β₁ - Γ β₀)) ≤ f β₁ :=
    (mul_le_mul_of_nonneg_right hanchor (Real.exp_pos _).le).trans hprop
  refine ⟨hle, lt_of_lt_of_le (mul_pos hpos0 (Real.exp_pos _)) hle⟩

def strainRateOfFraction (lam δ : ℝ) : ℝ := (1 - δ) / (2 * lam * δ)

def fractionOfStrainRate (lam c : ℝ) : ℝ := 1 / (1 + 2 * lam * c)

theorem strainRate_fraction_inv {lam c δ : ℝ} (hlam : lam ≠ 0)
    (hc : 1 + 2 * lam * c ≠ 0) (hδ : δ ≠ 0) :
    strainRateOfFraction lam (fractionOfStrainRate lam c) = c ∧
    fractionOfStrainRate lam (strainRateOfFraction lam δ) = δ := by
  unfold strainRateOfFraction fractionOfStrainRate
  constructor
  · field_simp [hlam, hc]; ring
  · field_simp [hlam, hδ]; ring

theorem strain_iff_surviving_fraction {lam s δ f K_W U_W K U S : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hδ : 0 < δ)
    (hsplit : f = K_W + U_W) (hU_W : U_W = -2 * lam * S)
    (hK : K = (s / 2) * K_W) (hU : U = (s / 2) * U_W) :
    S ≤ strainRateOfFraction lam δ * f ↔ -U ≤ (1 - δ) * K := by
  unfold strainRateOfFraction
  have hden : 0 < 2 * lam * δ := by positivity
  have hs2 : 0 < s / 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, hsplit, hU_W, hK, hU]
  constructor
  · intro h
    have h1 : 2 * lam * S ≤ (1 - δ) * K_W := by nlinarith
    nlinarith
  · intro h
    have h1 : 2 * lam * S ≤ (1 - δ) * K_W := by nlinarith
    nlinarith

def hamScalingStrain (b₀ lam : ℝ) : ℝ :=
  1 / (8 * Real.sqrt 2 * b₀ * Real.sqrt lam) - 1 / (4 * lam)

theorem hamScalingStrain_eq_strainRateOfFraction {b₀ s : ℝ} (hb₀ : 0 < b₀) (hs : 0 < s) :
    hamScalingStrain b₀ (2 / s ^ 2) = strainRateOfFraction (2 / s ^ 2) (scalingFraction b₀ s) := by
  unfold hamScalingStrain strainRateOfFraction scalingFraction
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt : Real.sqrt (2 / s ^ 2) = Real.sqrt 2 / s := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hs.le]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 + 2 * b₀ * s ≠ 0 := by positivity
  rw [hsqrt]
  field_simp [hb₀.ne', hs.ne', hs2.ne', hden]
  ring_nf
  rw [hsq2]
  ring

theorem ham_strain_to_scaling_law {f S : ℝ → ℝ} {b₀ s₁ s₀ : ℝ}
    (hb₀ : 0 < b₀) (hs₁ : 0 < s₁) (h10 : s₁ ≤ s₀)
    (df : ∀ lam ∈ Icc (2 / s₀ ^ 2) (2 / s₁ ^ 2), HasDerivAt f (-2 * S lam) lam)
    (hstretch : ∀ lam ∈ Icc (2 / s₀ ^ 2) (2 / s₁ ^ 2),
      S lam ≤ hamScalingStrain b₀ lam * f lam) :
    (s₀ / 2 * f (2 / s₀ ^ 2)) * Real.exp (-(1 / (2 * b₀) * (1 / s₁ - 1 / s₀))) ≤
      s₁ / 2 * f (2 / s₁ ^ 2) := by
  have hs₀ : 0 < s₀ := hs₁.trans_le h10
  have hlam₀_pos : 0 < 2 / s₀ ^ 2 := by positivity
  have hlam_le : 2 / s₀ ^ 2 ≤ 2 / s₁ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hs₁.le h10 2)
  let Γ : ℝ → ℝ := fun lam =>
    Real.sqrt lam / (4 * Real.sqrt 2 * b₀) - Real.log lam / 4
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have dΓ : ∀ lam ∈ Icc (2 / s₀ ^ 2) (2 / s₁ ^ 2),
      HasDerivAt Γ (hamScalingStrain b₀ lam) lam := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam.1
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have d1 : HasDerivAt (fun u => Real.sqrt u / (4 * Real.sqrt 2 * b₀))
        ((1 / (2 * Real.sqrt lam)) / (4 * Real.sqrt 2 * b₀)) lam :=
      (Real.hasDerivAt_sqrt hlam_pos.ne').div_const (4 * Real.sqrt 2 * b₀)
    have d2 : HasDerivAt (fun u => Real.log u / 4) (lam⁻¹ / 4) lam :=
      (Real.hasDerivAt_log hlam_pos.ne').div_const 4
    refine (d1.sub d2).congr_deriv ?_
    unfold hamScalingStrain
    field_simp [hb₀.ne', hs2.ne', hlam_pos.ne', hsqrt_pos.ne']
    ring
  have hprop := LieFrame.strain_gap_lower_bound hlam_le df dΓ hstretch
  have hsqrt1 : Real.sqrt (2 / s₁ ^ 2) = Real.sqrt 2 / s₁ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hs₁.le]
  have hsqrt0 : Real.sqrt (2 / s₀ ^ 2) = Real.sqrt 2 / s₀ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hs₀.le]
  have hΓ_diff : -2 * (Γ (2 / s₁ ^ 2) - Γ (2 / s₀ ^ 2)) =
      -(1 / (2 * b₀) * (1 / s₁ - 1 / s₀)) + Real.log (s₀ / s₁) := by
    dsimp only [Γ]
    rw [hsqrt1, hsqrt0]
    have hlog1 : Real.log (2 / s₁ ^ 2) = Real.log 2 - 2 * Real.log s₁ := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; ring
    have hlog0 : Real.log (2 / s₀ ^ 2) = Real.log 2 - 2 * Real.log s₀ := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; ring
    rw [hlog1, hlog0, Real.log_div hs₀.ne' hs₁.ne']
    field_simp [hb₀.ne', hs2.ne', hs₁.ne', hs₀.ne']
    ring
  rw [hΓ_diff, Real.exp_add, Real.exp_log (div_pos hs₀ hs₁)] at hprop
  have hmul := mul_le_mul_of_nonneg_left hprop (show 0 ≤ s₁ / 2 by positivity)
  have hlhs : s₁ / 2 * (f (2 / s₀ ^ 2) * (Real.exp (-(1 / (2 * b₀) * (1 / s₁ - 1 / s₀))) * (s₀ / s₁))) =
      (s₀ / 2 * f (2 / s₀ ^ 2)) * Real.exp (-(1 / (2 * b₀) * (1 / s₁ - 1 / s₀))) := by
    field_simp [hs₁.ne']
  linarith

def euclScalingStrain (κ b₀ q β : ℝ) : ℝ :=
  1 / (2 * κ * b₀) + q / (2 * β)

def euclScalingSpacing (κ b₀ q β₀ a₀ β : ℝ) : ℝ :=
  a₀ * (β₀ / β) ^ (q / 2) * Real.exp (-(β - β₀) / (2 * κ * b₀))

theorem euclScalingStrain_propagation {f S : ℝ → ℝ} {κ b₀ q β₀ β₁ : ℝ}
    (hκ : 0 < κ) (hb₀ : 0 < b₀) (hβ₀ : 0 < β₀) (h01 : β₀ ≤ β₁)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S β) β)
    (hstretch : ∀ β ∈ Icc β₀ β₁, S β ≤ euclScalingStrain κ b₀ q β * f β) :
    f β₀ * (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * b₀)) ≤ f β₁ := by
  have hβ₁ : 0 < β₁ := hβ₀.trans_le h01
  let Γ : ℝ → ℝ := fun β => β / (2 * κ * b₀) + (q / 2) * Real.log β
  have dΓ : ∀ β ∈ Icc β₀ β₁, HasDerivAt Γ (euclScalingStrain κ b₀ q β) β := by
    intro β hβ
    have hβ_pos : 0 < β := hβ₀.trans_le hβ.1
    have d1 : HasDerivAt (fun u : ℝ => u / (2 * κ * b₀)) (1 / (2 * κ * b₀)) β :=
      (hasDerivAt_id' β).div_const (2 * κ * b₀)
    have d2 : HasDerivAt (fun u : ℝ => (q / 2) * Real.log u) ((q / 2) * β⁻¹) β :=
      (Real.hasDerivAt_log hβ_pos.ne').const_mul (q / 2)
    refine (d1.add d2).congr_deriv ?_
    unfold euclScalingStrain
    field_simp [hκ.ne', hb₀.ne', hβ_pos.ne']
  have hprop := LieFrame.strain_gap_lower_bound h01 df dΓ hstretch
  have hexp : Real.exp (-2 * (Γ β₁ - Γ β₀)) =
      (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * b₀)) := by
    have harg : -2 * (Γ β₁ - Γ β₀) =
        Real.log (β₀ / β₁) * q + (-(β₁ - β₀) / (κ * b₀)) := by
      dsimp only [Γ]
      rw [Real.log_div hβ₀.ne' hβ₁.ne']
      field_simp [hκ.ne', hb₀.ne']
      ring
    rw [harg, Real.exp_add, ← Real.rpow_def_of_pos (div_pos hβ₀ hβ₁) q]
  rw [hexp] at hprop
  linarith

lemma sqrt_scaling_floor_of_gap_bound {f₀ fβ₁ κ b₀ q β₀ β₁ a₀ : ℝ}
    (hf₀ : 0 < f₀) (hκ : 0 < κ) (hb₀ : 0 < b₀) (hβ₀ : 0 < β₀) (h01 : β₀ ≤ β₁) (ha₀ : 0 < a₀)
    (hgap : f₀ * (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * b₀)) ≤ fβ₁) :
    (Real.sqrt f₀ / a₀) * euclScalingSpacing κ b₀ q β₀ a₀ β₁ ≤ Real.sqrt fβ₁ := by
  have hβ₁ : 0 < β₁ := hβ₀.trans_le h01
  have hratio_pos : 0 < β₀ / β₁ := div_pos hβ₀ hβ₁
  have hrpow_sq : ((β₀ / β₁) ^ (q / 2)) ^ 2 = (β₀ / β₁) ^ q := by
    rw [sq, ← Real.rpow_add hratio_pos]
    congr 1; ring
  have hexp_sq : (Real.exp (-(β₁ - β₀) / (2 * κ * b₀))) ^ 2 =
      Real.exp (-(β₁ - β₀) / (κ * b₀)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp [hκ.ne', hb₀.ne']
    ring
  have hlhs_eq : (Real.sqrt f₀ / a₀) * euclScalingSpacing κ b₀ q β₀ a₀ β₁ =
      Real.sqrt f₀ * (β₀ / β₁) ^ (q / 2) * Real.exp (-(β₁ - β₀) / (2 * κ * b₀)) := by
    unfold euclScalingSpacing
    field_simp [ha₀.ne']
  rw [hlhs_eq]
  have hsq : (Real.sqrt f₀ * (β₀ / β₁) ^ (q / 2) * Real.exp (-(β₁ - β₀) / (2 * κ * b₀))) ^ 2 =
      f₀ * (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * b₀)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hf₀.le, hrpow_sq, hexp_sq]
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt f₀ * (β₀ / β₁) ^ (q / 2) *
      Real.exp (-(β₁ - β₀) / (2 * κ * b₀)) by positivity), hsq]
  exact Real.sqrt_le_sqrt hgap

def su2Beta0 : ℝ := 11 / (24 * Real.pi ^ 2)

lemma su2Beta0_pos : 0 < su2Beta0 := by
  unfold su2Beta0; positivity

theorem su2_critical_strain_rate_eq :
    2 * 4 * su2Beta0 = su2BetaSlope1Loop ∧
    1 / (2 * 4 * su2Beta0) = 3 * Real.pi ^ 2 / 11 ∧
    1 / (4 * su2Beta0) = 6 * Real.pi ^ 2 / 11 := by
  unfold su2Beta0 su2BetaSlope1Loop
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨by field_simp [hpi]; ring, by field_simp [hpi]; ring, by field_simp [hpi]; ring⟩

theorem su2_asymptotic_scaling_of_strain_bound {f S : ℝ → ℝ} {q β₀ β₁ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (h01 : β₀ ≤ β₁) (ha₀ : 0 < a₀)
    (hanchor : su2PoincareGap4D β₀ ≤ f β₀)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S β) β)
    (hstretch : ∀ β ∈ Icc β₀ β₁,
      S β ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * β)) * f β) :
    3 * (1 - 3 * Real.sqrt 3 * β₀) * (β₀ / β₁) ^ q *
        Real.exp (-(6 * Real.pi ^ 2 / 11) * (β₁ - β₀)) ≤ f β₁ ∧
    (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) *
        (a₀ * (β₀ / β₁) ^ (q / 2) * Real.exp (-(3 * Real.pi ^ 2 / 11) * (β₁ - β₀))) ≤
      Real.sqrt (f β₁) := by
  obtain ⟨_, hc1, hc2⟩ := su2_critical_strain_rate_eq
  have hstr' : ∀ β ∈ Icc β₀ β₁, S β ≤ euclScalingStrain 4 su2Beta0 q β * f β := by
    intro β hβ
    unfold euclScalingStrain
    rw [hc1]
    exact hstretch β hβ
  have hprop := euclScalingStrain_propagation (by norm_num : (0 : ℝ) < 4) su2Beta0_pos
    hβ₀_pos h01 df hstr'
  have hpos0 : 0 < su2PoincareGap4D β₀ := su2PoincareGap4D_pos hβ₀_lt
  have hβ₁ : 0 < β₁ := hβ₀_pos.trans_le h01
  have hgap : su2PoincareGap4D β₀ * (β₀ / β₁) ^ q *
      Real.exp (-(β₁ - β₀) / (4 * su2Beta0)) ≤ f β₁ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hanchor (by positivity))
      (Real.exp_pos _).le).trans hprop
  have hsqrt := sqrt_scaling_floor_of_gap_bound hpos0 (by norm_num : (0 : ℝ) < 4)
    su2Beta0_pos hβ₀_pos h01 ha₀ hgap
  have he1 : -(β₁ - β₀) / (4 * su2Beta0) = -(6 * Real.pi ^ 2 / 11) * (β₁ - β₀) := by
    rw [show -(β₁ - β₀) / (4 * su2Beta0) = -(1 / (4 * su2Beta0)) * (β₁ - β₀) by ring, hc2]
  have he2 : -(β₁ - β₀) / (2 * 4 * su2Beta0) = -(3 * Real.pi ^ 2 / 11) * (β₁ - β₀) := by
    rw [show -(β₁ - β₀) / (2 * 4 * su2Beta0) = -(1 / (2 * 4 * su2Beta0)) * (β₁ - β₀) by ring, hc1]
  unfold su2PoincareGap4D at hgap hsqrt
  unfold euclScalingSpacing at hsqrt
  rw [he1] at hgap
  rw [he2] at hsqrt
  exact ⟨hgap, hsqrt⟩

theorem all_simple_groups_scaling_strain_criterion (g : Gauge)
    {f S : ℝ → ℝ} {κ q β₀ β₁ f₀ a₀ : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (h01 : β₀ ≤ β₁) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ β ∈ Icc β₀ β₁, HasDerivAt f (-2 * S β) β)
    (hstretch : ∀ β ∈ Icc β₀ β₁,
      S β ≤ euclScalingStrain κ (afBetaSlope g) q β * f β) :
    0 < afBetaSlope g ∧
    f₀ * (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * afBetaSlope g)) ≤ f β₁ ∧
    (Real.sqrt f₀ / a₀) * euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ β₁ ≤
      Real.sqrt (f β₁) := by
  have hb₀ : 0 < afBetaSlope g := (gauge_universal_nonabelian_invariants g).2.2.2.1
  have hprop := euclScalingStrain_propagation hκ hb₀ hβ₀ h01 df hstretch
  have hβ₁ : 0 < β₁ := hβ₀.trans_le h01
  have hgap : f₀ * (β₀ / β₁) ^ q * Real.exp (-(β₁ - β₀) / (κ * afBetaSlope g)) ≤ f β₁ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hanchor (by positivity))
      (Real.exp_pos _).le).trans hprop
  exact ⟨hb₀, hgap, sqrt_scaling_floor_of_gap_bound hf₀ hκ hb₀ hβ₀ h01 ha₀ hgap⟩

theorem hasContinuousGap_paddedOpReal_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ → H →L[ℝ] H} {Ω : H} {Δ : ℝ}
    (hgap : HasContinuousGap T Ω Δ) (S₀ : H →L[ℝ] H)
    (hvac_r : S₀ Ω = 0) (hvac_l : ∀ x : H, ⟪Ω, S₀ x⟫ = 0)
    {L : ℝ} (hL : 0 < L) :
    ‖paddedOpReal T S₀ L‖ ≤ L ^ 4 * Real.exp (-Δ * L) * ‖S₀‖ := by
  obtain ⟨_hΔ, hΩ_norm, _hT0, hTadd, hTvac, hTsymm, _hTnn, _hTle1, hTdecay⟩ := hgap
  have hdecay_vec : ∀ (t : ℝ), 0 ≤ t → ∀ v : H, ⟪v, Ω⟫ = 0 →
      ‖T t v‖ ≤ Real.exp (-Δ * t) * ‖v‖ := by
    intro t ht v hv
    have hsq : ‖T t v‖ ^ 2 ≤ (Real.exp (-Δ * t) * ‖v‖) ^ 2 := by
      have hnorm : ‖T t v‖ ^ 2 = ⟪v, T (t + t) v⟫ := by
        rw [← real_inner_self_eq_norm_sq, hTsymm ht, hTadd ht ht, ContinuousLinearMap.comp_apply]
      rw [hnorm]
      have hd := hTdecay (add_nonneg ht ht) v hv
      have hexp : Real.exp (-Δ * (t + t)) = Real.exp (-Δ * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp] at hd
      rw [mul_pow]
      exact hd
    exact le_of_sq_le_sq hsq (by positivity)
  have hcore : ‖(T (L / 2)).comp (S₀.comp (T (L / 2)))‖ ≤ Real.exp (-Δ * L) * ‖S₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hhalf : 0 ≤ L / 2 := by linarith
    let xc : H := x - ⟪x, Ω⟫ • Ω
    have hxc_orth : ⟪xc, Ω⟫ = 0 := by
      dsimp only [xc]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hΩ_norm]; ring
    have hx_split : x = xc + ⟪x, Ω⟫ • Ω := by
      dsimp only [xc]; abel
    have hTx : T (L / 2) x = T (L / 2) xc + ⟪x, Ω⟫ • Ω := by
      conv_lhs => rw [hx_split]
      rw [map_add, map_smul, hTvac hhalf]
    have hS0_Tx : S₀ (T (L / 2) x) = S₀ (T (L / 2) xc) := by
      rw [hTx, map_add, map_smul, hvac_r, smul_zero, add_zero]
    simp only [ContinuousLinearMap.comp_apply, hS0_Tx]
    have h1 := hdecay_vec (L / 2) hhalf (S₀ (T (L / 2) xc))
      (by rw [real_inner_comm]; exact hvac_l _)
    have h2 := S₀.le_opNorm (T (L / 2) xc)
    have h3 := hdecay_vec (L / 2) hhalf xc hxc_orth
    have hxc_le : ‖xc‖ ≤ ‖x‖ := by
      have hsq : ‖xc‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have horth : ⟪xc, ⟪x, Ω⟫ • Ω⟫ = 0 := by
          rw [real_inner_smul_right, hxc_orth, mul_zero]
        have hpyth : ‖x‖ ^ 2 = ‖xc‖ ^ 2 + ‖⟪x, Ω⟫ • Ω‖ ^ 2 := by
          conv_lhs => rw [hx_split]
          rw [norm_add_sq_real, horth]; ring
        linarith [sq_nonneg ‖⟪x, Ω⟫ • Ω‖]
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    have hexp_mul : Real.exp (-Δ * (L / 2)) * Real.exp (-Δ * (L / 2)) = Real.exp (-Δ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖T (L / 2) (S₀ (T (L / 2) xc))‖
        ≤ Real.exp (-Δ * (L / 2)) * ‖S₀ (T (L / 2) xc)‖ := h1
      _ ≤ Real.exp (-Δ * (L / 2)) * (‖S₀‖ * ‖T (L / 2) xc‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-Δ * (L / 2)) * (‖S₀‖ * (Real.exp (-Δ * (L / 2)) * ‖xc‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg S₀)) (Real.exp_pos _).le
      _ = (Real.exp (-Δ * (L / 2)) * Real.exp (-Δ * (L / 2))) * ‖S₀‖ * ‖xc‖ := by ring
      _ = Real.exp (-Δ * L) * ‖S₀‖ * ‖xc‖ := by rw [hexp_mul]
      _ ≤ Real.exp (-Δ * L) * ‖S₀‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left hxc_le (by positivity)
  unfold paddedOpReal
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc L ^ 4 * ‖(T (L / 2)).comp (S₀.comp (T (L / 2)))‖
      ≤ L ^ 4 * (Real.exp (-Δ * L) * ‖S₀‖) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = L ^ 4 * Real.exp (-Δ * L) * ‖S₀‖ := by ring

theorem hasContinuousGap_paddedOpReal_smallMean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ → H →L[ℝ] H} {Ω : H} {Δ : ℝ}
    (hgap : HasContinuousGap T Ω Δ) (S₀ : H →L[ℝ] H)
    (hvac_r : S₀ Ω = 0) (hvac_l : ∀ x : H, ⟪Ω, S₀ x⟫ = 0) :
    Tendsto (fun L : ℝ => ‖paddedOpReal T S₀ L‖) atTop (𝓝 0) ∧
    ∀ L₀ : ℝ, 0 < L₀ →
      Tendsto (fun j : ℕ => ‖paddedOpReal T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
      Axis.SmallMean (fun j : ℕ => ‖paddedOpReal T S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hΔ : 0 < Δ := hgap.1
  have hexp_zero : Tendsto (fun L : ℝ => L ^ 4 * Real.exp (-Δ * L)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have hmul : Tendsto (fun L : ℝ => Δ * L) atTop atTop :=
      Tendsto.const_mul_atTop hΔ tendsto_id
    have hcomp := (h1.comp hmul).div_const (Δ ^ 4)
    rw [zero_div] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with L
    simp only [Function.comp_def, mul_pow, neg_mul]
    field_simp [hΔ.ne']
  have hcont : Tendsto (fun L : ℝ => ‖paddedOpReal T S₀ L‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hexp_zero.mul_const ‖S₀‖)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simpa [neg_mul] using hasContinuousGap_paddedOpReal_le hgap S₀ hvac_r hvac_l hL
  refine ⟨hcont, fun L₀ hL₀ => ?_⟩
  have hpow : Tendsto (fun j : ℕ => L₀ * (2 : ℝ) ^ j) atTop atTop :=
    Tendsto.const_mul_atTop hL₀ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hdyad : Tendsto (fun j : ℕ => ‖paddedOpReal T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) :=
    hcont.comp hpow
  exact ⟨hdyad, smallMean_of_tendsto_zero (fun _ => norm_nonneg _) hdyad⟩

theorem strain_flow_to_continuum_gap_and_shear (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_strain : ℝ → ℝ} {κ q β₀ f₀ a₀ : ℝ}
    (hκ : 0 < κ) (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : f₀ ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_strain u) u)
    (hstretch : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_strain u ≤ euclScalingStrain κ (afBetaSlope g) q u * f u)
    (hTune : ∀ k, a k ≤ euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ (β k))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt f₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt f₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hΔ_pos : 0 < Real.sqrt f₀ / a₀ := div_pos (Real.sqrt_pos.mpr hf₀) ha₀
  have hfreq : ∃ᶠ k in atTop, (Real.sqrt f₀ / a₀) * a k ≤ m k := by
    refine Frequently.of_forall fun k => ?_
    have hcrit := (all_simple_groups_scaling_strain_criterion g hκ hβ₀ (hβ_ge k) hf₀ ha₀
      hanchor (df k) (hstretch k)).2.2
    calc (Real.sqrt f₀ / a₀) * a k
        ≤ (Real.sqrt f₀ / a₀) * euclScalingSpacing κ (afBetaSlope g) q β₀ a₀ (β k) :=
          mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      _ ≤ Real.sqrt (f (β k)) := hcrit
      _ ≤ m k := hMass k
  have hContGap : HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt f₀ / a₀) :=
    Survival.of_frequent hScale hTransfer hΔ_pos hfreq
  refine ⟨hΔ_pos, hContGap, fun S₀ hr hl => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hContGap S₀ hr hl
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

theorem su2_strain_flow_to_continuum_gap_and_shear
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {f S_strain : ℝ → ℝ} {q β₀ a₀ : ℝ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < Real.sqrt 3 / 9) (ha₀ : 0 < a₀)
    (hβ_ge : ∀ k, β₀ ≤ β k)
    (hanchor : su2PoincareGap4D β₀ ≤ f β₀)
    (df : ∀ k, ∀ u ∈ Icc β₀ (β k), HasDerivAt f (-2 * S_strain u) u)
    (hstretch : ∀ k, ∀ u ∈ Icc β₀ (β k),
      S_strain u ≤ (3 * Real.pi ^ 2 / 11 + q / (2 * u)) * f u)
    (hTune : ∀ k, a k ≤ a₀ * (β₀ / β k) ^ (q / 2) *
      Real.exp (-(3 * Real.pi ^ 2 / 11) * (β k - β₀)))
    (hMass : ∀ k, Real.sqrt (f (β k)) ≤ m k) :
    0 < Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S)
      (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hpos0 : 0 < 3 * (1 - 3 * Real.sqrt 3 * β₀) := su2PoincareGap4D_pos hβ₀_lt
  have hΔ_pos : 0 < Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀ :=
    div_pos (Real.sqrt_pos.mpr hpos0) ha₀
  have hfreq : ∃ᶠ k in atTop, (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) * a k ≤ m k := by
    refine Frequently.of_forall fun k => ?_
    have hsu2 := (su2_asymptotic_scaling_of_strain_bound hβ₀_pos hβ₀_lt (hβ_ge k) ha₀
      hanchor (df k) (hstretch k)).2
    calc (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) * a k
        ≤ (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) *
            (a₀ * (β₀ / β k) ^ (q / 2) * Real.exp (-(3 * Real.pi ^ 2 / 11) * (β k - β₀))) :=
          mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      _ ≤ Real.sqrt (f (β k)) := hsu2
      _ ≤ m k := hMass k
  have hContGap : HasContinuousGap (osContSemigroup S) (osContVac S)
      (Real.sqrt (3 * (1 - 3 * Real.sqrt 3 * β₀)) / a₀) :=
    Survival.of_frequent hScale hTransfer hΔ_pos hfreq
  refine ⟨hΔ_pos, hContGap, fun S₀ hr hl => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hContGap S₀ hr hl
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

end YMMassGap.Compensation
