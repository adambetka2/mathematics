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

def strainRateOfFraction (lam δ : ℝ) : ℝ := (1 - δ) / (2 * lam * δ)

def fractionOfStrainRate (lam c : ℝ) : ℝ := 1 / (1 + 2 * lam * c)

def hamScalingStrain (b₀ lam : ℝ) : ℝ :=
  1 / (8 * Real.sqrt 2 * b₀ * Real.sqrt lam) - 1 / (4 * lam)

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

end YMMassGap.Compensation
