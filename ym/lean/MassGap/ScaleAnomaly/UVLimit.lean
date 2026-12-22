module

public import MassGap.ScaleAnomaly.DeTurckSoftRG

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section APE4DExactUVSpectrum

def ape4DMinGram (n : ℕ) (α : ℝ) : ℝ :=
  2 * (1 - (4 / 3 : ℝ) * α) ^ (2 * n)

def ape4DThetaHard (n : ℕ) (α : ℝ) : ℝ :=
  1 / ape4DMinGram n α

theorem ape_4d_hard_blocking_exact_formula :
    (∀ (n : ℕ) (α : ℝ), α < 3 / 4 →
      0 < ape4DMinGram n α ∧
      ape4DThetaHard n α = 1 / (2 * (1 - (4 / 3 : ℝ) * α) ^ (2 * n))) ∧
    (∀ α : ℝ, ape4DThetaHard 0 α = 1 / 2) ∧
    (∀ α : ℝ, α < 3 / 4 →
      (ape4DThetaHard 2 α ≤ 4 ↔ (1 / 8 : ℝ) ≤ (1 - (4 / 3 : ℝ) * α) ^ 4)) ∧
    (ape4DMinGram 2 (3 / 10) = 162 / 625 ∧
      ape4DThetaHard 2 (3 / 10) = 625 / 162 ∧
      ape4DThetaHard 2 (3 / 10) < 4) ∧
    (4 < ape4DThetaHard 2 (8 / 25)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α hα
    have hbase : 0 < 1 - (4 / 3 : ℝ) * α := by linarith
    refine ⟨?_, rfl⟩
    unfold ape4DMinGram
    positivity
  · intro α
    unfold ape4DThetaHard ape4DMinGram
    norm_num
  · intro α hα
    have hbase : 0 < 1 - (4 / 3 : ℝ) * α := by linarith
    have hpos : 0 < ape4DMinGram 2 α := by unfold ape4DMinGram; positivity
    unfold ape4DThetaHard ape4DMinGram at hpos ⊢
    rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · unfold ape4DThetaHard ape4DMinGram
    norm_num
  · unfold ape4DThetaHard ape4DMinGram
    norm_num

end APE4DExactUVSpectrum

section UniversalSoftPinningThetaFour

theorem soft_block_spin_k0_variational_theta_four (v : Fin 4 → ℝ) (lam : ℝ) :
    let u₀ : Fin 16 → Fin 4 → ℝ := fun _ μ => (1 / 2 : ℝ) * v μ
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, u₀ s₁ μ - u₀ s₂ μ = 0) ∧
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, u₀ s₁ μ + u₀ s₂ μ = v μ) ∧
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, lam * ((u₀ s₁ μ + u₀ s₂ μ) - v μ) = 0) ∧
    (∑ s : Fin 16, ∑ μ : Fin 4, (u₀ s μ) ^ 2 = 4 * ∑ μ : Fin 4, (v μ) ^ 2) := by
  dsimp only
  refine ⟨fun _ _ _ => sub_self _, fun _ _ μ => by ring, fun _ _ μ => by ring, ?_⟩
  calc ∑ _s : Fin 16, ∑ μ : Fin 4, ((1 / 2 : ℝ) * v μ) ^ 2
      = ∑ _s : Fin 16, ((1 / 4 : ℝ) * ∑ μ : Fin 4, (v μ) ^ 2) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by ring
    _ = 16 * ((1 / 4 : ℝ) * ∑ μ : Fin 4, (v μ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    _ = 4 * ∑ μ : Fin 4, (v μ) ^ 2 := by ring

def softConvPrecision (β_h lam β q2 : ℝ) : ℝ :=
  (β_h * q2) / (1 + (β_h / (lam * β)) * q2)

theorem soft_convolution_ir_preservation_and_uv_distortion
    {β_h lam β : ℝ} (hβh : 0 < β_h) (hlam : 0 < lam) (hβ : 0 < β) :
    (∀ q2 : ℝ, 0 < q2 →
      1 / softConvPrecision β_h lam β q2 = 1 / (β_h * q2) + 1 / (lam * β)) ∧
    Tendsto (fun q2 : ℝ => softConvPrecision β_h lam β q2 / q2) (𝓝[>] 0) (𝓝 β_h) ∧
    (∀ q2 : ℝ, 0 < q2 → q2 ≤ 8 →
      0 ≤ 1 - softConvPrecision β_h lam β q2 / (β_h * q2) ∧
      1 - softConvPrecision β_h lam β q2 / (β_h * q2) ≤ (8 * β_h) / (lam * β)) ∧
    (∀ {ε q2 : ℝ}, 0 < ε → 0 < q2 → q2 ≤ 8 →
      (8 * β_h) / (ε * β) ≤ lam →
      1 - softConvPrecision β_h lam β q2 / (β_h * q2) ≤ ε) := by
  have hden_pos : ∀ q2 : ℝ, 0 ≤ q2 → 0 < 1 + (β_h / (lam * β)) * q2 := fun q2 hq2 => by
    have : 0 ≤ (β_h / (lam * β)) * q2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q2 hq2
    unfold softConvPrecision
    have hd : 1 + (β_h / (lam * β)) * q2 ≠ 0 := (hden_pos q2 hq2.le).ne'
    field_simp [hβh.ne', hlam.ne', hβ.ne', hq2.ne', hd]
  · have hev : (fun q2 : ℝ => softConvPrecision β_h lam β q2 / q2) =ᶠ[𝓝[>] 0]
        (fun q2 : ℝ => β_h / (1 + (β_h / (lam * β)) * q2)) := by
      filter_upwards [self_mem_nhdsWithin] with q2 hq2
      have hq2' : q2 ≠ 0 := (Set.mem_Ioi.mp hq2).ne'
      unfold softConvPrecision
      field_simp [hq2']
    refine Filter.Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt (fun q2 : ℝ => β_h / (1 + (β_h / (lam * β)) * q2)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have ht : Tendsto (fun q2 : ℝ => β_h / (1 + (β_h / (lam * β)) * q2)) (𝓝 0) (𝓝 β_h) := by
      simpa using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · intro q2 hq2 hq8
    have hd_pos : 0 < 1 + (β_h / (lam * β)) * q2 := hden_pos q2 hq2.le
    have hratio : 1 - softConvPrecision β_h lam β q2 / (β_h * q2) =
        ((β_h / (lam * β)) * q2) / (1 + (β_h / (lam * β)) * q2) := by
      unfold softConvPrecision
      field_simp [hβh.ne', hlam.ne', hβ.ne', hq2.ne', hd_pos.ne']
      ring
    rw [hratio]
    have hnum_nn : 0 ≤ (β_h / (lam * β)) * q2 := by positivity
    refine ⟨div_nonneg hnum_nn hd_pos.le, ?_⟩
    have hd_ge1 : 1 ≤ 1 + (β_h / (lam * β)) * q2 := by linarith
    calc ((β_h / (lam * β)) * q2) / (1 + (β_h / (lam * β)) * q2)
        ≤ ((β_h / (lam * β)) * q2) / 1 := div_le_div_of_nonneg_left hnum_nn zero_lt_one hd_ge1
      _ = (β_h / (lam * β)) * q2 := div_one _
      _ ≤ (β_h / (lam * β)) * 8 := mul_le_mul_of_nonneg_left hq8 (by positivity)
      _ = (8 * β_h) / (lam * β) := by ring
  · intro ε q2 hε hq2 hq8 hlam_ge
    have hd_pos : 0 < 1 + (β_h / (lam * β)) * q2 := hden_pos q2 hq2.le
    have hratio : 1 - softConvPrecision β_h lam β q2 / (β_h * q2) =
        ((β_h / (lam * β)) * q2) / (1 + (β_h / (lam * β)) * q2) := by
      unfold softConvPrecision
      field_simp [hβh.ne', hlam.ne', hβ.ne', hq2.ne', hd_pos.ne']
      ring
    have hnum_nn : 0 ≤ (β_h / (lam * β)) * q2 := by positivity
    have hd_ge1 : 1 ≤ 1 + (β_h / (lam * β)) * q2 := by linarith
    have h1 : 1 - softConvPrecision β_h lam β q2 / (β_h * q2) ≤ (8 * β_h) / (lam * β) := by
      rw [hratio]
      calc ((β_h / (lam * β)) * q2) / (1 + (β_h / (lam * β)) * q2)
          ≤ ((β_h / (lam * β)) * q2) / 1 := div_le_div_of_nonneg_left hnum_nn zero_lt_one hd_ge1
        _ = (β_h / (lam * β)) * q2 := div_one _
        _ ≤ (β_h / (lam * β)) * 8 := mul_le_mul_of_nonneg_left hq8 (by positivity)
        _ = (8 * β_h) / (lam * β) := by ring
    have h2 : (8 * β_h) / (lam * β) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hlam hβ)]
      have hmul := mul_le_mul_of_nonneg_right hlam_ge (mul_pos hε hβ).le
      have hsimp : (8 * β_h) / (ε * β) * (ε * β) = 8 * β_h := by
        field_simp [hε.ne', hβ.ne']
      linarith
    exact h1.trans h2

end UniversalSoftPinningThetaFour

section SmallFieldHessianLinearGrowth

theorem small_field_conditional_hessian_linear_growth
    {c₀ C_comm δ_p Ric_orb β γ_fluct : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C_comm) (hRic : 0 ≤ Ric_orb) (hβ : 0 < β)
    (hsmall : δ_p ≤ (c₀ / (2 * C_comm)) ^ 2 / 2)
    (hBE : (c₀ - C_comm * Real.sqrt (2 * δ_p)) * β + Ric_orb ≤ γ_fluct) :
    (c₀ / 2) * β + Ric_orb ≤ γ_fluct ∧
    (c₀ / 2) * β ≤ γ_fluct ∧
    0 < γ_fluct ∧
    (∀ γ_min : ℝ, 2 * γ_min / c₀ ≤ β → γ_min ≤ γ_fluct) := by
  have h2δ : 2 * δ_p ≤ (c₀ / (2 * C_comm)) ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (2 * δ_p) ≤ c₀ / (2 * C_comm) := by
    calc Real.sqrt (2 * δ_p)
        ≤ Real.sqrt ((c₀ / (2 * C_comm)) ^ 2) := Real.sqrt_le_sqrt h2δ
      _ = c₀ / (2 * C_comm) := Real.sqrt_sq (by positivity)
  have hdef : C_comm * Real.sqrt (2 * δ_p) ≤ c₀ / 2 := by
    calc C_comm * Real.sqrt (2 * δ_p)
        ≤ C_comm * (c₀ / (2 * C_comm)) := mul_le_mul_of_nonneg_left hsqrt_le hC.le
      _ = c₀ / 2 := by field_simp [hC.ne']
  have h1 : (c₀ / 2) * β + Ric_orb ≤ γ_fluct := by
    have hmul : (c₀ / 2) * β ≤ (c₀ - C_comm * Real.sqrt (2 * δ_p)) * β :=
      mul_le_mul_of_nonneg_right (by linarith) hβ.le
    linarith
  have h2 : (c₀ / 2) * β ≤ γ_fluct := by linarith
  have h3 : 0 < γ_fluct := by
    have : 0 < (c₀ / 2) * β := by positivity
    linarith
  refine ⟨h1, h2, h3, fun γ_min hβmin => ?_⟩
  have hmul : γ_min ≤ (c₀ / 2) * β := by
    have := mul_le_mul_of_nonneg_left hβmin (by positivity : 0 ≤ c₀ / 2)
    have hsimp : (c₀ / 2) * (2 * γ_min / c₀) = γ_min := by field_simp [hc₀.ne']
    linarith
  linarith

end SmallFieldHessianLinearGrowth

section PeierlsIslandDichotomy

theorem peierls_beats_polynomial_island_gap
    {A_P c_P A_I : ℝ} (hAP : 0 ≤ A_P) (hcP : 0 < c_P) (hAI : 0 ≤ A_I) (k : ℕ) :
    (∀ β : ℝ, 0 ≤ β → 0 ≤ A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k)) ∧
    Tendsto (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k)) atTop (𝓝 0) ∧
    (∀ {c₁ ε : ℝ}, 0 < c₁ → 0 < ε →
      ∃ β_UV : ℝ, 0 < β_UV ∧ ∀ β : ℝ, β_UV ≤ β →
        A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) ≤ ε ∧
        1 / (c₁ * β) + A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) ≤ 2 * ε) := by
  have ht_mul : Tendsto (fun β : ℝ => c_P * β) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcP tendsto_id
  have ht_pow : Tendsto (fun β : ℝ => (c_P * β) ^ k * Real.exp (-(c_P * β))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht_mul
  have hscaled : Tendsto
      (fun β : ℝ => (A_P * A_I / c_P ^ k) * ((c_P * β) ^ k * Real.exp (-(c_P * β))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ht_pow.const_mul (A_P * A_I / c_P ^ k)
  have heq : (fun β : ℝ => (A_P * A_I / c_P ^ k) * ((c_P * β) ^ k * Real.exp (-(c_P * β)))) =
      (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k)) := by
    funext β
    have hck : c_P ^ k ≠ 0 := pow_ne_zero k hcP.ne'
    rw [mul_pow]
    field_simp [hck]
  rw [heq] at hscaled
  refine ⟨fun β hβ => by positivity, hscaled, fun {c₁ ε} hc₁ hε => ?_⟩
  have hev : ∀ᶠ β : ℝ in atTop, A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) < ε :=
    (tendsto_order.mp hscaled).2 ε hε
  rcases Filter.eventually_atTop.mp hev with ⟨B, hB⟩
  set β_UV : ℝ := max (max B 1) (1 / (c₁ * ε))
  have hβUV_pos : 0 < β_UV := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (c₁ * ε)) (le_max_right _ _)
  refine ⟨β_UV, hβUV_pos, fun β hβ => ?_⟩
  have hβB : B ≤ β := (le_max_left B 1).trans ((le_max_left _ _).trans hβ)
  have hβsf : 1 / (c₁ * ε) ≤ β := (le_max_right _ _).trans hβ
  have hisl : A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) ≤ ε := (hB β hβB).le
  have hsf : 1 / (c₁ * β) ≤ ε := by
    have hβ_pos : 0 < β := lt_of_lt_of_le hβUV_pos hβ
    have hcβ : 0 < c₁ * β := mul_pos hc₁ hβ_pos
    rw [div_le_iff₀ hcβ]
    have h1 := mul_le_mul_of_nonneg_left hβsf (mul_pos hc₁ hε).le
    have h2 : (c₁ * ε) * (1 / (c₁ * ε)) = 1 := by field_simp [hc₁.ne', hε.ne']
    linarith
  exact ⟨hisl, by linarith⟩

theorem exponential_barrier_defeats_peierls
    {A_P c_0 c_P c_B : ℝ} (hAP : 0 < A_P) (hc0 : 0 < c_0) (hgap : c_P < c_B) :
    Tendsto (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (c_0 * Real.exp (c_B * β)))
      atTop atTop := by
  have hdiff : 0 < c_B - c_P := by linarith
  have h1 : Tendsto (fun β : ℝ => (c_B - c_P) * β) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hdiff tendsto_id
  have h2 : Tendsto (fun β : ℝ => (A_P * c_0) * Real.exp ((c_B - c_P) * β)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hAP hc0) (Real.tendsto_exp_atTop.comp h1)
  have heq : (fun β : ℝ => (A_P * c_0) * Real.exp ((c_B - c_P) * β)) =
      (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (c_0 * Real.exp (c_B * β))) := by
    funext β
    have hexp : Real.exp ((c_B - c_P) * β) = Real.exp (-(c_P * β)) * Real.exp (c_B * β) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [hexp]; ring
  rwa [heq] at h2

end PeierlsIslandDichotomy

section ThreeRegimeInfinityBridge

theorem uv_linear_gap_recursion_improvement
    {C γ_fluct : ℕ → ℝ} {c₁ β_UV C_UV : ℝ}
    (hc₁ : 0 < c₁) (hβUV : 0 < β_UV) (K_UV : ℕ)
    (hstep : ∀ j < K_UV, C j ≤ 1 / γ_fluct j + 4 * C (j + 1))
    (hlinear : ∀ j < K_UV, c₁ * β_UV ≤ γ_fluct j)
    (hanchor : C K_UV ≤ C_UV) :
    C 0 ≤ (4 : ℝ) ^ K_UV * (C_UV + 1 / (3 * (c₁ * β_UV))) := by
  have hr := multiscale_poincare_inv_gap_recursion (θ := 4) (by norm_num) (mul_pos hc₁ hβUV)
    K_UV hstep hlinear hanchor
  simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hr

theorem three_regime_all_beta_to_infinity_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m β : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV γ_basin γ_mid γ_UV a₀ : ℝ}
    (hκ : 0 < κ) (hγb : 0 < γ_basin) (hγm : 0 < γ_mid) (hγUV : 0 < γ_UV) (ha₀ : 0 < a₀)

    (K_mid : ℕ) (C_mid γ_mid_step : ℕ → ℝ)
    (hmid_step : ∀ j < K_mid, C_mid j ≤ 1 / γ_mid_step j + 4 * C_mid (j + 1))
    (hmid_floor : ∀ j < K_mid, γ_mid ≤ γ_mid_step j)
    (hbasin : C_mid K_mid ≤ 1 / γ_basin)

    (hβ_ge : ∀ k, β_UV ≤ β k)
    (K_UV : ℕ → ℕ) (C_UV_seq γ_UV_step : ℕ → ℕ → ℝ)
    (hK_UV_le : ∀ k, (K_UV k : ℝ) ≤ (β k - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hUV_step : ∀ k, ∀ j < K_UV k, C_UV_seq k j ≤ 1 / γ_UV_step k j + 4 * C_UV_seq k (j + 1))
    (hUV_floor : ∀ k, ∀ j < K_UV k, γ_UV ≤ γ_UV_step k j)
    (hUV_stitch : ∀ k, C_UV_seq k (K_UV k) ≤ C_mid 0)
    (hC0_pos : ∀ k, 0 < C_UV_seq k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β k - β_UV) / (2 * κ * afBetaSlope g))))
    (hMass : ∀ k, Real.sqrt (1 / C_UV_seq k 0) ≤ m k) :
    let C_UV_bound : ℝ := (4 : ℝ) ^ K_mid * (1 / γ_basin + 1 / (3 * γ_mid))
    let c₀ : ℝ := 1 / (4 * (C_UV_bound + 1 / (3 * γ_UV)))
    0 < C_UV_bound ∧
    C_mid 0 ≤ C_UV_bound ∧
    0 < Real.sqrt c₀ / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt c₀ / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  dsimp only
  set C_UV_bound : ℝ := (4 : ℝ) ^ K_mid * (1 / γ_basin + 1 / (3 * γ_mid))
  have hCUV_pos : 0 < C_UV_bound := by positivity
  have hmid_rec : C_mid 0 ≤ C_UV_bound := by
    have hr := multiscale_poincare_inv_gap_recursion (θ := 4) (by norm_num) hγm K_mid
      hmid_step hmid_floor hbasin
    simpa [C_UV_bound, show (4 : ℝ) - 1 = 3 by norm_num] using hr
  have hUV_anchor : ∀ k, C_UV_seq k (K_UV k) ≤ C_UV_bound := fun k =>
    (hUV_stitch k).trans hmid_rec
  have hmain := multiscale_langevin_to_continuum_gap g hScale hTransfer hκ hγUV hCUV_pos ha₀
    hβ_ge K_UV C_UV_seq γ_UV_step hK_UV_le hUV_step hUV_floor hUV_anchor hC0_pos hTune hMass
  exact ⟨hCUV_pos, hmid_rec, hmain⟩

end ThreeRegimeInfinityBridge

end YMMassGap.ScaleAnomaly
