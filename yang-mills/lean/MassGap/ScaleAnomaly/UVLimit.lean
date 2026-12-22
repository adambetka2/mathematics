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

end PeierlsIslandDichotomy

section ThreeRegimeInfinityBridge

end ThreeRegimeInfinityBridge

end YMMassGap.ScaleAnomaly
