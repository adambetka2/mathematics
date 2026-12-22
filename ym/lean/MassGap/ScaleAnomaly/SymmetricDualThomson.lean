module

public import MassGap.ScaleAnomaly.QuantumGreenKuboUV
public import MassGap.NonabelianRigidity.SU2ChordalW1

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
open YMMassGap.NonabelianRigidity

namespace YMMassGap.ScaleAnomaly

section UnitQuaternionWSym

def su2X1L : Fin 3 → ℝ :=
  ![1, 0, 0]

def su2X1R (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * (u₂ ^ 2 + u₃ ^ 2), 2 * (u₁ * u₂ + u₀ * u₃), 2 * (u₁ * u₃ - u₀ * u₂)]

def su2X1RInv (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * (u₂ ^ 2 + u₃ ^ 2), 2 * (u₁ * u₂ - u₀ * u₃), 2 * (u₁ * u₃ + u₀ * u₂)]

def vec3NormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

def su2WSym1 (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * (su2X1L i + su2X1R u₀ u₁ u₂ u₃ i)

def su2WSym1Inv (u₀ u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * (su2X1L i + su2X1RInv u₀ u₁ u₂ u₃ i)

theorem su2X1R_eq_qmul_adjoint {u₀ u₁ u₂ u₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    let u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
    let e₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
    (SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 0 = 0 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 1 = su2X1R u₀ u₁ u₂ u₃ 0 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 2 = su2X1R u₀ u₁ u₂ u₃ 1 ∧
     SU2.qmul u (SU2.qmul e₁ (SU2.qconj u)) 3 = su2X1R u₀ u₁ u₂ u₃ 2) ∧
    (SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 0 = 0 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 1 = su2X1RInv u₀ u₁ u₂ u₃ 0 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 2 = su2X1RInv u₀ u₁ u₂ u₃ 1 ∧
     SU2.qmul (SU2.qconj u) (SU2.qmul e₁ u) 3 = su2X1RInv u₀ u₁ u₂ u₃ 2) := by
  dsimp only
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [SU2.qmul, SU2.qconj, su2X1R] <;>
      nlinarith [hs3]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [SU2.qmul, SU2.qconj, su2X1RInv] <;>
      nlinarith [hs3]

theorem s3_wsym_norm_sq_exact {u₀ u₁ u₂ u₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    vec3NormSq (su2WSym1 u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq (su2WSym1Inv u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq su2X1L = 1 ∧
    vec3NormSq (su2X1R u₀ u₁ u₂ u₃) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vec3NormSq su2WSym1 su2X1L su2X1R
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : u₀ ^ 2 + u₁ ^ 2 = 1 - (u₂ ^ 2 + u₃ ^ 2) := by linarith
    nlinarith [hs3, h]
  · unfold vec3NormSq su2WSym1Inv su2X1L su2X1RInv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : u₀ ^ 2 + u₁ ^ 2 = 1 - (u₂ ^ 2 + u₃ ^ 2) := by linarith
    nlinarith [hs3, h]
  · unfold vec3NormSq su2X1L
    norm_num
  · unfold vec3NormSq su2X1R
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hs3]

theorem s3_wsym_general_axis_exact {u₀ u₁ u₂ u₃ ξ₁ ξ₂ ξ₃ : ℝ}
    (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2 = 1) :
    let u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
    let ξq : Fin 4 → ℝ := ![0, ξ₁, ξ₂, ξ₃]
    let adq : Fin 4 → ℝ := SU2.qmul u (SU2.qmul ξq (SU2.qconj u))
    ((1 / 2 : ℝ) * (ξ₁ + adq 1)) ^ 2 +
    ((1 / 2 : ℝ) * (ξ₂ + adq 2)) ^ 2 +
    ((1 / 2 : ℝ) * (ξ₃ + adq 3)) ^ 2 =
      1 - ((u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) - (u₁ * ξ₁ + u₂ * ξ₂ + u₃ * ξ₃) ^ 2) := by
  dsimp only
  set u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
  set ξq : Fin 4 → ℝ := ![0, ξ₁, ξ₂, ξ₃]
  set adq : Fin 4 → ℝ := SU2.qmul u (SU2.qmul ξq (SU2.qconj u))
  have had0 : adq 0 = 0 := by
    dsimp only [adq, u, ξq]; simp [SU2.qmul, SU2.qconj]; ring
  have had_norm : adq 1 ^ 2 + adq 2 ^ 2 + adq 3 ^ 2 = 1 := by
    have hq1 := qmul_euclidSq u (SU2.qmul ξq (SU2.qconj u))
    have hq2 := qmul_euclidSq ξq (SU2.qconj u)
    have hq3 := qconj_euclidSq u
    have hu : euclidSq u = 1 := by dsimp only [euclidSq, u]; simpa using hs3
    have hξq : euclidSq ξq = 1 := by dsimp only [euclidSq, ξq]; simp [hξ]
    have had_eq : euclidSq adq = 1 := by
      change euclidSq (SU2.qmul u (SU2.qmul ξq (SU2.qconj u))) = 1
      rw [hq1, hq2, hq3, hu, hξq]; ring
    dsimp only [euclidSq] at had_eq
    rw [had0] at had_eq
    linarith
  have hdot : ξ₁ * adq 1 + ξ₂ * adq 2 + ξ₃ * adq 3 =
      (u₀ ^ 2 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2) +
        2 * (u₁ * ξ₁ + u₂ * ξ₂ + u₃ * ξ₃) ^ 2 := by
    dsimp only [adq, u, ξq]
    simp only [SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hξ, mul_one] at hdot
  have hsum : ((1 / 2 : ℝ) * (ξ₁ + adq 1)) ^ 2 + ((1 / 2 : ℝ) * (ξ₂ + adq 2)) ^ 2 +
      ((1 / 2 : ℝ) * (ξ₃ + adq 3)) ^ 2 =
      (1 / 4) * ((ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2) + (adq 1 ^ 2 + adq 2 ^ 2 + adq 3 ^ 2) +
        2 * (ξ₁ * adq 1 + ξ₂ * adq 2 + ξ₃ * adq 3)) := by ring
  rw [hsum, hξ, had_norm, hdot]
  linarith

theorem s3_one_link_wsym_zero_residual (κ u₀ u₁ u₂ u₃ : ℝ) :
    let gradS : Fin 3 → ℝ := ![-κ * u₁, -κ * u₂, -κ * u₃]
    let W : Fin 3 → ℝ := su2WSym1 u₀ u₁ u₂ u₃
    let Winv : Fin 3 → ℝ := su2WSym1Inv u₀ u₁ u₂ u₃
    (κ * u₁ + (gradS 0 * W 0 + gradS 1 * W 1 + gradS 2 * W 2) = 0) ∧
    (κ * u₁ + (gradS 0 * Winv 0 + gradS 1 * Winv 1 + gradS 2 * Winv 2) = 0) := by
  dsimp only
  unfold su2WSym1 su2WSym1Inv su2X1L su2X1R su2X1RInv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

end UnitQuaternionWSym

section S3GibbsIntegration

def su2WSymGibbsEnergy (κ : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) /
    su2Z1 κ

theorem su2WSymGibbsEnergy_eq_one_sub_two_cPerp (κ : ℝ) :
    su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ := by
  unfold su2WSymGibbsEnergy su2CPerp
  have hZ : su2Z1 κ ≠ 0 := (su2Z1_pos κ).ne'
  have h1 : IntervalIntegrable (fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x => (2 / 3 : ℝ) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsplit : (∫ x in (-1 : ℝ)..1,
      (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
      su2Z1 κ - (2 / 3) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
    have hcongr : (∫ x in (-1 : ℝ)..1,
        (1 - (2 / 3) * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
        ∫ x in (-1 : ℝ)..1,
          (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) -
            (2 / 3 : ℝ) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) := by
      apply intervalIntegral.integral_congr
      intro x _; ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit]
  set I3 : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
  field_simp [hZ]

theorem s3_wsym_ricci_drop_vs_u1 {κ : ℝ} (hκ : 0 < κ) :
    su2WSymGibbsEnergy κ = 1 - 2 * su2CPerp κ ∧
    1 - 2 * su2CPerp κ ≤ 1 - 2 / (2 + Real.sqrt (4 + κ ^ 2)) ∧
    1 / 2 < 1 - 2 * su2CPerp κ ∧
    1 - 2 * su2CPerp κ < 1 ∧
    (∀ X : ℝ, X ^ 2 = 1 → ((1 / 2 : ℝ) * (X + X)) ^ 2 = 1) := by
  have heq := su2WSymGibbsEnergy_eq_one_sub_two_cPerp κ
  have hlo := (su2MeanCos_enclosure hκ).1
  have hcp_eq := su2CPerp_eq_meanCos_div hκ
  have hcp_q := su2CPerp_lt_quarter hκ
  have hcp_ge : 1 / (2 + Real.sqrt (4 + κ ^ 2)) ≤ su2CPerp κ := by
    rw [hcp_eq, le_div_iff₀ hκ]
    calc 1 / (2 + Real.sqrt (4 + κ ^ 2)) * κ = κ / (2 + Real.sqrt (4 + κ ^ 2)) := by ring
      _ ≤ su2MeanCos κ := hlo
  have h2cp : 2 / (2 + Real.sqrt (4 + κ ^ 2)) ≤ 2 * su2CPerp κ := by
    have : 2 / (2 + Real.sqrt (4 + κ ^ 2)) = 2 * (1 / (2 + Real.sqrt (4 + κ ^ 2))) := by ring
    linarith
  refine ⟨heq, by linarith, by linarith [hcp_q.2], by linarith [hcp_q.1], ?_⟩
  intro X hX
  have : ((1 / 2 : ℝ) * (X + X)) ^ 2 = X ^ 2 := by ring
  rw [this, hX]

end S3GibbsIntegration

section DualThomsonHierarchy

lemma sqrt_four_sub_le {x : ℝ} (hx4 : x ≤ 4) :
    Real.sqrt (4 - x) ≤ 2 - x / 4 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg x]

theorem dual_thomson_order2_beats_four
    {c_AF c_g C_r : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hCr : 0 ≤ C_r)
    {E_W E_r γ_fluct : ℝ → ℝ}
    (hEW_le : ∀ β, 0 < β → E_W β ≤ 4 - c_AF / β)
    (hgam_ge : ∀ β, 0 < β → c_g * β ≤ γ_fluct β)
    (hEr_le : ∀ β, 0 < β → E_r β ≤ C_r / β ^ 2) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      (Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β)) ^ 2 < 4 := by
  let β₀ : ℝ := max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) + 1
  have hβ₀_pos : 0 < β₀ := by
    dsimp only [β₀]
    have : 0 ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hβ_gt1 : c_AF / 4 < β := by
    have : c_AF / 4 ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) := le_max_left _ _
    dsimp only [β₀] at hβ; linarith
  have hβ_gt2 : 16 * C_r / (c_g * c_AF ^ 2) < β := by
    have : 16 * C_r / (c_g * c_AF ^ 2) ≤ max (c_AF / 4) (16 * C_r / (c_g * c_AF ^ 2)) := le_max_right _ _
    dsimp only [β₀] at hβ; linarith
  have hx_le4 : c_AF / β ≤ 4 := by
    rw [div_le_iff₀ hβ_pos]; linarith
  have hsqrt_EW : Real.sqrt (E_W β) ≤ 2 - c_AF / (4 * β) := by
    calc Real.sqrt (E_W β)
        ≤ Real.sqrt (4 - c_AF / β) := Real.sqrt_le_sqrt (hEW_le β hβ_pos)
      _ ≤ 2 - (c_AF / β) / 4 := sqrt_four_sub_le hx_le4
      _ = 2 - c_AF / (4 * β) := by ring
  have hgam_pos : 0 < γ_fluct β := lt_of_lt_of_le (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
  have hratio_lt : E_r β / γ_fluct β < (c_AF / (4 * β)) ^ 2 := by
    have h1 : E_r β / γ_fluct β ≤ (C_r / β ^ 2) / (c_g * β) :=
      div_le_div₀ (by positivity) (hEr_le β hβ_pos) (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
    have h2 : (C_r / β ^ 2) / (c_g * β) = C_r / (c_g * β ^ 3) := by
      field_simp [hβ_pos.ne', hcg.ne']
    have h3 : C_r / (c_g * β ^ 3) < (c_AF / (4 * β)) ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul : 16 * C_r < β * (c_g * c_AF ^ 2) := (div_lt_iff₀ (by positivity)).mp hβ_gt2
      have hmul2 : C_r * (4 * β) ^ 2 = (16 * C_r) * β ^ 2 := by ring
      have hmul3 : c_AF ^ 2 * (c_g * β ^ 3) = (β * (c_g * c_AF ^ 2)) * β ^ 2 := by ring
      rw [hmul2, hmul3]
      exact mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hβ_pos)
    linarith
  have hsqrt_Er : Real.sqrt (E_r β / γ_fluct β) < c_AF / (4 * β) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hratio_lt
  have hsum_nn : 0 ≤ Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β) := by positivity
  have hsum_lt : Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β) < 2 := by linarith
  have hsq : (Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β)) ^ 2 < 2 ^ 2 := by
    nlinarith
  linarith

theorem dual_thomson_order2_hilbert_beats_four
    {c_AF c_g C_r : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hCr : 0 ≤ C_r)
    {E_W E_r γ_fluct : ℝ → ℝ}
    (hEW_nn : ∀ β, 0 < β → 0 ≤ E_W β)
    (hEW_le : ∀ β, 0 < β → E_W β ≤ 4 - c_AF / β)
    (hgam_ge : ∀ β, 0 < β → c_g * β ≤ γ_fluct β)
    (hEr_nn : ∀ β, 0 < β → 0 ≤ E_r β)
    (hEr_le : ∀ β, 0 < β → E_r β ≤ C_r / β ^ 2) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        {G : H →L[ℝ] K} {L : H →L[ℝ] H},
        (∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫) →
        ∀ {u_ξ g_ξ r_ξ : H} {W : K} {normXiSq : ℝ},
          0 < normXiSq →
          L u_ξ = g_ξ →
          ⟪u_ξ, g_ξ⟫ = ⟪G u_ξ, W⟫ + ⟪u_ξ, r_ξ⟫ →
          γ_fluct β * ‖u_ξ‖ ^ 2 ≤ ‖G u_ξ‖ ^ 2 →
          ‖W‖ ^ 2 ≤ E_W β * normXiSq →
          ‖r_ξ‖ ^ 2 ≤ E_r β * normXiSq →
          ⟪u_ξ, g_ξ⟫ < 4 * normXiSq := by
  obtain ⟨β₀, hβ₀_pos, hlt⟩ :=
    dual_thomson_order2_beats_four hcAF hcg hCr hEW_le hgam_ge hEr_le
  refine ⟨β₀, hβ₀_pos, fun β hβ H K _ _ _ _ G L hDir u_ξ g_ξ r_ξ W normXiSq hXi hPois hDiv hPoinc hW hr => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hgam_pos : 0 < γ_fluct β := lt_of_lt_of_le (mul_pos hcg hβ_pos) (hgam_ge β hβ_pos)
  have hdt := dual_thomson_greenkubo_bound hDir hgam_pos (hEW_nn β hβ_pos) (hEr_nn β hβ_pos)
    hXi.le hPois hDiv hPoinc hW hr
  exact lt_of_le_of_lt hdt (mul_lt_mul_of_pos_right (hlt β hβ) hXi)

theorem dual_thomson_order1_competes_at_one_div_beta
    {c_AF c_g C₁ : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hC₁ : 0 < C₁)
    (hcomp : c_AF < 4 * Real.sqrt (C₁ / c_g)) :
    ∃ β₁ > 0, ∀ β ≥ β₁,
      4 < (Real.sqrt (4 - c_AF / β) + Real.sqrt ((C₁ / β) / (c_g * β))) ^ 2 := by
  set α : ℝ := Real.sqrt (C₁ / c_g)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hC₁ hcg)
  have hgap : 0 < 4 * α - c_AF := sub_pos.mpr hcomp
  let β₁ : ℝ := max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) + 1
  have hβ₁_pos : 0 < β₁ := by
    dsimp only [β₁]
    have : 0 ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨β₁, hβ₁_pos, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁_pos hβ
  have hβ_gt1 : c_AF / 2 < β := by
    have : c_AF / 2 ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) := le_max_left _ _
    dsimp only [β₁] at hβ; linarith
  have hβ_gt2 : α ^ 2 / (4 * α - c_AF) < β := by
    have : α ^ 2 / (4 * α - c_AF) ≤ max (c_AF / 2) (α ^ 2 / (4 * α - c_AF)) := le_max_right _ _
    dsimp only [β₁] at hβ; linarith
  have hsqrt_r : Real.sqrt ((C₁ / β) / (c_g * β)) = α / β := by
    have heq : (C₁ / β) / (c_g * β) = (C₁ / c_g) / β ^ 2 := by
      field_simp [hβ_pos.ne', hcg.ne']
    rw [heq, Real.sqrt_div (div_nonneg hC₁.le hcg.le), Real.sqrt_sq hβ_pos.le]
  rw [hsqrt_r]
  have h4sub_pos : 0 < 4 - c_AF / β := by
    have : c_AF / β < 2 := (div_lt_iff₀ hβ_pos).mpr (by linarith)
    linarith
  have h2sub_lt : 2 - α / β < Real.sqrt (4 - c_AF / β) := by
    by_cases hneg : 2 - α / β < 0
    · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have hmul : α ^ 2 < β * (4 * α - c_AF) := (div_lt_iff₀ hgap).mp hβ_gt2
      have hdiff : (4 - c_AF / β) - (2 - α / β) ^ 2 =
          ((4 * α - c_AF) * β - α ^ 2) / β ^ 2 := by
        field_simp [hβ_pos.ne']; ring
      have hpos : 0 < ((4 * α - c_AF) * β - α ^ 2) / β ^ 2 :=
        div_pos (by nlinarith) (sq_pos_of_pos hβ_pos)
      linarith
  have hsum_gt : 2 < Real.sqrt (4 - c_AF / β) + α / β := by linarith
  nlinarith [Real.sqrt_nonneg (4 - c_AF / β)]

end DualThomsonHierarchy

end YMMassGap.ScaleAnomaly
