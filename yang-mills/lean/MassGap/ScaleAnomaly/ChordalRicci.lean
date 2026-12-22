module

public import MassGap.ScaleAnomaly.WeitzenbockDeTurck

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section ChordalS3Reflection

def chordalS3 (r : ℝ) : ℝ := 2 * Real.sin (r / 2)

theorem s3_chordal_reflection_eigenfunction_exact :
    (∀ r : ℝ,
      HasDerivAt chordalS3 (Real.cos (r / 2)) r ∧
      HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-(1 / 2) * Real.sin (r / 2)) r) ∧
    (∀ r : ℝ, 0 < r → r < Real.pi →
      4 * (-(1 / 2) * Real.sin (r / 2)) - 4 * Real.tan (r / 2) * Real.cos (r / 2) =
        -(3 * chordalS3 r) ∧
      4 * (-(1 / 2) * Real.sin (r / 2)) = -(1 * chordalS3 r)) ∧
    (∀ β : ℝ, (0 < 3 - 24 * β) ↔ β < 1 / 8) ∧
    (∀ β : ℝ, (0 < 3 - 20 * β) ↔ β < 3 / 20) := by
  refine ⟨?_, ?_, fun β => by constructor <;> intro h <;> linarith,
    fun β => by constructor <;> intro h <;> linarith⟩
  · intro r
    have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const (2 : ℝ)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (r / 2) * (1 / 2)) r :=
      hhalf.sin
    have h1 : HasDerivAt chordalS3 (Real.cos (r / 2)) r := by
      unfold chordalS3
      convert hsin.const_mul 2 using 1
      ring
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (r / 2) * (1 / 2)) r :=
      hhalf.cos
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-(1 / 2) * Real.sin (r / 2)) r := by
      convert hcos using 1
      ring
    exact ⟨h1, h2⟩
  · intro r hr0 hrpi
    have hc_pos : 0 < Real.cos (r / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc_ne : Real.cos (r / 2) ≠ 0 := hc_pos.ne'
    unfold chordalS3
    refine ⟨?_, by ring⟩
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc_ne]
    ring

end ChordalS3Reflection

section RicciCommutatorThetaDrop

def thetaBEk0 (β lam ric m_comm : ℝ) : ℝ :=
  4 / (1 + 4 * (ric + β * m_comm) / (lam * β)) ^ 2

theorem su2_ricci_pushes_theta_strictly_below_four
    {β lam ric m_comm : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hric : 0 < ric) (hm : 0 ≤ m_comm) :
    thetaBEk0 β lam 0 0 = 4 ∧
    0 < thetaBEk0 β lam ric m_comm ∧
    thetaBEk0 β lam ric m_comm < 4 ∧
    (2 - Real.sqrt (thetaBEk0 β lam ric m_comm) =
      (8 * (ric + β * m_comm)) / (lam * β + 4 * (ric + β * m_comm))) ∧
    (0 < m_comm → thetaBEk0 β lam ric m_comm < thetaBEk0 β lam ric 0) := by
  have hden_gt1 : 1 < 1 + 4 * (ric + β * m_comm) / (lam * β) := by
    have hpos : 0 < 4 * (ric + β * m_comm) / (lam * β) := by positivity
    linarith
  have hden_pos : 0 < 1 + 4 * (ric + β * m_comm) / (lam * β) := by linarith
  have hsq_gt1 : 1 < (1 + 4 * (ric + β * m_comm) / (lam * β)) ^ 2 := by nlinarith
  have hpos_th : 0 < thetaBEk0 β lam ric m_comm := by
    unfold thetaBEk0; positivity
  have hlt4 : thetaBEk0 β lam ric m_comm < 4 := by
    unfold thetaBEk0
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsqrt : Real.sqrt (thetaBEk0 β lam ric m_comm) =
      2 / (1 + 4 * (ric + β * m_comm) / (lam * β)) := by
    unfold thetaBEk0
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hden_pos.le]
  have hmargin : 2 - Real.sqrt (thetaBEk0 β lam ric m_comm) =
      (8 * (ric + β * m_comm)) / (lam * β + 4 * (ric + β * m_comm)) := by
    rw [hsqrt]
    have hden2 : lam * β + 4 * (ric + β * m_comm) ≠ 0 := by positivity
    field_simp [hlam.ne', hβ.ne', hden_pos.ne', hden2]
    ring
  refine ⟨by unfold thetaBEk0; norm_num, hpos_th, hlt4, hmargin, fun hmpos => ?_⟩
  unfold thetaBEk0
  have hd0_pos : 0 < 1 + 4 * (ric + β * 0) / (lam * β) := by positivity
  have hd_lt : 1 + 4 * (ric + β * 0) / (lam * β) < 1 + 4 * (ric + β * m_comm) / (lam * β) := by
    have : 4 * (ric + β * 0) < 4 * (ric + β * m_comm) := by nlinarith
    have := div_lt_div_of_pos_right this (mul_pos hlam hβ)
    linarith
  have hsq_lt : (1 + 4 * (ric + β * 0) / (lam * β)) ^ 2 <
      (1 + 4 * (ric + β * m_comm) / (lam * β)) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) hsq_lt

end RicciCommutatorThetaDrop

section NonGaussianCoarseGrad

end NonGaussianCoarseGrad

section SummableThetaErrorContinuum

theorem multiscale_summable_theta_error_recursion
    {C γ_fluct d : ℕ → ℝ} {γ_min C_UV M_θ : ℝ}
    (hγ : 0 < γ_min) (hCUV : 0 ≤ C_UV) (hd_nn : ∀ j, 0 ≤ d j) (K : ℕ)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + (4 * (1 + d j)) * C (j + 1))
    (hfloor : ∀ j < K, γ_min ≤ γ_fluct j)
    (hanchor : C K ≤ C_UV)
    (hsum : ∑ j ∈ Finset.range K, d j ≤ M_θ) :
    C 0 ≤ Real.exp M_θ * (4 : ℝ) ^ K * (C_UV + 1 / (3 * γ_min)) := by

  have h1pd_ge1 : ∀ j, 1 ≤ 1 + d j := fun j => by linarith [hd_nn j]
  have hprod_ge1 : ∀ S : Finset ℕ, 1 ≤ ∏ j ∈ S, (1 + d j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ 1 + d a := h1pd_ge1 a
      nlinarith
  have h_ind : ∀ m ≤ K,
      C (K - m) ≤ (∏ j ∈ Finset.Ico (K - m) K, (1 + d j)) *
        ((4 : ℝ) ^ m * C_UV + ((4 : ℝ) ^ m - 1) / (3 * γ_min)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul, pow_zero, sub_self,
        zero_div, add_zero]
      exact hanchor
    | succ m ih =>
      have hm_lt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      have hprev := ih (by omega)
      have hs := hstep (K - (m + 1)) hm_lt
      rw [hsucc] at hs
      have hfl : 1 / γ_fluct (K - (m + 1)) ≤ 1 / γ_min :=
        one_div_le_one_div_of_le hγ (hfloor (K - (m + 1)) hm_lt)
      set P_tail : ℝ := ∏ j ∈ Finset.Ico (K - m) K, (1 + d j)
      have hP_ge1 : 1 ≤ P_tail := hprod_ge1 _
      have hP_next : ∏ j ∈ Finset.Ico (K - (m + 1)) K, (1 + d j) =
          (1 + d (K - (m + 1))) * P_tail := by
        have hIco : Finset.Ico (K - (m + 1)) K = insert (K - (m + 1)) (Finset.Ico (K - m) K) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : K - (m + 1) ∉ Finset.Ico (K - m) K := by
          simp only [Finset.mem_Ico]; omega
        rw [hIco, Finset.prod_insert hnotmem]
      have hPnext_ge1 : 1 ≤ (1 + d (K - (m + 1))) * P_tail := by
        have h1 : 1 ≤ 1 + d (K - (m + 1)) := h1pd_ge1 _
        nlinarith
      have hfl_P : 1 / γ_min ≤ ((1 + d (K - (m + 1))) * P_tail) * (1 / γ_min) := by
        have hinv_pos : 0 < 1 / γ_min := one_div_pos.mpr hγ
        nlinarith
      have h4_nonneg : 0 ≤ 4 * (1 + d (K - (m + 1))) := by
        have := h1pd_ge1 (K - (m + 1)); positivity
      rw [hP_next]
      calc C (K - (m + 1))
          ≤ 1 / γ_fluct (K - (m + 1)) + (4 * (1 + d (K - (m + 1)))) * C (K - m) := hs
        _ ≤ 1 / γ_min + (4 * (1 + d (K - (m + 1)))) *
            (P_tail * ((4 : ℝ) ^ m * C_UV + ((4 : ℝ) ^ m - 1) / (3 * γ_min))) :=
            add_le_add hfl (mul_le_mul_of_nonneg_left hprev h4_nonneg)
        _ ≤ ((1 + d (K - (m + 1))) * P_tail) * (1 / γ_min) +
            ((1 + d (K - (m + 1))) * P_tail) *
              (4 * ((4 : ℝ) ^ m * C_UV + ((4 : ℝ) ^ m - 1) / (3 * γ_min))) := by
            have hre : (4 * (1 + d (K - (m + 1)))) *
                (P_tail * ((4 : ℝ) ^ m * C_UV + ((4 : ℝ) ^ m - 1) / (3 * γ_min))) =
                ((1 + d (K - (m + 1))) * P_tail) *
                  (4 * ((4 : ℝ) ^ m * C_UV + ((4 : ℝ) ^ m - 1) / (3 * γ_min))) := by ring
            linarith
        _ = ((1 + d (K - (m + 1))) * P_tail) *
            ((4 : ℝ) ^ (m + 1) * C_UV + ((4 : ℝ) ^ (m + 1) - 1) / (3 * γ_min)) := by
            rw [pow_succ']
            field_simp [hγ.ne']
            ring
  have h0 := h_ind K (le_refl K)
  rw [Nat.sub_self, Nat.Ico_zero_eq_range] at h0

  have hprod_le_exp : (∏ j ∈ Finset.range K, (1 + d j)) ≤ Real.exp M_θ := by
    have hprod_le : ∀ S : Finset ℕ, (∏ j ∈ S, (1 + d j)) ≤ ∏ j ∈ S, Real.exp (d j) := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha1 : 0 ≤ 1 + d a := by linarith [hd_nn a]
        have ha2 : 1 + d a ≤ Real.exp (d a) := by linarith [Real.add_one_le_exp (d a)]
        have hs0 : 0 ≤ ∏ j ∈ s, (1 + d j) := by linarith [hprod_ge1 s]
        exact mul_le_mul ha2 ih hs0 (Real.exp_pos _).le
    calc (∏ j ∈ Finset.range K, (1 + d j))
        ≤ ∏ j ∈ Finset.range K, Real.exp (d j) := hprod_le (Finset.range K)
      _ = Real.exp (∑ j ∈ Finset.range K, d j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp M_θ := Real.exp_le_exp.mpr hsum
  have hbrack_le : (4 : ℝ) ^ K * C_UV + ((4 : ℝ) ^ K - 1) / (3 * γ_min) ≤
      (4 : ℝ) ^ K * (C_UV + 1 / (3 * γ_min)) := by
    have hsub : ((4 : ℝ) ^ K - 1) / (3 * γ_min) ≤ (4 : ℝ) ^ K / (3 * γ_min) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc (4 : ℝ) ^ K * C_UV + ((4 : ℝ) ^ K - 1) / (3 * γ_min)
        ≤ (4 : ℝ) ^ K * C_UV + (4 : ℝ) ^ K / (3 * γ_min) := by linarith
      _ = (4 : ℝ) ^ K * (C_UV + 1 / (3 * γ_min)) := by ring
  have hbrack_nn : 0 ≤ (4 : ℝ) ^ K * C_UV + ((4 : ℝ) ^ K - 1) / (3 * γ_min) := by
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have : 0 ≤ ((4 : ℝ) ^ K - 1) / (3 * γ_min) := div_nonneg (by linarith) (by positivity)
    positivity
  calc C 0
      ≤ (∏ j ∈ Finset.range K, (1 + d j)) *
          ((4 : ℝ) ^ K * C_UV + ((4 : ℝ) ^ K - 1) / (3 * γ_min)) := h0
    _ ≤ Real.exp M_θ * ((4 : ℝ) ^ K * C_UV + ((4 : ℝ) ^ K - 1) / (3 * γ_min)) :=
        mul_le_mul_of_nonneg_right hprod_le_exp hbrack_nn
    _ ≤ Real.exp M_θ * ((4 : ℝ) ^ K * (C_UV + 1 / (3 * γ_min))) :=
        mul_le_mul_of_nonneg_left hbrack_le (Real.exp_pos _).le
    _ = Real.exp M_θ * (4 : ℝ) ^ K * (C_UV + 1 / (3 * γ_min)) := by ring

end SummableThetaErrorContinuum

end YMMassGap.ScaleAnomaly
