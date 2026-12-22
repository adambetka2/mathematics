module

public import MassGap.ScaleAnomaly.ChordalRicci

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section QuantumGreenKuboExact

theorem quantum_greenkubo_coarse_dirichlet_exact
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ : H} (hPois : L u_ξ = g_ξ) :
    ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ ∧
    (∀ f : H, ⟪f, g_ξ⟫ ^ 2 ≤ ‖G f‖ ^ 2 * ⟪u_ξ, g_ξ⟫) ∧
    ⟪u_ξ, g_ξ⟫ ^ 2 = ‖G u_ξ‖ ^ 2 * ⟪u_ξ, g_ξ⟫ := by
  have hGK : ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ := by
    rw [← hPois, hDir u_ξ u_ξ, real_inner_self_eq_norm_sq]
  refine ⟨hGK, fun f => ?_, by rw [hGK]; ring⟩
  have hibp : ⟪f, g_ξ⟫ = ⟪G f, G u_ξ⟫ := by
    rw [← hPois, hDir f u_ξ]
  rw [hibp, ← hGK]
  have hcs : |⟪G f, G u_ξ⟫| ≤ ‖G f‖ * ‖G u_ξ‖ := abs_real_inner_le_norm (G f) (G u_ξ)
  have hnn : 0 ≤ ‖G f‖ * ‖G u_ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ⟪G f, G u_ξ⟫ ^ 2 = |⟪G f, G u_ξ⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖G f‖ * ‖G u_ξ‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hnn]; exact hcs)
    _ = ‖G f‖ ^ 2 * ‖G u_ξ‖ ^ 2 := by ring

end QuantumGreenKuboExact

section AFCouplingRescaling

theorem af_coupling_rescaling_theta_strictly_below_four :
    (∀ {β_f β_c : ℝ}, 0 < β_c → β_c < β_f →
      4 * (β_c / β_f) < 4 ∧
      4 * (β_c / β_f) = 4 * (1 - (β_f - β_c) / β_f)) ∧
    (∀ {β : ℝ}, 0 < β → 4 * (β / β) = 4) ∧
    (∀ (K : ℕ) (β_seq : ℕ → ℝ), (∀ j ≤ K, 0 < β_seq j) →
      ∏ j ∈ Finset.range K, (4 * (β_seq (j + 1) / β_seq j)) =
        (4 : ℝ) ^ K * (β_seq K / β_seq 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β_f β_c hbc hlt
    have hbf : 0 < β_f := lt_trans hbc hlt
    refine ⟨?_, ?_⟩
    · have h1 : β_c / β_f < 1 := (div_lt_one hbf).mpr hlt
      linarith
    · field_simp [hbf.ne']
      ring
  · intro β hβ
    field_simp [hβ.ne']
  · intro K β_seq hpos
    induction K with
    | zero =>
      have h0 : β_seq 0 ≠ 0 := (hpos 0 (le_refl 0)).ne'
      simp [div_self h0]
    | succ K ih =>
      rw [Finset.prod_range_succ, ih (fun j hj => hpos j (Nat.le_succ_of_le hj)), pow_succ]
      have h0 : β_seq 0 ≠ 0 := (hpos 0 (Nat.zero_le _)).ne'
      have hK : β_seq K ≠ 0 := (hpos K (Nat.le_succ K)).ne'
      field_simp [h0, hK]

end AFCouplingRescaling

section CouplingWeightedMultiscaleBridge

theorem af_weighted_poincare_recursion
    {C γ_fluct β_seq : ℕ → ℝ} {c₀ C_UV : ℝ}
    (hc₀ : 0 < c₀) (K : ℕ)
    (hβ_pos : ∀ j ≤ K, 0 < β_seq j)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j)) * C (j + 1))
    (hlin : ∀ j < K, c₀ * β_seq j ≤ γ_fluct j)
    (hanchor : C K ≤ C_UV) :
    β_seq 0 * C 0 ≤ (4 : ℝ) ^ K * (β_seq K * C_UV + 1 / (3 * c₀)) := by
  let C_phys : ℕ → ℝ := fun j => β_seq j * C j
  let γ_phys : ℕ → ℝ := fun j => γ_fluct j / β_seq j
  have hstep_p : ∀ j < K, C_phys j ≤ 1 / γ_phys j + 4 * C_phys (j + 1) := by
    intro j hj
    have hβj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    have hs := mul_le_mul_of_nonneg_left (hstep j hj) hβj.le
    dsimp only [C_phys, γ_phys]
    have h1 : β_seq j * (1 / γ_fluct j + 4 * (β_seq (j + 1) / β_seq j) * C (j + 1)) =
        1 / (γ_fluct j / β_seq j) + 4 * (β_seq (j + 1) * C (j + 1)) := by
      have hγpos : 0 < γ_fluct j := lt_of_lt_of_le (mul_pos hc₀ hβj) (hlin j hj)
      field_simp [hβj.ne', hγpos.ne']
    linarith
  have hfloor_p : ∀ j < K, c₀ ≤ γ_phys j := by
    intro j hj
    have hβj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    dsimp only [γ_phys]
    rw [le_div_iff₀ hβj]
    exact hlin j hj
  have hanc_p : C_phys K ≤ β_seq K * C_UV :=
    mul_le_mul_of_nonneg_left hanchor (hβ_pos K (le_refl K)).le
  have hrec := multiscale_poincare_inv_gap_recursion (C := C_phys) (γ_fluct := γ_phys)
    (θ := 4) (by norm_num) hc₀ K hstep_p hfloor_p hanc_p
  simpa [C_phys, show (4 : ℝ) - 1 = 3 by norm_num] using hrec

theorem quantum_greenkubo_af_weighted_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV c₀ C_UV a₀ : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hc₀ : 0 < c₀) (hCUV : 0 < C_UV) (ha₀ : 0 < a₀)
    (K : ℕ → ℕ) (β_seq C γ_fluct : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hK_le : ∀ k, (K k : ℝ) ≤ (β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1))
    (hlin : ∀ k, ∀ j < K k, c₀ * β_seq k j ≤ γ_fluct k j)
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    let c_eff : ℝ := 1 / (4 * (β_UV * C_UV + 1 / (3 * c₀)))
    0 < Real.sqrt c_eff / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt c_eff / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  dsimp only
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope
    have hca : (0 : ℝ) < g.ca := g.positive
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M_eff : ℝ := β_UV * C_UV + 1 / (3 * c₀)
  have hMeff_pos : 0 < M_eff := by positivity
  set c_eff : ℝ := 1 / (4 * M_eff)
  have hceff_pos : 0 < c_eff := by positivity
  have hΔ_pos : 0 < Real.sqrt c_eff / a₀ := div_pos (Real.sqrt_pos.mpr hceff_pos) ha₀
  have hBound : ∀ k, (Real.sqrt c_eff / a₀) * a k ≤ m k := by
    intro k
    have hrec0 := af_weighted_poincare_recursion hc₀ (K k) (hβ_pos k) (hstep k) (hlin k) (hanchor k)
    have hrec : β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := by
      have h1 : β_seq k (K k) * C_UV + 1 / (3 * c₀) ≤ M_eff := by
        dsimp only [M_eff]
        have := mul_le_mul_of_nonneg_right (hβ_end k) hCUV.le
        linarith
      exact hrec0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h4K : (4 : ℝ) ^ (K k) ≤ 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      have h4eq : (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hexp_le : ((K k) : ℝ) * (2 * Real.log 2) ≤
          2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
        have hmul := mul_le_mul_of_nonneg_right (hK_le k) (by positivity : 0 ≤ 2 * Real.log 2)
        have hsimp : ((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1) * (2 * Real.log 2) =
            2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
          field_simp [hκ.ne', hb₀.ne', hlog2.ne']
          ring
        linarith
      have h4e : Real.exp (2 * Real.log 2) = 4 := by
        rw [show 2 * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by norm_num)]
        norm_num
      calc (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := h4eq
        _ ≤ Real.exp (2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (2 * Real.log 2) * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_add _ _
        _ = 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by rw [h4e]
    have hBC_le : β_seq k 0 * C k 0 ≤ 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      calc β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := hrec
        _ ≤ (4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) * M_eff :=
            mul_le_mul_of_nonneg_right h4K hMeff_pos.le
        _ = 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by ring
    have hBC_pos : 0 < β_seq k 0 * C k 0 := mul_pos (hβ_pos k 0 (Nat.zero_le _)) (hC0_pos k)
    have hinv_le : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) ≤
        1 / (β_seq k 0 * C k 0) := by
      have h1 := one_div_le_one_div_of_le hBC_pos hBC_le
      have hlhs : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          1 / (4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) := by
        change 1 / (4 * M_eff) * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) = _
        rw [Real.exp_neg]
        field_simp [hMeff_pos.ne', (Real.exp_pos _).ne']
      rwa [hlhs]
    have hsqrt_le : Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) ≤
        Real.sqrt (1 / (β_seq k 0 * C k 0)) := by
      have hexp_sq : Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          (Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt (c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        rw [Real.sqrt_mul hceff_pos.le, hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hinv_le
    have ha_mul : (Real.sqrt c_eff / a₀) * a k ≤
        Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
      have h1 := mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      have h2 : (Real.sqrt c_eff / a₀) * (a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        field_simp [ha₀.ne']
      linarith
    exact (ha_mul.trans hsqrt_le).trans (hMassExact k)
  have hCont := Survival.of_frequent hScale hTransfer hΔ_pos (Frequently.of_forall hBound)
  refine ⟨hΔ_pos, hCont, fun S₀ hvac horth => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hCont S₀ hvac horth
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

end CouplingWeightedMultiscaleBridge

end YMMassGap.ScaleAnomaly
