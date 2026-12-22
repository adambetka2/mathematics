module

public import MassGap.MiddleWindow.UpperFlow
public import MassGap.MiddleWindow.NonlinearKPSplit
public import MassGap.MultiscalePolymer.MiddleWindowMultiplaquette
public import MassGap.ScaleAnomaly.ContinuumLogTwo
public import MassGap.ScaleAnomaly.KPTorusPurity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Topology Classical RealInnerProductSpace
open Set Filter Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.ContinuumLog2Wiring
open YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
open YMMassGap.Torus YMMassGap.RigidityStep YMMassGap.RotationShear
open Gromov.Quantum.Thermal Gromov.Quantum.ThermalScale

namespace YMMassGap.MiddleBridge

section CompactMiddleWindowTransfer

theorem compact_middle_window_finite_rg_transfer
    {K_mid : ℕ} {C : ℕ → ℝ} {A_step Θ_max C_lo : ℝ}
    (hΘ : 0 ≤ Θ_max)
    (hstep : ∀ j < K_mid, C j ≤ A_step + Θ_max * C (j + 1))
    (hanchor : C K_mid ≤ C_lo) :
    C 0 ≤ A_step * (∑ j ∈ Finset.range K_mid, Θ_max ^ j) + Θ_max ^ K_mid * C_lo := by

  have hind : ∀ m : ℕ, m ≤ K_mid →
      C (K_mid - m) ≤ A_step * (∑ j ∈ Finset.range m, Θ_max ^ j) + Θ_max ^ m * C_lo := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
        pow_zero, one_mul]
      exact hanchor
    | succ r ih =>
      intro hr
      have hidx : K_mid - (r + 1) < K_mid := by omega
      have hnext : K_mid - (r + 1) + 1 = K_mid - r := by omega
      have hs := hstep (K_mid - (r + 1)) hidx
      rw [hnext] at hs
      have hih := ih (by omega)
      have hmul := mul_le_mul_of_nonneg_left hih hΘ
      have hsum : 1 + Θ_max * (∑ j ∈ Finset.range r, Θ_max ^ j) =
          ∑ j ∈ Finset.range (r + 1), Θ_max ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        have hterm : ∀ j : ℕ, Θ_max * Θ_max ^ j = Θ_max ^ (j + 1) := fun j => (pow_succ' Θ_max j).symm
        simp_rw [hterm]
        ring
      have hpow : Θ_max * Θ_max ^ r = Θ_max ^ (r + 1) := (pow_succ' Θ_max r).symm
      calc C (K_mid - (r + 1))
          ≤ A_step + Θ_max * C (K_mid - r) := hs
        _ ≤ A_step + Θ_max * (A_step * (∑ j ∈ Finset.range r, Θ_max ^ j) + Θ_max ^ r * C_lo) := by linarith
        _ = A_step * (1 + Θ_max * (∑ j ∈ Finset.range r, Θ_max ^ j)) + (Θ_max * Θ_max ^ r) * C_lo := by ring
        _ = A_step * (∑ j ∈ Finset.range (r + 1), Θ_max ^ j) + Θ_max ^ (r + 1) * C_lo := by
            rw [hsum, hpow]
  simpa using hind K_mid le_rfl

theorem upper_to_middle_window_two_loop_continuum_gap
    {S : ContinuousOSSystem} {D_os : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D_os a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D_os k)) (osVac (D_os k)) (m k))
    {β_min A_step Θ_max C_lo a₀ : ℝ} {K_mid : ℕ}
    (hβmin : 0 < β_min) (hβmin_le : β_min ≤ 385 / 100)
    (hA_nn : 0 ≤ A_step) (hΘ_nn : 0 ≤ Θ_max) (hClo : 0 < C_lo) (ha₀ : 0 < a₀)
    (K_UV : ℕ → ℕ) (β_seq C γ_fluct E_W E_r : ℕ → ℕ → ℝ)

    (hβ_pos : ∀ k, ∀ j ≤ K_UV k, 0 < β_seq k j)
    (hβ_ge_B : ∀ k, ∀ j < K_UV k, (385 / 100 : ℝ) ≤ β_seq k j)
    (hβ_lo : ∀ k, β_min ≤ β_seq k (K_UV k))
    (hβ_hi : ∀ k, β_seq k (K_UV k) ≤ 385 / 100)
    (h2loop_eq : ∀ k, ∀ j < K_UV k,
      β_seq k (j + 1) =
        β_seq k j - 2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2 -
          (2 * (4 : ℝ) ^ 2 * afBeta1 YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) / β_seq k j)
    (hEW_nn : ∀ k, ∀ j < K_UV k, 0 ≤ E_W k j)
    (hEW_le : ∀ k, ∀ j < K_UV k,
      E_W k j ≤ 4 - (185 / 100 : ℝ) / β_seq k j + (1 / 4 : ℝ) / (β_seq k j) ^ 2)
    (hEr_nn : ∀ k, ∀ j < K_UV k, 0 ≤ E_r k j)
    (hEr_le : ∀ k, ∀ j < K_UV k, E_r k j ≤ (1 : ℝ) / (β_seq k j) ^ 3)
    (hgam_ge : ∀ k, ∀ j < K_UV k, 2 + (142 / 100 : ℝ) * β_seq k j ≤ γ_fluct k j)
    (hDT_step : ∀ k, ∀ j < K_UV k,
      C k j ≤ 1 / γ_fluct k j +
        (Real.sqrt (E_W k j) + Real.sqrt (E_r k j / γ_fluct k j)) ^ 2 * C k (j + 1))
    (hC_nn : ∀ k, ∀ j ≤ K_UV k, 0 ≤ C k j)

    (hMid_step : ∀ k, ∀ r < K_mid, C k (K_UV k + r) ≤ A_step + Θ_max * C k (K_UV k + r + 1))
    (hMid_anchor : ∀ k, C k (K_UV k + K_mid) ≤ C_lo)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune2Loop : ∀ k,
      a k ≤ a₀ * (β_seq k 0 / (385 / 100 : ℝ)) ^ ((51 : ℝ) / 121) *
        Real.exp (-((β_seq k 0 - 385 / 100) / (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by

  set C_UV : ℝ := A_step * (∑ j ∈ Finset.range K_mid, Θ_max ^ j) + Θ_max ^ K_mid * C_lo + 1
  have hCUV_pos : 0 < C_UV := by
    dsimp only [C_UV]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K_mid, Θ_max ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hΘ_nn _
    have h1 : 0 ≤ A_step * ∑ j ∈ Finset.range K_mid, Θ_max ^ j := mul_nonneg hA_nn hsum_nn
    have h2 : 0 ≤ Θ_max ^ K_mid * C_lo := mul_nonneg (pow_nonneg hΘ_nn _) hClo.le
    linarith
  have hanchor_UV : ∀ k, C k (K_UV k) ≤ C_UV := by
    intro k
    have htr := compact_middle_window_finite_rg_transfer
      (K_mid := K_mid) (C := fun r => C k (K_UV k + r)) (A_step := A_step) (Θ_max := Θ_max)
      (C_lo := C_lo) hΘ_nn
      (fun r hr => by simpa only [Nat.add_assoc] using hMid_step k r hr)
      (hMid_anchor k)
    simp only [Nat.add_zero] at htr
    dsimp only [C_UV]; linarith
  exact brillouin_submersion_B385_continuum_gap hScale hTransfer hβmin hβmin_le hCUV_pos ha₀
    K_UV β_seq C γ_fluct E_W E_r hβ_pos hβ_ge_B hβ_lo hβ_hi h2loop_eq hEW_nn hEW_le hEr_nn hEr_le
    hgam_ge hDT_step hC_nn hanchor_UV hC0_pos hTune2Loop hMassExact

theorem middle_window_step_counts_385_to_200 :
    ((385 / 100 : ℝ) - 2 < 8 * (44 * Real.log 2 / (12 * Real.pi ^ 2))) ∧
    ((385 / 100 : ℝ) - 2 < 3 * (65 / 100 : ℝ)) ∧
    ((385 / 100 : ℝ) - (1 / 2 : ℝ) * Real.log (1 + 2 * (385 / 100)) < 278 / 100) ∧
    ((385 / 100 : ℝ) - 40 * (185 / 4000 : ℝ) = 2 ∧
      quarticPullbackDensity (385 / 100) (185 / 4000) 2 = 992 / 100) := by
  rcases su2_cAF_enclosure with ⟨hcAF_lo, _⟩
  refine ⟨?_, by norm_num, partial_wilson_flow_middle_window_drops.1,
    quartic_flow_385_to_200_cert.1, quartic_flow_385_to_200_cert.2.1⟩
  have heq : 8 * (44 * Real.log 2 / (12 * Real.pi ^ 2)) =
      2 * (44 * Real.log 2 / (3 * Real.pi ^ 2)) := by ring
  rw [heq]; linarith

end CompactMiddleWindowTransfer

section CoarseKPToLog2Rigidity

theorem upper_bridge_coarse_kp_fires_log2_rigidity
    {Z : ThermalBridge.Table} (H : Tori Z)
    {Vf₁ Vc₁ Γ₁ Vf₂ Vc₂ Γ₂ : Type*}
    [Fintype Vf₁] [DecidableEq Vf₁] [Fintype Vc₁] [DecidableEq Vc₁] [DecidableEq Γ₁]
    [Fintype Vf₂] [DecidableEq Vf₂] [Fintype Vc₂] [DecidableEq Vc₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset Vf₁} {U₁ Λ₁ : Finset Γ₁} {w_loc₁ w_full₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset Vf₂} {U₂ Λ₂ : Finset Γ₂} {w_loc₂ w_full₂ : Γ₂ → ℂ}
    (proj₁ : Vf₁ → Vc₁) (proj₂ : Vf₂ → Vc₂)
    {c μ₀ ε_nl bulk x_max : ℝ} {s t L_wrap : ℕ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hε : 0 ≤ ε_nl)

    (hM₁ : KPMargin supp₁ U₁ w_loc₁ c μ₀) (hΛ₁ : Λ₁ ⊆ U₁)
    (hfiber₁ : ∀ b : Vc₁, (Finset.univ.filter (fun x : Vf₁ => proj₁ x = b)).card ≤ 16)
    (hscale₁ : ∀ γ ∈ interBlock supp₁ proj₁ Λ₁,
      2 * ((coarseSupp supp₁ proj₁ γ).card : ℝ) ≤ ((supp₁ γ).card : ℝ))
    (hclosed₁ : ∀ γ ∈ U₁, 6 ≤ (supp₁ γ).card)
    (hpert₁ : ∀ γ ∈ U₁, ‖w_full₁ γ‖ ≤ (1 + ε_nl) * ‖w_loc₁ γ‖)
    (hM₂ : KPMargin supp₂ U₂ w_loc₂ c μ₀) (hΛ₂ : Λ₂ ⊆ U₂)
    (hfiber₂ : ∀ b : Vc₂, (Finset.univ.filter (fun x : Vf₂ => proj₂ x = b)).card ≤ 16)
    (hscale₂ : ∀ γ ∈ interBlock supp₂ proj₂ Λ₂,
      2 * ((coarseSupp supp₂ proj₂ γ).card : ℝ) ≤ ((supp₂ γ).card : ℝ))
    (hclosed₂ : ∀ γ ∈ U₂, 6 ≤ (supp₂ γ).card)
    (hpert₂ : ∀ γ ∈ U₂, ‖w_full₂ γ‖ ≤ (1 + ε_nl) * ‖w_loc₂ γ‖)
    (hthresh : c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀)

    (hZ₁ : Z (2 * s * t) (2 * s * t) (2 * s * t) t =
      bulk + (kpLog (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁)
        (interBlock supp₁ proj₁ Λ₁)).re)
    (hZ₂ : Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
      2 * bulk + (kpLog (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂)
        (interBlock supp₂ proj₂ Λ₂)).re)
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset Vc₁).powerset.filter (fun A => A.card < L_wrap),
        kpCluster (coarseSupp supp₁ proj₁)
          (scaleW (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁) ζ)
          (interBlock supp₁ proj₁ Λ₁) A =
      ∑ A ∈ (Finset.univ : Finset Vc₂).powerset.filter (fun A => A.card < L_wrap),
        kpCluster (coarseSupp supp₂ proj₂)
          (scaleW (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂) ζ)
          (interBlock supp₂ proj₂ Λ₂) A)
    (hsmall : (2 * (Fintype.card Vc₁ : ℝ) + (Fintype.card Vc₂ : ℝ)) * c *
        Real.exp (-((μ₀ - Real.log (1 + ε_nl) / 6) * (L_wrap : ℝ))) ≤ x_max) :
    RigidityStep.Test Z (14 * s ^ 2 * t) ∧
    ThermalBridge.pressure Z (3 * (14 * s ^ 2 * t)) ≤ 1 / 2000 := by
  have hMc₁ := one_scale_4d_multiplaquette_middle_window_kp proj₁ hε hM₁ hΛ₁ hfiber₁ hscale₁
    hclosed₁ hpert₁ hthresh
  have hMc₂ := one_scale_4d_multiplaquette_middle_window_kp proj₂ hε hM₂ hΛ₂ hfiber₂ hscale₂
    hclosed₂ hpert₂ hthresh
  have hkp_dec := kp_defect_exp_decay hMc₁ hMc₂ Finset.Subset.rfl Finset.Subset.rfl
    (α := (2 : ℂ)) (β := (1 : ℂ)) (L := L_wrap)
    (by simpa only [one_mul] using hmatch)
  have hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
      Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max := by
    have hdiff : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
        ((2 : ℂ) * kpLog (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁)
          (interBlock supp₁ proj₁ Λ₁) -
        (1 : ℂ) * kpLog (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂)
          (interBlock supp₂ proj₂ Λ₂)).re := by
      rw [hZ₁, hZ₂]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, one_mul]
      ring
    rw [hdiff]
    calc ((2 : ℂ) * kpLog (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁)
            (interBlock supp₁ proj₁ Λ₁) -
          (1 : ℂ) * kpLog (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂)
            (interBlock supp₂ proj₂ Λ₂)).re
        ≤ ‖(2 : ℂ) * kpLog (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁)
            (interBlock supp₁ proj₁ Λ₁) -
          (1 : ℂ) * kpLog (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂)
            (interBlock supp₂ proj₂ Λ₂)‖ := Complex.re_le_norm _
      _ ≤ (‖(2 : ℂ)‖ * (Fintype.card Vc₁ : ℝ) + ‖(1 : ℂ)‖ * (Fintype.card Vc₂ : ℝ)) * c *
            Real.exp (-((μ₀ - Real.log (1 + ε_nl) / 6) * (L_wrap : ℝ))) := hkp_dec
      _ = (2 * (Fintype.card Vc₁ : ℝ) + (Fintype.card Vc₂ : ℝ)) * c *
            Real.exp (-((μ₀ - Real.log (1 + ε_nl) / 6) * (L_wrap : ℝ))) := by
          simp only [Complex.norm_ofNat, norm_one, one_mul]
      _ ≤ x_max := hsmall
  exact defect_and_pressure_of_log2_threshold_explicit H hs ht hx_pos hx_lt hcontract hPsi

end CoarseKPToLog2Rigidity

section Gate1AndMaster

theorem upper_bridge_u1_separation :
    (∀ (U : SU2) (θ : ℝ),
      4 * s3Lap (fun V => 1 - SU2.normTrace V) U = 12 * SU2.normTrace U ∧
      4 * deriv (deriv (fun x => 1 - Real.cos x)) θ = 4 * Real.cos θ) ∧
    (∀ (U : SU2) (θ : ℝ),
      4 * s3Lap (fun V => (1 - SU2.normTrace V) ^ 2) U =
        40 * (1 - SU2.normTrace U) - 32 * (1 - SU2.normTrace U) ^ 2 ∧
      4 * deriv (deriv (fun x => (1 - Real.cos x) ^ 2)) θ =
        24 * (1 - Real.cos θ) - 16 * (1 - Real.cos θ) ^ 2) ∧
    (∀ β : ℝ, 0 < β →
      (1 / 6 : ℝ) * Real.log (1 + 6 * β) < (1 / 2 : ℝ) * Real.log (1 + 2 * β)) ∧
    (∀ (s : ℝ) {x : ℝ}, x ∈ Ioo (-1 : ℝ) 1 →
      Real.sqrt (1 - mobiusMap s x ^ 2) * (mobiusDenom s x)⁻¹ ^ 2 =
        Real.sqrt (1 - x ^ 2) * (mobiusDenom s x)⁻¹ ^ 3 ∧
      (mobiusDenom s x)⁻¹ ^ 2 / Real.sqrt (1 - mobiusMap s x ^ 2) =
        (1 / Real.sqrt (1 - x ^ 2)) * (mobiusDenom s x)⁻¹) ∧
    (∀ {β E_W E_r γ : ℝ}, 0 < β → 4 ≤ E_W → 0 ≤ E_r → 0 < γ →
      4 ≤ (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ∧
      ¬ ((Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤
          4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β)) := by
  refine ⟨fun U θ => ⟨(s3_laplacian_normTrace_exact U θ).2.1, (s3_laplacian_normTrace_exact U θ).2.2.2⟩,
    fun U θ => ⟨(s3_quartic_defect_laplacian_exact U θ).2.1, (s3_quartic_defect_laplacian_exact U θ).2.2.2⟩,
    wilson_flow_linearized_uv_dichotomy.2.2,
    fun s x hx => ⟨(s3_mobius_exact_jacobian s).2.2.2.1 x ⟨hx.1.le, hx.2.le⟩,
      (s3_mobius_exact_jacobian s).2.2.2.2 x hx⟩,
    fun {β E_W E_r γ} hβ hEW hEr hγ => ?_⟩
  have hge4 : 4 ≤ (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 := by
    have h2 : (2 : ℝ) ≤ Real.sqrt E_W := by
      have := Real.sqrt_le_sqrt hEW
      rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    have hnn : 0 ≤ Real.sqrt (E_r / γ) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨hge4, fun hle => ?_⟩
  have hcAF : 0 < (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  linarith

theorem middle_bridge_upper :

    ((385 / 100 : ℝ) - 40 * (185 / 4000 : ℝ) = 2 ∧
      quarticPullbackDensity (385 / 100) (185 / 4000) 2 = 992 / 100 ∧
      2 * (385 / 100 : ℝ) < quarticPullbackDensity (385 / 100) (185 / 4000) 2) ∧

    ((∀ β : ℝ, 0 < β → muEffSU2 β (β / 12) 12 < 0) ∧
      (∀ {β T lam : ℝ}, 0 < β → 0 ≤ T → T ≤ Real.log (1 + 2 * β) / 24 →
        0 ≤ lam → lam ≤ 12 → 0 ≤ muEffSU2 β T lam) ∧
      (385 / 100 : ℝ) - (1 / 2 : ℝ) * Real.log (1 + 2 * (385 / 100)) < 278 / 100) ∧

    ((∀ (s : ℝ) {f : ℝ → ℝ}, Continuous f →
        (2 / Real.pi) *
          ∫ x in (-1 : ℝ)..1,
            f (mobiusMap s x) * (mobiusDenom s x)⁻¹ ^ 3 * Real.sqrt (1 - x ^ 2) =
        ∫ g : SU2, f (SU2.normTrace g) ∂su2Haar) ∧
      (∀ {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
          (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4}, μ ≠ ν →
        color8Link4 (x, μ) ≠ color8Link4 (stepSite4 x μ, ν) ∧
        color8Link4 (x, μ) ≠ color8Link4 (stepSite4 x ν, μ) ∧
        color8Link4 (x, μ) ≠ color8Link4 (x, ν))) ∧

    ((∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
        su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ) ≤ 708) ∧
      (∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
        Real.exp (-β * (7 / 4)) *
          (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 85 / 100 ∧
        Real.exp (-β * 2) *
          (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 3) ∧
      (∀ {β c_eff : ℝ}, (8 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
        Real.exp (-β * 1) *
          (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 4)) ∧

    (((385 / 100 : ℝ) - 2 < 8 * (44 * Real.log 2 / (12 * Real.pi ^ 2)) ∧
      (385 / 100 : ℝ) - 2 < 3 * (65 / 100 : ℝ)) ∧
      (∀ β : ℝ, 0 < β → (1 / 6 : ℝ) * Real.log (1 + 6 * β) < (1 / 2 : ℝ) * Real.log (1 + 2 * β)) ∧
      (∀ {β E_W E_r γ : ℝ}, 0 < β → 4 ≤ E_W → 0 ≤ E_r → 0 < γ →
        ¬ ((Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤
            4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β))) := by
  refine ⟨⟨quartic_flow_385_to_200_cert.1, quartic_flow_385_to_200_cert.2.1,
      quartic_flow_385_to_200_cert.2.2.1⟩,
    ⟨wilson_flow_linearized_uv_dichotomy.1, wilson_flow_linearized_uv_dichotomy.2.1,
      partial_wilson_flow_middle_window_drops.1⟩,
    ⟨fun s _ hf => s3_mobius_preserves_weyl_haar s hf,
      fun {_ _} _ _ x {_ _} hμν => let h := checkerboard_8color_plaquette_disjoint x hμν; ⟨h.1, h.2.1, h.2.2.1⟩⟩,
    ⟨zero_blowup_3link_peierls_cert.1, zero_blowup_3link_peierls_cert.2.1,
      zero_blowup_3link_peierls_cert.2.2.2.2⟩,
    ⟨⟨middle_window_step_counts_385_to_200.1, middle_window_step_counts_385_to_200.2.1⟩,
      upper_bridge_u1_separation.2.2.1,
      fun hβ hEW hEr hγ => (upper_bridge_u1_separation.2.2.2.2 hβ hEW hEr hγ).2⟩⟩

end Gate1AndMaster

end YMMassGap.MiddleBridge
