module

public import MassGap.MultiscalePolymer.BlockingRoutes
public import MassGap.ScaleAnomaly.DynamicalCheck

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical BigOperators
open MeasureTheory Set Real Topology Filter Metric Finset
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.ScaleAnomaly

namespace YMMassGap.MultiscalePolymer

section ClosedSurfaceKP

variable {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc]

theorem one_scale_4d_closed_surface_kp
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (proj : Vf → Vc)
    (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed : ∀ γ ∈ interBlock supp proj Λ, 6 ≤ (supp γ).card)
    (hthresh : c + Real.log 16 / 3 ≤ μ) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hmargin : (c + μ) / 2 ≤ μ := by linarith
  have hcontract : (16 : ℝ) * (Real.exp c - 1) *
      Real.exp (-((μ - (c + μ) / 2) * (6 : ℕ))) ≤ Real.exp c - 1 := by
    have hexp_nn : 0 ≤ Real.exp c - 1 := by linarith [Real.one_le_exp hM.1]
    have hpow : -((μ - (c + μ) / 2) * ((6 : ℕ) : ℝ)) = -(3 * (μ - c)) := by push_cast; ring
    rw [hpow]
    have hle : Real.exp (-(3 * (μ - c))) ≤ (16 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h16 : (16 : ℝ) * Real.exp (-(3 * (μ - c))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)
      linarith [show (16 : ℝ) * (16 : ℝ)⁻¹ = 1 by norm_num]
    calc (16 : ℝ) * (Real.exp c - 1) * Real.exp (-(3 * (μ - c)))
        = (Real.exp c - 1) * ((16 : ℝ) * Real.exp (-(3 * (μ - c)))) := by ring
      _ ≤ (Real.exp c - 1) * 1 := mul_le_mul_of_nonneg_left h16 hexp_nn
      _ = Real.exp c - 1 := mul_one _
  exact one_scale_kp_contraction proj hM hΛ hfiber (by norm_num) hscale hclosed hM.1 hM.2.1
    hmargin hcontract

theorem one_scale_4d_area_scaling_surface_kp
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (proj : Vf → Vc)
    (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 4 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hclosed : ∀ γ ∈ interBlock supp proj Λ, 6 ≤ (supp γ).card)
    (hthresh : c / 3 + (2 / 9) * Real.log 16 ≤ μ) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hmargin : (c + μ) / 4 ≤ μ := by linarith
  have hcontract : (16 : ℝ) * (Real.exp c - 1) *
      Real.exp (-((μ - (c + μ) / 4) * (6 : ℕ))) ≤ Real.exp c - 1 := by
    have hexp_nn : 0 ≤ Real.exp c - 1 := by linarith [Real.one_le_exp hM.1]
    have hpow : -((μ - (c + μ) / 4) * ((6 : ℕ) : ℝ)) = -((9 / 2) * μ - (3 / 2) * c) := by
      push_cast; ring
    rw [hpow]
    have hle : Real.exp (-((9 / 2) * μ - (3 / 2) * c)) ≤ (16 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h16 : (16 : ℝ) * Real.exp (-((9 / 2) * μ - (3 / 2) * c)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)
      linarith [show (16 : ℝ) * (16 : ℝ)⁻¹ = 1 by norm_num]
    calc (16 : ℝ) * (Real.exp c - 1) * Real.exp (-((9 / 2) * μ - (3 / 2) * c))
        = (Real.exp c - 1) * ((16 : ℝ) * Real.exp (-((9 / 2) * μ - (3 / 2) * c))) := by ring
      _ ≤ (Real.exp c - 1) * 1 := mul_le_mul_of_nonneg_left h16 hexp_nn
      _ = Real.exp c - 1 := mul_one _
  exact one_scale_kp_contraction proj hM hΛ hfiber (by norm_num) hscale hclosed hM.1 hM.2.1
    hmargin hcontract

theorem closed_surface_threshold_strictly_sharper :
    (2 / 9 : ℝ) * Real.log 16 < Real.log 16 / 3 ∧
    Real.log 16 / 3 < 1 ∧
    1 < Real.log 16 := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h16]
  refine ⟨by linarith, by linarith, by linarith⟩

end ClosedSurfaceKP

section CenterTwistBlocking

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem exact_blocking_preserves_twist_ratio
    {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g) (hK_inv : ∀ g, K g⁻¹ = K g)
    {C : (E_fine → G) → (E_coarse → G)} (hC_cont : Continuous C)
    {F_plus F_minus : (E_fine → G) → ℂ} (hFp : Continuous F_plus) (hFm : Continuous F_minus) :
    (∫ U, F_minus U ∂(links ν E_fine)) / (∫ U, F_plus U ∂(links ν E_fine)) =
      (∫ V, fluctWeight ν K C F_minus V ∂(links ν E_coarse)) /
      (∫ V, fluctWeight ν K C F_plus V ∂(links ν E_coarse)) := by
  rw [complex_block_spin_identity ν hK_cont hK_pos hK_inv hC_cont hFm,
    complex_block_spin_identity ν hK_cont hK_pos hK_inv hC_cont hFp]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] in

theorem center_invariant_kernel_twist_commutes
    {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) {K : G → ℝ} (C : (E_fine → G) → (E_coarse → G))
    (z : E_coarse → G)
    (hK_center : ∀ (e : E_coarse) (g : G), K (z e * g) = K g)
    (F : (E_fine → G) → ℂ) (V : E_coarse → G) :
    fluctWeight ν K C F (fun e => V e * (z e)⁻¹) = fluctWeight ν K C F V := by
  unfold fluctWeight
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have hbk : blockKernel ν K C U (fun e => V e * (z e)⁻¹) = blockKernel ν K C U V := by
    unfold blockKernel
    refine Finset.prod_congr rfl fun e _ => ?_
    have hmul : (V e * (z e)⁻¹)⁻¹ * C U e = z e * ((V e)⁻¹ * C U e) := by group
    rw [hmul, hK_center e]
  dsimp only
  rw [hbk]

end CenterTwistBlocking

section SingleScaleAnchorBridge

theorem weak_coupling_passes_of_single_scale_kp_anchor
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {k₀ : ℕ} {β₀ B : ℝ} {D : ℕ → ℝ}
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000)
    (hdiv : ¬ Summable fun k => 1 / Real.sqrt (3 * D (k₀ + 1 + k) / 1000))
    (hW : WeakCouplingScaleAnomalyShield A ν β₀ B D) :
    ∀ b ∈ Icc β₀ B, b ∈ Torus.Passes A ν :=
  fun _ hb => passes_of_weak_coupling_scale_anomaly (ν := ν) A hanchor hdiv hW hb

end SingleScaleAnchorBridge

end YMMassGap.MultiscalePolymer
