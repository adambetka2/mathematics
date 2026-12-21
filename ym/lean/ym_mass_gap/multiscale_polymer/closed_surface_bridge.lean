module

public import ym_mass_gap.multiscale_polymer.clay_blocking_bridge
public import ym_mass_gap.scale_anomaly.dynamical_verdict

/-!
# Closed-Surface 4D Polymer Basin, Center-Twist Blocking Invariance, & Weak-Coupling Anchor Bridge

Extends `ym_mass_gap.multiscale_polymer` with three Phase 4 single-physical-scale bridge theorems:

1. **Gauge-Invariant Closed-Surface 4D KP Contraction (`one_scale_4d_closed_surface_kp`,
   `one_scale_4d_area_scaling_surface_kp`)**:
   In 4D pure Yang–Mills, gauge invariance (`∫ χ_r(W_p) dU = 0`) forces every non-vanishing
   character-expansion polymer to be a **closed 2-dimensional cellular surface** with minimum area
   `s_min = 6` plaquettes (the 6 faces of a 3-cube boundary), rather than `s_min = 2` (1D paths).
   - Under `2 × 2 × 2 × 2` blocking (`M = 16`, `α = 2`), this slashes the 4D self-reproducing
     Mass-Margin KP threshold by a **factor of 3**: from `c + log 16 ≈ c + 2.773` down to
     `c + (log 16) / 3 ≈ c + 0.9242` (`one_scale_4d_closed_surface_kp`).
   - Under 2D surface area scaling (`α = 4`, `s_min = 6`), it drops further to
     `c / 3 + (2 / 9) * log 16 ≈ c / 3 + 0.6161` (`one_scale_4d_area_scaling_surface_kp`).
2. **Exact Center-Vortex Twist Ratio Preservation Under Balaban Blocking
   (`exact_blocking_preserves_twist_ratio`, `center_invariant_kernel_twist_commutes`)**:
   Any exact normalized Balaban blocking kernel (`blockKernel`) preserves BOTH the untwisted
   partition function `Z_+` AND any center-vortex twisted partition function `Z_-` identically,
   yielding `Z_-^{fine} / Z_+^{fine} = Z_-^{coarse} / Z_+^{coarse}` with zero approximation error!
   Moreover, whenever the kernel `K` is center-invariant (`K (z * g) = K g`, automatically true for
   `adjointBlockKernel g κ`), flipping a coarse link by a central element `z ∈ Z(G)` commutes
   strictly with the coarse fluctuation weight.
3. **Single-Scale KP Anchor ⇒ Post-Crossover Weak-Coupling Shield
   (`weak_coupling_passes_of_single_scale_kp_anchor`)**:
   Connects a single coarse-scale `RigidityStep.Test` / KP reading `≤ 3 / 2000` at `(k₀, β₀)`
   directly into `ScaleAnomaly.passes_of_weak_coupling_scale_anomaly`, propagating `b ∈ Torus.Passes`
   across `[β₀, B]` without crossing strong-coupling bulk transitions (e.g. `SU(N ≥ 5)`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical BigOperators
open MeasureTheory Set Real Topology Filter Metric Finset
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.ScaleAnomaly

namespace YMMassGap.MultiscalePolymer

/-! ## 1. Gauge-Invariant Closed-Surface 4D KP Contraction (`s_min = 6`) -/

section ClosedSurfaceKP

variable {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc]

/-- **Gauge-Invariant Closed-Surface 4D Self-Reproducing KP Fixed-Point Theorem
(`one_scale_4d_closed_surface_kp`)**:
Because gauge invariance forces every non-vanishing 4D Yang–Mills polymer to be a closed 2-surface
with minimum plaquette area `s_min = 6` (a 3D cube boundary), the 4D doubling (`M = 16`, `α = 2`)
self-reproducing Mass-Margin KP threshold drops by a **factor of 3**:
`c + (Real.log 16) / 3 ≤ μ` (vs. `c + Real.log 16 ≤ μ` in `one_scale_4d_self_reproducing`)! -/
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

/-- **Area-Scaling Closed-Surface 4D Self-Reproducing KP Fixed-Point Theorem
(`one_scale_4d_area_scaling_surface_kp`)**:
When closed 2D surfaces scale by area under 4D doubling (`4 * |coarseSupp γ| ≤ |supp γ|`,
`6 ≤ |supp γ|`), the self-reproducing threshold drops by a **factor of 4.5**:
`c / 3 + (2 / 9) * Real.log 16 ≤ μ`! -/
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

/-- Quantitative strict improvement: `(2/9) log 16 < (1/3) log 16 < 1 < log 16`. -/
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

/-! ## 2. Exact Center-Vortex Twist Ratio Preservation Under Balaban Blocking -/

section CenterTwistBlocking

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Exact Center-Vortex Partition Ratio Preservation Under Balaban Blocking
(`exact_blocking_preserves_twist_ratio`)**:
For ANY compact gauge group `G`, ANY continuous untwisted Boltzmann weight `F_plus` and twisted
Boltzmann weight `F_minus`, and ANY normalized Balaban blocking map `(K, C)`, the exact coarse
fluctuation weights preserve BOTH partition functions and therefore preserve their ratio
`Z_- / Z_+` identically with zero error! -/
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
/-- **Center-Invariant Balaban Kernel Commutes with Coarse Center Flips
(`center_invariant_kernel_twist_commutes`)**:
If the Balaban smoothing kernel `K` is invariant under multiplication by a central subgroup
cocycle `z : E_coarse → G` (`∀ e g, K (z e * g) = K g`, automatically satisfied by
`adjointBlockKernel g κ` for every central element `z e ∈ Z(G)`), then twisting the coarse
field `V ↦ (fun e => V e * (z e)⁻¹)` leaves `blockKernel` and `fluctWeight` strictly invariant! -/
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

/-! ## 3. Single-Scale KP Anchor ⇒ Weak-Coupling Scale-Anomaly Corridor Bridge -/

section SingleScaleAnchorBridge

/-- **Single-Scale KP Anchor Propagates to All Weak Couplings via `WeakCouplingScaleAnomalyShield`
(`weak_coupling_passes_of_single_scale_kp_anchor`)**:
If a single coarse scale `(k₀, β₀)` achieves `reading A ν k₀ β₀ ≤ 3 / 2000` (for instance via a
single-scale closed-surface KP defect bound on a box of size `3^(k₀+1)`), and the bulk-cancelled
heat-capacity defect satisfies `WeakCouplingScaleAnomalyShield A ν β₀ B D` with divergent
step-sum, then EVERY coupling `b ∈ [β₀, B]` passes (`b ∈ Torus.Passes A ν`) — completely bypassing
any intermediate strong-coupling first-order bulk phase transition below `β₀`! -/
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
