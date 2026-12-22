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
  have hrec := geometric_recursion_bound (C := C_phys) (γ_fluct := γ_phys)
    (θ := 4) (by norm_num) hc₀ K hstep_p hfloor_p hanc_p
  simpa [C_phys, show (4 : ℝ) - 1 = 3 by norm_num] using hrec

end CouplingWeightedMultiscaleBridge

end YMMassGap.ScaleAnomaly
