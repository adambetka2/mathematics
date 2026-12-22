module

public import Gromov.Physics.YangMills.WeakGauss.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection

namespace Gromov.Physics.YangMills.WeakGauss

structure FlatGaussSolver where

  S_div : L2B EuclVec →L[ℝ] H01 YM1Form

  C_div : ℝ

  C_div_hom : ℝ
  C_div_pos : 0 < C_div
  C_div_hom_pos : 0 < C_div_hom

  solves : ∀ ρ : L2B EuclVec, weakNegDiv (S_div ρ) = zeroExt (ρ - projCharge ρ)

  bound_H1 : ∀ ρ : L2B EuclVec, ‖S_div ρ‖ ≤ C_div * ‖ρ‖

  bound_H1_hom : ∀ ρ : L2B EuclVec, H01.homNorm (S_div ρ) ≤ C_div_hom * ‖ρ‖

  weak_kernel_iff : ∀ φ : L2B EuclVec, IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2

def FlatGaussTarget : Prop :=
  ∃ (S_div : L2B EuclVec →L[ℝ] H01 YM1Form) (C_div C_div_hom : ℝ),
    0 < C_div ∧ 0 < C_div_hom ∧
    projCharge.comp projCharge = projCharge ∧
    Module.finrank ℝ FlatColorKernelL2 = 3 ∧
    (∀ ρ : L2B EuclVec,
      weakNegDiv (S_div ρ) = zeroExt (ρ - projCharge ρ) ∧
      weakNegDivB (S_div ρ) = ρ - projCharge ρ ∧
      SupportedInB (S_div ρ).1.val ∧
      (∀ i : Fin 3, SupportedInB ((S_div ρ).1.d1 i)) ∧
      ‖S_div ρ‖ ≤ C_div * ‖ρ‖ ∧
      H01.homNorm (S_div ρ) ≤ C_div_hom * ‖ρ‖ ∧
      (∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ →
        ∫ x : Vec 3, ∑ i : Fin 3,
          ⟪(((S_div ρ).1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 0 φ x i)⟫ =
        ∫ x in unitBall, ⟪((ρ - projCharge ρ : L2B EuclVec) : Vec 3 → EuclVec) x, toE3 (φ x)⟫)) ∧
    (∀ φ : L2B EuclVec, IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2) ∧
    (∀ E : H01 YM1Form, weakNegDivB E ∈ ZeroChargeL2) ∧
    (∀ ρ : L2B EuclVec, ρ ∈ ZeroChargeL2 → ∃ E : H01 YM1Form, weakNegDiv E = zeroExt ρ)

lemma integral_zeroExt_inner_gauge (g : L2B EuclVec) {φ : YMGauge 3 3} (_hφ : ContDiff ℝ ∞ φ) :
    ∫ x : Vec 3, ⟪(zeroExt g : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x in unitBall, ⟪(g : Vec 3 → EuclVec) x, toE3 (φ x)⟫ := by
  rw [← integral_indicator unitBall_measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [zeroExt_coeFn g] with x hx
  rw [hx]
  by_cases hm : x ∈ unitBall
  · simp [Set.indicator_of_mem hm]
  · simp [Set.indicator_of_notMem hm]

theorem FlatGaussSolver.toTarget (sol : FlatGaussSolver) : FlatGaussTarget := by
  refine ⟨sol.S_div, sol.C_div, sol.C_div_hom, sol.C_div_pos, sol.C_div_hom_pos,
    projCharge_idempotent, finrank_flatColorKernelL2, ?_, sol.weak_kernel_iff,
    weakNegDivB_totalCharge_eq_zero, ?_⟩
  · intro ρ
    have hB : weakNegDivB (sol.S_div ρ) = ρ - projCharge ρ := by
      change restrictB (weakNegDiv (sol.S_div ρ)) = _
      rw [sol.solves ρ, restrictB_zeroExt]
    refine ⟨sol.solves ρ, hB, H01.supportedInB_val (sol.S_div ρ),
      H01.supportedInB_d1 (sol.S_div ρ), sol.bound_H1 ρ, sol.bound_H1_hom ρ, ?_⟩
    intro φ hφ
    rw [← weakNegDiv_distributional (sol.S_div ρ) hφ, sol.solves ρ,
      integral_zeroExt_inner_gauge (ρ - projCharge ρ) hφ]
  · intro ρ hρ
    refine ⟨sol.S_div ρ, ?_⟩
    have hp : projCharge ρ = 0 := (projCharge_eq_zero_iff ρ).mpr hρ
    rw [sol.solves ρ, hp, sub_zero]

def FirstChargeRankThree (e₁ e₂ : Vec 3) : Prop :=
  Function.Surjective (firstChargeMap e₁ e₂) ∧
    Module.finrank ℝ (LinearMap.range (firstChargeMap e₁ e₂)) = 3

def NearFlatGaussCostTarget (e₁ e₂ : Vec 3) : Prop :=
  FirstChargeRankThree e₁ e₂ ∧
  ∃ (R : ℝ → L2B EuclVec →L[ℝ] H01 YM1Form) (ε₀ C_unif C_ch c_low : ℝ),
    0 < ε₀ ∧ 0 < C_unif ∧ 0 < C_ch ∧ 0 < c_low ∧

    (∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ → ∀ ρ : L2B EuclVec,
      weakGauss e₁ e₂ ε (R ε ρ) = ρ ∧
      weakGaussR3 e₁ e₂ ε (R ε ρ) = zeroExt ρ ∧
      SupportedInB (R ε ρ).1.val ∧
      ‖R ε ρ‖ ≤ C_unif * ‖ρ‖ + (C_ch / |ε|) * ‖totalCharge ρ‖ ∧
      (totalCharge ρ = 0 → ‖R ε ρ‖ ≤ C_unif * ‖ρ‖) ∧
      (∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ →
        ∫ x in unitBall, ∑ i : Fin 3,
          ⟪(((R ε ρ).1.val : Vec 3 → YM1Form) x).comp i,
            toE3 (ymCovDeriv su2 (nearFlatConn e₁ e₂ ε) φ x i)⟫ =
        ∫ x in unitBall, ⟪(ρ : Vec 3 → EuclVec) x, toE3 (φ x)⟫)) ∧

    (∀ (ε : ℝ) (ρ : L2B EuclVec) (E : H01 YM1Form),
      weakGauss e₁ e₂ ε E = ρ →
        c_low * ‖totalCharge ρ‖ ≤ |ε| * ‖E‖ ∧
        c_low * ‖totalCharge ρ‖ ≤ |ε| * ‖E.1.val‖ ∧
        (c_low / 2) * ‖totalCharge ρ‖ ≤ |ε| * H01.homNorm E) ∧

    (∀ ρ : L2B EuclVec, totalCharge ρ ≠ 0 →
      (∃ D > (0 : ℝ), ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ →
        ∃ E : H01 YM1Form, weakGauss e₁ e₂ ε E = ρ ∧ |ε| * ‖E‖ ≤ D) ∧
      (∃ d > (0 : ℝ), ∀ ε : ℝ, 0 < |ε| →
        ∀ E : H01 YM1Form, weakGauss e₁ e₂ ε E = ρ → d ≤ |ε| * ‖E‖)) ∧

    Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (Fin.last 1) = ⊥ ∧
    Module.finrank ℝ (Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (0 : Fin 2)) = 3 ∧
    (∀ ρ : L2B EuclVec,
      (Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 0 ρ ↔ totalCharge ρ = 0) ∧
      (totalCharge ρ ≠ 0 → Gromov.Physics.Projected.NeedsOrder (weakGauss e₁ e₂) 1 ρ) ∧
      Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 1 ρ)

end Gromov.Physics.YangMills.WeakGauss
end
