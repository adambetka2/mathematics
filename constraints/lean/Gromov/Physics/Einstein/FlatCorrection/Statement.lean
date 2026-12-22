module

public import Gromov.Physics.Einstein.FlatCorrection.Projection

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

def IsWeakFlatKID (NY : L2B ℝ × L2B EuclVec) : Prop :=
  ∀ (h k : CcInfB Sym2Tensor),
    ∫ x in unitBall,
      (linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val) (fun y => (k.1 y).val) x *
          (NY.1 : Vec 3 → ℝ) x +
        ⟪toE3 (linMomentum flatMetric zeroExtrinsic (fun y => (h.1 y).val) (fun y => (k.1 y).val) x),
          (NY.2 : Vec 3 → EuclVec) x⟫) = 0

structure FlatCorrectionSolver where

  S_H : L2B ℝ →L[ℝ] H02 Sym2Tensor

  S_M : L2B EuclVec →L[ℝ] H01 Sym2Tensor

  C_H : ℝ

  C_M : ℝ

  C_H_hom : ℝ

  C_M_hom : ℝ
  C_H_pos : 0 < C_H
  C_M_pos : 0 < C_M
  C_H_hom_pos : 0 < C_H_hom
  C_M_hom_pos : 0 < C_M_hom

  solves_H : ∀ ρ : L2B ℝ, weakLinH (S_H ρ) = zeroExt (ρ - projH ρ)

  solves_M : ∀ J : L2B EuclVec, weakLinM (S_M J) = zeroExt (J - projM J)

  bound_H2 : ∀ ρ : L2B ℝ, ‖S_H ρ‖ ≤ C_H * ‖ρ‖

  bound_H1 : ∀ J : L2B EuclVec, ‖S_M J‖ ≤ C_M * ‖J‖

  bound_H2_hom : ∀ ρ : L2B ℝ, H02.homNorm (S_H ρ) ≤ C_H_hom * ‖ρ‖

  bound_H1_hom : ∀ J : L2B EuclVec, H01.homNorm (S_M J) ≤ C_M_hom * ‖J‖

  weak_kid_iff : ∀ NY : L2B ℝ × L2B EuclVec, IsWeakFlatKID NY ↔ NY ∈ FlatKIDKernelL2

def FlatCorrectionSolver.S0 (sol : FlatCorrectionSolver) :
    L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor :=
  sol.S_H.prodMap sol.S_M

def FlatCorrectionTarget : Prop :=
  ∃ (S₀ : L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor)
    (C_H C_M C_H_hom C_M_hom : ℝ),
    0 < C_H ∧ 0 < C_M ∧ 0 < C_H_hom ∧ 0 < C_M_hom ∧
    proj0.comp proj0 = proj0 ∧
    (∀ f : L2B ℝ × L2B EuclVec,
      weakLin0 (S₀ f) = (zeroExt (f.1 - projH f.1), zeroExt (f.2 - projM f.2)) ∧
      SupportedInB (S₀ f).1.1.val ∧ SupportedInB (S₀ f).2.1.val ∧
      ‖(S₀ f).1‖ ≤ C_H * ‖f.1‖ ∧
      ‖(S₀ f).2‖ ≤ C_M * ‖f.2‖ ∧
      H02.homNorm (S₀ f).1 ≤ C_H_hom * ‖f.1‖ ∧
      H01.homNorm (S₀ f).2 ≤ C_M_hom * ‖f.2‖ ∧
      (∀ (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3), ContDiff ℝ ∞ N → ContDiff ℝ ∞ Y →
        ∫ x : Vec 3, (innerMat flatMetric (((S₀ f).1.1.val : Vec 3 → Sym2Tensor) x).val
            (adjEinsteinH flatMetric zeroExtrinsic N Y x) x +
          innerMat flatMetric (((S₀ f).2.1.val : Vec 3 → Sym2Tensor) x).val
            (adjEinsteinK flatMetric zeroExtrinsic N Y x) x) * volDensity flatMetric x =
        ∫ x in unitBall, (((f.1 - projH f.1 : L2B ℝ) : Vec 3 → ℝ) x * N x +
          ⟪((f.2 - projM f.2 : L2B EuclVec) : Vec 3 → EuclVec) x, toE3 (Y x)⟫))) ∧
    (∀ NY : L2B ℝ × L2B EuclVec, IsWeakFlatKID NY ↔ NY ∈ FlatKIDKernelL2)

lemma integral_zeroExt_mul_contDiff (g : L2B ℝ) {N : Vec 3 → ℝ} (_hN : ContDiff ℝ ∞ N) :
    ∫ x : Vec 3, (zeroExt g : Vec 3 → ℝ) x * N x =
      ∫ x in unitBall, (g : Vec 3 → ℝ) x * N x := by
  rw [← integral_indicator unitBall_measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [zeroExt_coeFn g] with x hx
  rw [hx]
  by_cases hm : x ∈ unitBall
  · simp [Set.indicator_of_mem hm]
  · simp [Set.indicator_of_notMem hm]

lemma integral_zeroExt_inner_contDiff (g : L2B EuclVec) {Y : Vec 3 → Vec 3} (_hY : ContDiff ℝ ∞ Y) :
    ∫ x : Vec 3, ⟪(zeroExt g : Vec 3 → EuclVec) x, toE3 (Y x)⟫ =
      ∫ x in unitBall, ⟪(g : Vec 3 → EuclVec) x, toE3 (Y x)⟫ := by
  rw [← integral_indicator unitBall_measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [zeroExt_coeFn g] with x hx
  rw [hx]
  by_cases hm : x ∈ unitBall
  · simp [Set.indicator_of_mem hm]
  · simp [Set.indicator_of_notMem hm]

theorem FlatCorrectionSolver.toTarget (sol : FlatCorrectionSolver) : FlatCorrectionTarget := by
  refine ⟨sol.S0, sol.C_H, sol.C_M, sol.C_H_hom, sol.C_M_hom,
    sol.C_H_pos, sol.C_M_pos, sol.C_H_hom_pos, sol.C_M_hom_pos, proj0_idempotent, ?_, sol.weak_kid_iff⟩
  intro f
  have hsol : weakLin0 (sol.S0 f) = (zeroExt (f.1 - projH f.1), zeroExt (f.2 - projM f.2)) :=
    Prod.ext (sol.solves_H f.1) (sol.solves_M f.2)
  refine ⟨hsol, H02.supportedInB_val (sol.S_H f.1), H01.supportedInB_val (sol.S_M f.2),
    sol.bound_H2 f.1, sol.bound_H1 f.2, sol.bound_H2_hom f.1, sol.bound_H1_hom f.2, ?_⟩
  intro N Y hN hY
  rw [← weakLin0_distributional (sol.S0 f) hN hY, hsol]
  have hint1 : Integrable (fun x : Vec 3 => (zeroExt (f.1 - projH f.1) : Vec 3 → ℝ) x * N x) volume :=
    (integrable_smul_L2R3 (unitBallCutoff_contDiff.mul hN)
      unitBallCutoff_hasCompactSupport.mul_right (zeroExt (f.1 - projH f.1))).congr (by
        filter_upwards [zeroExt_supportedInB (f.1 - projH f.1)] with x hx
        by_cases hm : x ∈ unitBall
        · simp [unitBallCutoff_eq_one_of_mem hm, mul_comm]
        · rw [hx hm]; simp)
  have hint2 : Integrable (fun x : Vec 3 => ⟪(zeroExt (f.2 - projM f.2) : Vec 3 → EuclVec) x, toE3 (Y x)⟫) volume := by
    let Yχ : Vec 3 → EuclVec := fun x => toE3 (fun j => unitBallCutoff x * Y x j)
    have hcd : ContDiff ℝ ∞ Yχ := toE3.contDiff.comp (contDiff_pi.mpr fun j =>
      unitBallCutoff_contDiff.mul (contDiff_pi.mp hY j))
    have hcs : HasCompactSupport Yχ := by
      refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun x hx => ?_
      by_contra hnot
      have hz : unitBallCutoff x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hnot (by
          let b : ContDiffBump (0 : EuclVec) := ⟨1, 2, one_pos, by norm_num⟩
          exact closure_minimal (fun y hy => by
            have h1 : toE3 y ∈ tsupport b := subset_closure hy
            rw [b.tsupport_eq] at h1; rwa [closedBallE_eq_preimage])
            (closedBallE_isCompact 2).isClosed hm)
      exact hx (by ext j; simp [Yχ, hz])
    have hY_Lp : MemLp Yχ 2 volume := hcd.continuous.memLp_of_hasCompactSupport hcs
    exact (L2.integrable_inner (zeroExt (f.2 - projM f.2)) (hY_Lp.toLp Yχ)).congr (by
      filter_upwards [zeroExt_supportedInB (f.2 - projM f.2), MemLp.coeFn_toLp hY_Lp] with x hx hlp
      rw [hlp]
      by_cases hm : x ∈ unitBall
      · have heq : Yχ x = toE3 (Y x) := by ext j; simp [Yχ, unitBallCutoff_eq_one_of_mem hm]
        rw [heq]
      · rw [hx hm]; simp)
  rw [integral_add hint1 hint2,
      integral_zeroExt_mul_contDiff (f.1 - projH f.1) hN,
      integral_zeroExt_inner_contDiff (f.2 - projM f.2) hY]
  have hint1B : Integrable (fun x : Vec 3 => ((f.1 - projH f.1 : L2B ℝ) : Vec 3 → ℝ) x * N x) (volume.restrict unitBall) := by
    change IntegrableOn _ unitBall volume
    rw [← integrable_indicator_iff unitBall_measurableSet]
    exact hint1.congr (by
      filter_upwards [zeroExt_coeFn (f.1 - projH f.1)] with x hx
      rw [hx]; by_cases hm : x ∈ unitBall <;> simp [hm])
  have hint2B : Integrable (fun x : Vec 3 => ⟪((f.2 - projM f.2 : L2B EuclVec) : Vec 3 → EuclVec) x, toE3 (Y x)⟫)
      (volume.restrict unitBall) := by
    change IntegrableOn _ unitBall volume
    rw [← integrable_indicator_iff unitBall_measurableSet]
    exact hint2.congr (by
      filter_upwards [zeroExt_coeFn (f.2 - projM f.2)] with x hx
      rw [hx]; by_cases hm : x ∈ unitBall <;> simp [hm])
  rw [← integral_add hint1B hint2B]

end Gromov.Physics.Einstein.FlatCorrection
end
