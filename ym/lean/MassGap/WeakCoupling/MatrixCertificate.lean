module

public import MassGap.WeakCoupling.SpectralGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

theorem matrix_certificate_energy (A : SmoothAction L T) {F : Config4 L T → ℝ} {m ρ : ℝ}
    (P : Potential A F m)
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    (hM : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (M i j k) (DM i j k))
    (hsym : ∀ i j k U, M i j k U = M i k j U)
    (check : ∀ U v, ρ * ∑ i, v i ^ 2 ≤ correctedCurvature (A.bend U) (fun i => A.D1 i U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) v) :
    ρ * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cv : ∀ i, Continuous (P.D1 i) := fun i => (P.h1 i).2.1
  have cg : Continuous fun U => ∑ e, ∑ a, P.D1 (e, a) U ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ => (cv (e, a)).pow 2
  have cR : Continuous fun U => correctedCurvature (A.bend U) (fun i => A.D1 i U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) fun i => P.D1 i U :=
    continuous_corrected (H := fun i j U => (A.D2 j i U + A.D2 i j U) / 2)
      (fun i j => ((A.h2 j i).2.1.add (A.h2 i j).2.1).div_const 2) (fun i => (A.h1 i).2.1)
      (fun i j k => (hM i j k).1) (fun i j k => (hM i j k).2.1) cv
  have main := noise_cancelled_curvature (S := A.S) (XS := fun e a => A.D1 (e, a))
    (XXS := fun e a e' b => A.D2 (e, a) (e', b))
    (fun e a => A.h1 (e, a)) (fun e a e' b => A.h2 (e', b) (e, a))
    (fun e a e' b U => by
      have h := A.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (u := P.u) (Xu := fun e a => P.D1 (e, a)) (XXu := fun e a e' b => P.D2 (e, a) (e', b))
    (XXXu := fun e a e' b e'' d => P.D3 (e, a) (e', b) (e'', d))
    (fun e a => P.h1 (e, a)) (fun e a e' b => P.h2 (e', b) (e, a))
    (fun e a e' b e'' d => P.h3 (e'', d) (e', b) (e, a))
    (fun e a e' b U => by
      have h := P.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (fun e a e' b e'' d U => by
      have h := P.comm2 (e'', d) (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    hM hsym
  refine le_trans ?_ main
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous (continuous_const.mul (cg.mul cw)))
    (integrable_of_continuous (cR.mul cw)) fun U => ?_
  have h := check U fun i => P.D1 i U
  rw [Fintype.sum_prod_type (f := fun i : Direction L T => P.D1 i U ^ 2)] at h
  exact (mul_assoc ρ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos (-A.S U)).le)

theorem matrix_certificate_gap (A : SmoothAction L T) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {ρ : ℝ} (hρ : 0 < ρ)
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    (hM : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (M i j k) (DM i j k))
    (hsym : ∀ i j k U, M i j k U = M i k j U)
    (check : ∀ U v, ρ * ∑ i, v i ^ 2 ≤ correctedCurvature (A.bend U) (fun i => A.D1 i U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) v) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T :=
  gap_of_potential_energy A hρ (fun _ P => matrix_certificate_energy A P hM hsym check) hF

end YMMassGap.WeakCoupling
