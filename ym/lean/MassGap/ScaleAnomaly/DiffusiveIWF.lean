module

public import MassGap.ScaleAnomaly.NonabelianSwirlFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators
open Real
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

section DiffusiveIWF

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

lemma neg_lieDiv_grad_eq_H {d : ℕ} (C : Core (LieAxis Link d) A) (u : A) :
    -lieDiv C (fun i => C.X i u) = C.H u := by
  unfold Core.H lieDiv lap grad
  have hsub : -∑ i : LieAxis Link d, C.X i (C.X i u) -
      (∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u + ∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u) =
      -(∑ i : LieAxis Link d, (C.X i (C.X i u) + (2 : ℝ) • (C.X i C.ℓ * C.X i u))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [two_smul]; abel
  exact hsub.symm

lemma avg_core_H_eq_zero {d : ℕ} (C : Core (LieAxis Link d) A) (u : A) :
    C.avg (C.H u) = 0 := by
  have h := core_H_dirichlet C (1 : A) u
  rw [one_mul] at h
  have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
    have hp := C.product i 1 1; simpa using hp
  have hg0 : grad C.X (1 : A) u = 0 := by
    unfold grad; simp [hX1]
  rw [hg0, map_zero] at h
  exact h

theorem diffusive_iwf_continuity_and_strain {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P u_diff R_T : A} {β : ℝ}
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hdiff : C.H u_diff = (P - C.avg P • (1 : A)) - R_T)
    (f : A) (α : ℝ) :
    let v_hyb : LieAxis Link d → A :=
      fun i => C.X i u_diff + α • swirlBracketField L C f P i
    (-lieDiv C v_hyb = (P - C.avg P • (1 : A)) - R_T) ∧
    (C.avg R_T = 0) ∧
    (∀ {h : A} {lam : ℝ}, C.H h = lam • h →
      C.avg ((grad C.X h h - lam • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_hyb h +
        C.avg ((grad C.X h h - lam • (h * h)) * R_T)) := by
  intro v_hyb
  have hsw := swirlBracketField_preserves_continuity_and_strain hF hscore (fun i => C.X i u_diff) f α
  have hcont : -lieDiv C v_hyb = (P - C.avg P • (1 : A)) - R_T := by
    rw [hsw.1, neg_lieDiv_grad_eq_H C u_diff, hdiff]
  have hR_zero : C.avg R_T = 0 := by
    have h0 := avg_core_H_eq_zero C u_diff
    rw [hdiff, map_sub, map_sub, map_smul, C.one, smul_eq_mul, mul_one, sub_self, zero_sub, neg_eq_zero] at h0
    exact h0
  refine ⟨hcont, hR_zero, fun {h lam} heig => ?_⟩
  have hneg : lieDiv C v_hyb = -((P - C.avg P • (1 : A)) - R_T) := by
    have := congrArg Neg.neg hcont
    simpa using this
  have htot := lieFrame_coupling_flow_strain hF v_hyb heig hneg
  rw [mul_sub, map_sub] at htot
  linarith

theorem diffusive_vs_deterministic_iwf_defect {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P P_det u_det u_diff R_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_det = (1 / β) • (P_det - P))
    (hdiff : C.H u_diff = (P - C.avg P • (1 : A)) - R_T) :
    C.H (u_diff - u_det) =
      ((P_det - C.avg P_det • (1 : A)) - R_T) +
      (lap C.X u_det - C.avg (lap C.X u_det) • (1 : A)) := by
  have hiwf := integrated_wilson_flow_continuity_and_sd hF hβ hscore htelescope
  have hH_det : C.H u_det = (P - P_det) - lap C.X u_det := by
    rw [← neg_lieDiv_grad_eq_H C u_det]
    exact hiwf.1
  have havg_rel : C.avg P = C.avg P_det + C.avg (lap C.X u_det) := by
    have hsd := hiwf.2.1
    rw [map_sub] at hsd
    linarith
  have hH_sub : C.H (u_diff - u_det) = C.H u_diff - C.H u_det := by
    unfold Core.H lap grad
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    abel
  rw [hH_sub, hdiff, hH_det, havg_rel, add_smul]
  abel

theorem heat_kernel_gap_free_smoothing_bound :
    (∀ x T : ℝ, 0 ≤ x → 0 < T → x * Real.exp (-(T * x)) ≤ 1 / (Real.exp 1 * T)) ∧
    (∀ T : ℝ, 0 < T → (1 / T) * Real.exp (-(T * (1 / T))) = 1 / (Real.exp 1 * T)) ∧
    (∀ f T : ℝ, 0 ≤ f → 0 ≤ T → Real.exp (-(2 * T * f)) ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x T hx hT
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hTx : T * x ≤ Real.exp (T * x - 1) := by
      have h := Real.add_one_le_exp (T * x - 1)
      linarith
    have hmul : T * x * Real.exp (-(T * x)) ≤ Real.exp (-1) := by
      calc T * x * Real.exp (-(T * x))
          ≤ Real.exp (T * x - 1) * Real.exp (-(T * x)) :=
            mul_le_mul_of_nonneg_right hTx (Real.exp_pos _).le
        _ = Real.exp ((T * x - 1) + -(T * x)) := (Real.exp_add _ _).symm
        _ = Real.exp (-1) := by congr 1; ring
    have heinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [heinv] at hmul
    rw [le_div_iff₀ (mul_pos hexp_pos hT)]
    have hmul2 := mul_le_mul_of_nonneg_left hmul hexp_pos.le
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul2
    linarith
  · intro T hT
    have h1 : T * (1 / T) = 1 := mul_one_div_cancel hT.ne'
    rw [h1, Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', hT.ne']
  · intro f T hf hT
    exact Real.exp_le_one_iff.mpr (by nlinarith)

end DiffusiveIWF

end YMMassGap.ScaleAnomaly
