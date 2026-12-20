module

public import ym_mass_gap.master_assembly.su2_schwinger_dyson
public import ym_mass_gap.holonomy.correlation

/-! Local changes of variables for the Wilson path measure. All observables
may depend on the full configuration and their bounds can depend on the box. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

private lemma chord (g u : SU2) :
    qnormSq (fun j => u.1 j - (g*u).1 j) = 2 * (1 - SU2.normTrace g) := by
  have t := qdot_su2_eq_normTrace_mul_inv (g*u) u
  rw [mul_inv_cancel_right] at t
  have p := qnormSq_su2 u
  have q := qnormSq_su2 (g*u)
  unfold qnormSq qdot at *
  linarith only [t,p,q]

theorem action_cost (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T)
    (g : SU2) {a : ℝ} (ha : 0 ≤ a) (hc : 2 * (1 - SU2.normTrace g) ≤ a^2)
    (U : Config4 L T) :
    wilsonAction4 1 U - wilsonAction4 1 (singleLinkMul e g U) ≤ 6*a := by
  let v := fun j => (U e).1 j - (g * U e).1 j
  have lim : qnormSq v ≤ a^2 := (chord g (U e)).le.trans hc
  have bd := (qdot_sq_le v (stapleSum4 U e)).trans
    (mul_le_mul lim (qnormSq_stapleSum4_le U e) (qnormSq_nonneg _) (sq_nonneg _))
  have hi : qdot v (stapleSum4 U e) ≤ 6*a := by
    nlinarith only [bd, ha, sq_nonneg (qdot v (stapleSum4 U e) - 6*a)]
  rw [wilsonAction4_singleLinkMul hL hT]
  unfold linkPlaqSum4
  unfold v qdot at *
  linarith only [hi]

omit [NeZero L] [NeZero T] in
lemma rotated (hf : Observable F) (e : Link4 L T) (g : SU2) :
    Observable (fun U => F (singleLinkMul e g U)) := by
  simp_rw [← singleLinkMulEquiv_apply]
  obtain ⟨M,hM⟩ := hf.2
  exact ⟨hf.1.comp (singleLinkMulEquiv e g).measurable,M,fun _ => hM _⟩

/-- The factor is uniform in the number of sites. -/
theorem local_change (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (e : Link4 L T)
    (g : SU2) {a : ℝ} (ha : 0 ≤ a) (hc : 2 * (1 - SU2.normTrace g) ≤ a^2)
    (hf : Observable F) (h0 : ∀ U, 0 ≤ F U) :
    wilsonExpect4 L T b (fun U => F (singleLinkMul e g U)) ≤
      exp (6*a*b) * wilsonExpect4 L T b F := by
  have h := (rotated hf e g).int b
  simp_rw [← singleLinkMulEquiv_apply] at h ⊢
  let R := singleLinkMulEquiv e g
  have mp := measurePreserving_singleLinkMulEquiv e g
  let H := fun U => F U * wilsonWeight4 b U
  have c (U : Config4 L T) : wilsonWeight4 b U ≤ exp (6*a*b) * wilsonWeight4 b (R U) := by
    have eq (Z : Config4 L T) : wilsonWeight4 b Z = exp (b*wilsonAction4 1 Z) := by
      simp [wilsonWeight4,wilsonAction4]
    rw [eq,eq,← exp_add,exp_le_exp]
    unfold R
    rw [singleLinkMulEquiv_apply]
    linarith only [mul_le_mul_of_nonneg_right (action_cost hL hT e g ha hc U) hb]
  unfold wilsonExpect4
  rw [mul_left_comm (exp _),← mp.integral_comp' H,← integral_const_mul (exp _)]
  refine mul_le_mul_of_nonneg_left (integral_mono h ?_ ?_) (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  · exact (mp.integrable_comp_of_integrable (hf.int b)).const_mul _
  · intro U
    change F (R U) * wilsonWeight4 b U ≤ exp _ * (F (R U) * wilsonWeight4 b (R U))
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (c U) (h0 _)

end YMMassGap.Angular
