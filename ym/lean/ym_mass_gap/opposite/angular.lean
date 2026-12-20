module

public import ym_mass_gap.opposite.forest

/-! When the external fields have a common length, the cost improves
to a quarter of that length times squared chordal displacement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

def axis (r : ℝ) (a : SU2) : Vec := fun i => r*a.1 i

lemma x_axis (r : ℝ) (a u : SU2) : x (axis r a) u = r*SU2.normTrace (u*a⁻¹) := by
  rw [← qdot_su2_eq_normTrace_mul_inv]
  simp only [x,qdot,axis]
  ring

lemma z_axis (r : ℝ) (a : SU2) : z (axis r a) = Local.Z r := by
  unfold z
  simp_rw [x_axis]
  exact integral_su2Haar_mul_right a⁻¹ (fun u => exp (r*SU2.normTrace u))

lemma radial (a b u : SU2) :
    SU2.normTrace (u*a*b⁻¹) + SU2.normTrace (u⁻¹*a*b⁻¹) =
      2*SU2.normTrace (a*b⁻¹)*SU2.normTrace u := by
  rw [mul_assoc,mul_assoc]
  generalize a*b⁻¹ = v
  simp only [SU2.normTrace,Excitation.su2_mul_val,Excitation.su2_inv_val,SU2.qconj,SU2.qmul]
  ring

lemma first_moment (r : ℝ) (a b : SU2) :
    (∫ u, SU2.normTrace (u*b⁻¹)*exp (x (axis r a) u) ∂su2Haar) =
      SU2.normTrace (a*b⁻¹)*Local.J r := by
  let f := fun u : SU2 => SU2.normTrace (u*b⁻¹)*exp (x (axis r a) u)
  have hc : Continuous f :=
    (SU2.continuous_normTrace.comp (continuous_id'.mul continuous_const)).mul (ce _)
  have l := integral_su2Haar_mul_right a f
  have k := integral_su2Haar_inv (fun u => f (u*a))
  have g : Continuous (fun u => f (u*a)) := hc.comp (continuous_id'.mul continuous_const)
  have j : Continuous (fun u : SU2 => f (u⁻¹*a)) := hc.comp (continuous_inv.mul continuous_const)
  have e : (∫ u, f (u*a)+f (u⁻¹*a) ∂su2Haar) =
      2*SU2.normTrace (a*b⁻¹)*Local.J r := by
    unfold Local.J
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    dsimp [f]
    rw [x_axis,x_axis,mul_inv_cancel_right,mul_inv_cancel_right,
      SU2.normTrace_inv,← add_mul,radial,mul_assoc (2*_)]
  rw [integral_add (ci g) (ci j),k,l] at e
  change (∫ u, f u ∂su2Haar) = _
  linarith only [e]

lemma mean_direction (r : ℝ) (a b : SU2) :
    (∫ u, SU2.normTrace (u*b⁻¹)*(amp (axis r a) u*amp (axis r a) u) ∂su2Haar) =
      SU2.normTrace (a*b⁻¹)*Local.tilt r := by
  simp_rw [amp_sq,← mul_div_assoc,integral_div]
  rw [z_axis,first_moment,Local.tilt,mul_div_assoc]

lemma tilt_le (r : ℝ) : Local.tilt r ≤ 1 := by
  have p := zp (axis r 1)
  rw [z_axis] at p
  rw [Local.tilt,div_le_iff₀ p,one_mul]
  exact integral_mono (Local.tilting r).2 (Local.tilting r).1 fun u =>
    mul_le_of_le_one_left (exp_pos _).le (abs_le.mp (SU2.abs_normTrace_le_one _)).2


lemma chord (a b : SU2) :
    qnormSq (a.1-b.1) = 2-2*SU2.normTrace (a*b⁻¹) := by
  rw [← qdot_su2_eq_normTrace_mul_inv]
  have u := qnormSq_su2 a
  have v := qnormSq_su2 b
  simp only [qnormSq,qdot,Pi.sub_apply] at u v ⊢
  linarith

lemma angular_energy (r : ℝ) (a b : SU2) :
    (∫ u, ((amp (axis r a) u*amp (axis r a) u)-(amp (axis r b) u*amp (axis r b) u))*
      (x (axis r a) u-x (axis r b) u) ∂su2Haar) =
      r*qnormSq (a.1-b.1)*Local.tilt r := by
  let f := fun a b u => x (axis r b) u * (amp (axis r a) u*amp (axis r a) u)
  have i (a b) : Integrable (f a b) su2Haar :=
    ci ((cx (axis r b)).mul ((ca (axis r a)).mul (ca (axis r a))))
  have m (a b) : (∫ u, f a b u ∂su2Haar) = r*(SU2.normTrace (a*b⁻¹)*Local.tilt r) := by
    unfold f
    simp_rw [x_axis,mul_assoc,integral_const_mul]
    rw [mean_direction]
  have j (a) : Integrable (fun u => f a a u-f a b u) su2Haar := (i a a).sub (i a b)
  have k : Integrable (fun u => f b b u-f b a u) su2Haar := (i b b).sub (i b a)
  have q : SU2.normTrace (b*a⁻¹) = SU2.normTrace (a*b⁻¹) := by
    rw [← SU2.normTrace_inv (b*a⁻¹),mul_inv_rev,inv_inv]
  calc
    _ = ∫ u, (f a a u-f a b u)+(f b b u-f b a u) ∂su2Haar := by
      apply integral_congr_ae
      filter_upwards with u
      dsimp [f]
      ring
    _ = _ := by
      rw [integral_add (j a) k,integral_sub (i a a) (i a b),integral_sub (i b b) (i b a),
        m,m,m,m,mul_inv_cancel,mul_inv_cancel,SU2.normTrace_one,q,chord]
      ring

theorem angular {I : Type} [Fintype I] (M : Observation SU2 I) {r : ℝ} (hr : 0 ≤ r)
    (a b : SU2) :
    Reveal.dist (reading M (axis r a)) (reading M (axis r b)) ≤
      r/4*qnormSq (a.1-b.1) := by
  let v := axis r a
  let w := axis r b
  have u := ca v
  have t := ca w
  have y := cx v
  have z' := cx w
  have ineq (g : SU2) : 4*(amp v g - amp w g)^2 ≤
      (amp v g*amp v g - amp w g*amp w g)*(x v g-x w g) := by
    have e : x v g-x w g = 2*(log (amp v g)-log (amp w g)) := by
      rw [mul_sub,log_amp,log_amp,show z v = z w by unfold v w; rw [z_axis,z_axis]]
      ring
    rw [e]
    linarith only [Reveal.log_pair (ap v g) (ap w g)]
  have l := integral_mono (μ:=su2Haar)
    (ci (show Continuous (fun g => 4*(amp v g-amp w g)^2) by fun_prop))
    (ci (show Continuous (fun g =>
      (amp v g*amp v g-amp w g*amp w g)*(x v g-x w g)) by fun_prop)) ineq
  rw [integral_const_mul] at l
  have k := l.trans_eq (angular_energy r a b)
  apply (Reveal.data M u t (norm v) (norm w)).trans
  linarith only [k,mul_le_of_le_one_right (mul_nonneg hr (qnormSq_nonneg (a.1-b.1)))
    (tilt_le r)]

end YMMassGap.Opposite.Field
