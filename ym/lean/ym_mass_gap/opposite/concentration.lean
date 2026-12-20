module

public import ym_mass_gap.opposite.innovation

/-! The exact one-link Wilson distribution concentrates in the direction
of its external field. The estimate includes the opposite hemisphere. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

abbrev Vec := Fin 4 → ℝ
def len (v : Vec) := √(qnormSq v)
def x (v : Vec) (u : SU2) := qdot u.1 v
def z (v : Vec) := ∫ u, exp (x v u) ∂su2Haar
def amp (v : Vec) (u : SU2) := √(exp (x v u)/z v)

lemma len_sq (v : Vec) : len v ^ 2 = qnormSq v := Real.sq_sqrt (qnormSq_nonneg _)
lemma len_nn (v : Vec) : 0 ≤ len v := Real.sqrt_nonneg _
lemma x_abs (v : Vec) (u : SU2) : |x v u| ≤ len v := by
  apply Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _) |>.mpr
  rw [sq_abs]
  simpa only [x,qnormSq_su2,one_mul] using qdot_sq_le u.1 v

lemma cx (v : Vec) : Continuous (x v) := continuous_qdot_su2 _
lemma ce (v : Vec) : Continuous (fun u => exp (x v u)) := continuous_exp.comp (cx v)
lemma ca (v : Vec) : Continuous (amp v) := ((ce v).div_const _).sqrt
lemma zp (v : Vec) : 0 < z v :=
  cp_pos (a := 1) (ce v) (fun _ => (exp_pos _).le) (exp_pos _)
lemma ap (v : Vec) (u : SU2) : 0 < amp v u :=
  Real.sqrt_pos.mpr (div_pos (exp_pos _) (zp _))
lemma amp_sq (v : Vec) (u : SU2) : amp v u * amp v u = exp (x v u)/z v := by
  rw [← sq,amp,Real.sq_sqrt (div_pos (exp_pos _) (zp _)).le]
lemma norm (v : Vec) : dot su2Haar (amp v) (amp v) = 1 := by
  simp_rw [dot,amp_sq,integral_div]
  exact div_self (zp v).ne'
lemma log_amp (v : Vec) (u : SU2) : 2*log (amp v u) = x v u - log (z v) := by
  rw [amp,Real.log_sqrt (div_pos (exp_pos _) (zp _)).le,log_div (exp_pos _).ne' (zp v).ne',
    log_exp]
  ring

lemma back {r a : ℝ} (h : |a| ≤ r) :
    r*((r-a)*exp a) ≤ (r^2-a^2)*exp a + r*exp (-a) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hr := (abs_nonneg _).trans h
  rcases le_total 0 a with p|p
  · linarith only [mul_nonneg (mul_nonneg p (sub_nonneg.mpr hu)) (exp_pos a).le,
      mul_nonneg hr (exp_pos (-a)).le]
  have e : -2*a*exp a ≤ exp (-a) := by
    have q := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*a)) (exp_pos a).le
    rw [← exp_add,show -2*a+a = -a by ring] at q
    linarith [exp_pos a]
  linarith only [mul_le_mul_of_nonneg_left e hr,
    mul_nonneg (mul_nonneg (neg_nonneg.mpr p) (by linarith : 0 ≤ r+a)) (exp_pos a).le]

lemma antipode (v : Vec) : (∫ u, exp (-x v u) ∂su2Haar) = z v := by
  have h := integral_su2Haar_mul_left SU2.negOne (fun u => exp (x v u))
  have a (u) : x v (SU2.negOne * u) = -x v u := by
    simp only [x,qdot,SU2.negOne_mul_coord];ring
  simp_rw [a] at h
  exact h

theorem concentrate (v : Vec) :
    (∫ u, (len v-x v u)*exp (x v u) ∂su2Haar) ≤ 4*z v := by
  have a := cx v
  have b := ce v
  have c : Continuous (fun u => exp (-x v u)) := continuous_exp.comp a.neg
  have f : Continuous (fun u => (len v-x v u)*exp (x v u)) := by fun_prop
  have g : Continuous (fun u => (len v^2-(x v u)^2)*exp (x v u)) := by fun_prop
  rcases (len_nn v).eq_or_lt with hz|hz
  · have eq (u : SU2) : x v u = 0 := abs_nonpos_iff.mp ((x_abs v u).trans_eq hz.symm)
    simp only [eq,← hz,sub_zero,zero_mul,integral_zero]
    exact mul_nonneg (by norm_num) (zp v).le
  have e := integral_mono (μ:=su2Haar)
    (ci (show Continuous (fun u => len v*((len v-x v u)*exp (x v u))) by fun_prop))
    (ci (show Continuous (fun u => (len v^2-(x v u)^2)*exp (x v u) + len v * exp (-x v u))
      by fun_prop)) (fun u => back (x_abs v u))
  have j := su2_single_link_schwinger_dyson 1 v
  simp only [one_mul] at j
  have bound : (∫ u, x v u * exp (x v u) ∂su2Haar) ≤ len v*z v := by
    unfold z
    rw [← integral_const_mul]
    exact integral_mono (ci (a.mul b)) (ci (b.const_mul _)) fun u =>
      mul_le_mul_of_nonneg_right (abs_le.mp (x_abs v u)).2 (exp_pos _).le
  rw [integral_const_mul,integral_add (ci g) ((ci c).const_mul _),
    integral_const_mul,antipode,len_sq] at e
  change (∫ u, (qnormSq v - (x v u)^2)*exp (x v u) ∂su2Haar) =
    3*(∫ u, x v u * exp (x v u) ∂su2Haar) at j
  apply le_of_mul_le_mul_left _ hz
  linarith only [j,e,bound]

end YMMassGap.Opposite.Field
