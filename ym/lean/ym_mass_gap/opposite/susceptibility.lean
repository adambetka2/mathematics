module

public import ym_mass_gap.opposite.concentration

/-! A uniform one-link estimate in the external field. No lower bound
on either staple length is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {v w : Vec} {I : Type} [Fintype I]

lemma x_sub (v w : Vec) (u : SU2) : x (v-w) u = x v u - x w u := by
  simp only [x,qdot,Pi.sub_apply]
  ring

lemma direction {v : Vec} (h : 0 < len v) : ∃ a : SU2, ∀ i, v i = len v * a.1 i := by
  let a := fun i => v i / len v
  have ha : qnormSq a = 1 := by
    have e : qnormSq a = qnormSq v / len v ^ 2 := by
      simp only [a,qnormSq,qdot,div_mul_div_comm,← add_div,sq]
    rw [e,← len_sq,div_self (by positivity)]
  have u : a 0^2+a 1^2+a 2^2+a 3^2 = 1 := by simpa only [sq,qnormSq,qdot] using ha
  exact ⟨⟨a,u⟩,fun i => (mul_div_cancel₀ (v i) h.ne').symm⟩

lemma centered (a : SU2) (ha : ∀ i, v i = len v*a.1 i) (d : Vec) (u : SU2) :
    len v * (x d u-x d a)^2 ≤ 2*qnormSq d*(len v-x v u) := by
  have e : x d u-x d a = qdot (u.1-a.1) d := by
    simp only [x,qdot,Pi.sub_apply];ring
  have q : qnormSq (u.1-a.1) = 2-2*qdot u.1 a.1 := by
    have n := qnormSq_su2 u
    have m := qnormSq_su2 a
    simp only [qnormSq,qdot,Pi.sub_apply] at n m ⊢
    linarith
  have r : x v u = len v*qdot u.1 a.1 := by
    simp only [x,qdot,ha];ring
  rw [e,r]
  have z := mul_le_mul_of_nonneg_left (qdot_sq_le (u.1-a.1) d) (len_nn v)
  rw [q] at z
  linarith only [z]

lemma second (a : SU2) (ha : ∀ i, v i = len v*a.1 i)
    (small : qnormSq (v-w) ≤ len v) (u : SU2) :
    len v * (x (v-w) u-x (v-w) a)^2 ≤
      4*qnormSq (v-w)*(len w-x w u+1) := by
  have e : x v a = len v := by
    have q : x v a = len v * qnormSq a.1 := by simp only [x,qnormSq,qdot,ha];ring
    rw [q,qnormSq_su2,mul_one]
  let d := x (v-w) u-x (v-w) a
  have t : len v-x v u ≤ len w-x w u-d := by
    dsimp [d]
    rw [x_sub,x_sub,e]
    linarith only [(abs_le.mp (x_abs w a)).2]
  have s : 4*(len v-x v u) ≤ 4*(len w-x w u+1)+d^2 := by
    linarith only [t,sq_nonneg (d+2)]
  have b := mul_le_mul_of_nonneg_left s (qnormSq_nonneg (v-w))
  have c := mul_le_mul_of_nonneg_right small (sq_nonneg d)
  have f := centered a ha (v-w) u
  unfold d at b c
  linarith only [b,c,f]

lemma concentration (v : Vec) :
    (∫ u, (len v-x v u) * (amp v u*amp v u) ∂su2Haar) ≤ 4 := by
  simp_rw [amp_sq,← mul_div_assoc,integral_div]
  exact (div_le_iff₀ (zp v)).mpr (concentrate v)

def reading (M : Observation SU2 I) (v : Vec) := M.mix su2Haar (amp v) (amp v)

theorem shift (M : Observation SU2 I) (v w : Vec) (k : ℝ) :
    8*Reveal.dist (reading M v) (reading M w) ≤
      ∫ u, (amp v u*amp v u+amp w u*amp w u)*(x (v-w) u-k)^2 ∂su2Haar := by
  let c := k + log (z w)-log (z v)
  have h (u : SU2) : 2*(log (amp v u)-log (amp w u)) = x (v-w) u-k+c := by
    rw [mul_sub,log_amp,log_amp,x_sub]
    unfold c
    ring
  have eq : (∫ u, (amp v u*amp v u-amp w u*amp w u)*c ∂su2Haar) = 0 := by
    have i (d : Vec) : Integrable (fun u => amp d u*amp d u) su2Haar := ci ((ca d).mul (ca d))
    rw [integral_mul_const,integral_sub (i v) (i w)]
    change (dot su2Haar (amp v) (amp v) - dot su2Haar (amp w) (amp w))*c = _
    rw [norm,norm,sub_self,zero_mul]
  exact (mul_le_mul_of_nonneg_left (Reveal.data M (ca v) (ca w) (norm v) (norm w))
    (by norm_num : (0:ℝ) ≤ 8)).trans
    (Reveal.offset_bound (ca v) (ca w) ((cx (v-w)).sub continuous_const) continuous_const
      (ap v) (ap w) h eq)


lemma sq_integrable (v : Vec) : Integrable (fun u => amp v u*amp v u) su2Haar :=
  ci ((ca v).mul (ca v))

lemma budget (v : Vec) :
    (∫ u, (len v-x v u+1)*(amp v u*amp v u) ∂su2Haar) ≤ 5 := by
  have a := cx v
  have b := ca v
  have i : Integrable (fun u => (len v-x v u)*(amp v u*amp v u)) su2Haar := ci (by fun_prop)
  simp_rw [add_mul,one_mul]
  rw [integral_add i (sq_integrable v)]
  have n : (∫ u, amp v u*amp v u ∂su2Haar) = 1 := norm v
  linarith only [n,concentration v]

theorem weak (M : Observation SU2 I) (small : qnormSq (v-w) ≤ len v)
    (hv : 0 < len v) :
    len v * Reveal.dist (reading M v) (reading M w) ≤ 7/2*qnormSq (v-w) := by
  obtain ⟨a,ha⟩ := direction hv
  let d := v-w
  let F (u : SU2) := (amp v u*amp v u+amp w u*amp w u)*(x d u-x d a)^2
  let G (u : SU2) := (len v-x v u)*(amp v u*amp v u)
  let H (u : SU2) := (len w-x w u+1)*(amp w u*amp w u)
  have e (u : SU2) : len v*F u ≤ 2*qnormSq d*G u + 4*qnormSq d*H u := by
    have e₁ := mul_le_mul_of_nonneg_right (centered a ha d u) (mul_self_nonneg (amp v u))
    have e₂ := mul_le_mul_of_nonneg_right (second a ha small u) (mul_self_nonneg (amp w u))
    dsimp [F,G,H,d] at *
    linarith only [e₁,e₂]
  have c := ca v
  have c' := ca w
  have l := cx v
  have l' := cx w
  have l'' := cx d
  have i : Integrable F su2Haar := ci (by unfold F; fun_prop)
  have j : Integrable G su2Haar := ci (by unfold G; fun_prop)
  have k : Integrable H su2Haar := ci (by unfold H; fun_prop)
  have h := integral_mono (i.const_mul _) (show Integrable
    (fun u => 2*qnormSq d*G u + 4*qnormSq d*H u) su2Haar from
      (j.const_mul _).add (k.const_mul _)) e
  rw [integral_add (j.const_mul _) (k.const_mul _)] at h
  simp_rw [integral_const_mul] at h
  have u := mul_le_mul_of_nonneg_left (concentration v) (qnormSq_nonneg d)
  have y := mul_le_mul_of_nonneg_left (budget w) (qnormSq_nonneg d)
  have m := mul_le_mul_of_nonneg_left (shift M v w (x d a)) hv.le
  unfold F G H d at h
  unfold d at u y m
  linarith only [h,u,y,m]

theorem ceiling (M : Observation SU2 I) (v w : Vec) :
    Reveal.dist (reading M v) (reading M w) ≤ 2 := by
  unfold reading
  rw [Reveal.sum_dist (M.nn_mix _ _) (M.nn_mix _ _),M.sum_mix _ (ca v) (ca v),
    M.sum_mix _ (ca w) (ca w),norm,norm]
  have b : 0 ≤ ∑ i, √(M.mix su2Haar (amp v) (amp v) i)*√(M.mix su2Haar (amp w) (amp w) i) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem uniform (M : Observation SU2 I) (v w : Vec) :
    len v * Reveal.dist (reading M v) (reading M w) ≤ 7/2*qnormSq (v-w) := by
  rcases (len_nn v).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (by norm_num) (qnormSq_nonneg _)
  rcases le_total (qnormSq (v-w)) (len v) with e|e
  · exact weak M e h
  linarith only [mul_le_mul_of_nonneg_left (ceiling M v w) h.le,e,h]

theorem crude (M : Observation SU2 I) (v w : Vec) :
    Reveal.dist (reading M v) (reading M w) ≤ qnormSq (v-w)/4 := by
  have s := shift M v w 0
  have g : Integrable (fun u => amp v u*amp v u + amp w u*amp w u) su2Haar :=
    (sq_integrable v).add (sq_integrable w)
  have c := ca v
  have c' := ca w
  have e := cx (v-w)
  have h := integral_mono (μ:=su2Haar) (ci (show Continuous (fun u =>
    (amp v u*amp v u+amp w u*amp w u)*(x (v-w) u-0)^2) by fun_prop))
    (g.mul_const (qnormSq (v-w))) (fun u => by
      dsimp only
      apply mul_le_mul_of_nonneg_left _ (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      rw [sub_zero]
      simpa only [x,qnormSq_su2,one_mul] using qdot_sq_le u.1 (v-w))
  rw [integral_mul_const,integral_add (sq_integrable v) (sq_integrable w)] at h
  have n (a : Vec) : (∫ u, amp a u * amp a u ∂su2Haar) = 1 := norm a
  rw [n,n] at h
  linarith only [s,h]

end YMMassGap.Opposite.Field
