module

public import ym_mass_gap.opposite.relay

/-! A quantitative common component for fields away from the outer shell.
The first spherical moment controls the derivative of any supporting
functional regardless of the observation or alphabet size. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {f : SU2 → ℝ}

def component (d u : SU2) := SU2.normTrace (u*d⁻¹)

lemma cc (d : SU2) : Continuous (component d) :=
  SU2.continuous_normTrace.comp (continuous_id'.mul continuous_const)

lemma raw_derivative (cf : Continuous f) (d : SU2) (t : ℝ) :
    HasDerivAt (fun s => raw f (axis s d))
      (raw (fun u => f u * component d u) (axis t d)) t := by
  let F (s : ℝ) (u : SU2) := f u*exp (s*component d u)
  let G (s : ℝ) (u : SU2) := f u*component d u*exp (s*component d u)
  have hc : Continuous (Function.uncurry G) :=
    ((cf.comp continuous_snd).mul ((cc d).comp continuous_snd)).mul
      ((continuous_fst.mul ((cc d).comp continuous_snd)).rexp)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X:=SU2))).exists_bound_of_continuousOn
    hc.continuousOn
  have cF (s) : Continuous (F s) := cf.mul (continuous_const.mul (cc d)).rexp
  have cG : Continuous (G t) := hc.comp (continuous_const.prodMk continuous_id')
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=su2Haar) (F:=F) (F':=G) (bound:=fun _ => B) (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (cF s).aestronglyMeasurable) (ci (cF t))
    cG.aestronglyMeasurable (Eventually.of_forall fun u s hs => hB (s,u) ⟨hs,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun u s _ => by
      simpa [F,G,mul_assoc,mul_comm,mul_left_comm] using
        ((((hasDerivAt_id' s).mul_const (component d u)).exp).const_mul (f u)))
  simp only [raw,x_axis]
  exact h.2

lemma spherical_gradient (cf : Continuous f) (d : SU2) (v : Vec) (r : ℝ) :
    (∫ a : SU2, component d a*raw f (v+axis r a) ∂su2Haar) =
      raw (fun u => f u*component d u) v * Local.J r := by
  have c : Continuous (fun p : SU2 × SU2 => v+axis r p.1) :=
    continuous_const.add (cont_axis.comp (continuous_const.prodMk continuous_fst))
  have g : Continuous (fun p : SU2 × SU2 =>
      component d p.1*(f p.2 * exp (x (v+axis r p.1) p.2))) :=
    ((cc d).comp continuous_fst).mul ((cf.comp continuous_snd).mul
      (continuous_exp.comp (cont_x.comp (c.prodMk continuous_snd))))
  unfold raw
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (ci g),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have eq (a : SU2) :
      component d a*(f u*exp (x (v+axis r a) u)) =
        (f u*exp (x v u))*(SU2.normTrace (a*d⁻¹)*exp (x (axis r u) a)) := by
    have e : x (v+axis r a) u = x v u + x (axis r u) a := by
      simp only [x,qdot,Pi.add_apply,axis];ring
    rw [e,exp_add]
    unfold component
    ring
  simp_rw [eq,integral_const_mul,first_moment]
  unfold component
  ring


theorem gradient_bound (cf : Continuous f) {v : Vec} {R : ℝ} (hv : len v + 2 ≤ R)
    (boundary : ∀ a, raw f (axis R a) ≤ 0) (d : SU2) :
    raw (fun u => f u * component d u) v + 3*raw f v ≤ 0 := by
  have p := maximum cf (v:=v) (by linarith : len v ≤ R) boundary
  have ct : Continuous (fun a => raw f (v+axis 2 a)) :=
    (raw_cont cf).comp (continuous_const.add
      (cont_axis.comp (continuous_const.prodMk continuous_id')))
  have k := integral_mono (μ:=su2Haar) (ci ((cc d).mul ct)) (ci ct.neg) (fun a => by
    change component d a * raw f (v + axis 2 a) ≤ -raw f (v + axis 2 a)
    have h := maximum cf ((step_len v a (by norm_num : (0:ℝ) ≤ 2)).trans hv) boundary
    have q : -1 ≤ component d a := (abs_le.mp (SU2.abs_normTrace_le_one _)).1
    nlinarith)
  simp only [Pi.neg_apply,Pi.mul_apply] at k
  rw [spherical_gradient cf,integral_neg,spherical cf] at k
  have j := Local.tilt_aux
  have l : 1 < Local.Z 2 := boost (by norm_num)
  apply nonpos_of_mul_nonpos_left _ (show 0 < Local.J 2 by linarith)
  nlinarith only [k,mul_le_mul_of_nonpos_left j p]

theorem harnack (cf : Continuous f) {v : Vec} {R : ℝ} (hv : len v + 2 ≤ R)
    (boundary : ∀ a, raw f (axis R a) ≤ 0) :
    raw f v ≤ exp (-(3*len v))*raw f 0 := by
  obtain ⟨d,hd⟩ := axis_exists v
  let F (t : ℝ) := exp (3*t)*raw f (axis t d)
  have der (t : ℝ) : HasDerivAt F
      (exp (3*t)*3*raw f (axis t d) +
        exp (3*t)*raw (fun u => f u * component d u) (axis t d)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul 3).exp.fun_mul (raw_derivative cf d t))
  have ant : AntitoneOn F (Icc 0 (len v)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have e := interior_subset ht
    have u := gradient_bound cf (v:=axis t d) (R:=R)
      (by rw [axis_len e.1]; linarith [e.2]) boundary d
    rw [(der t).deriv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (exp_pos (3*t)).le u]
  have z := ant (left_mem_Icc.mpr (len_nn v)) (right_mem_Icc.mpr (len_nn v)) (len_nn v)
  have zero : axis 0 d = 0 := by ext; simp [axis]
  simp only [F,zero,mul_zero,exp_zero,one_mul,hd] at z
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact z


variable {I : Type} [Fintype I]

lemma z_zero : z 0 = 1 := by simp [z,x,qdot]

theorem support_margin (M : Observation SU2 I) {v : Vec} {R c : ℝ} (hv : len v + 2 ≤ R)
    (l : StrongDual ℝ (I → ℝ)) (bd : ∀ a, l (reading M (axis R a)) ≤ c) :
    l (reading M v)-c ≤ exp (-(4*R))*(l (reading M 0)-c) := by
  obtain ⟨f,cf,eq⟩ := linear_test M l
  let g := fun u => f u-c
  have e (w : Vec) : raw g w = raw f w-c*z w := by
    unfold raw g z
    simp_rw [sub_mul]
    rw [integral_sub (ci (show Continuous (fun u => f u*exp (x w u)) from cf.mul (ce w)))
      ((ci (ce w)).const_mul _),integral_const_mul]
  have bd' (a) : raw g (axis R a) ≤ 0 := by
    rw [e,sub_nonpos]
    exact (div_le_iff₀ (zp _)).mp ((eq _).symm.trans_le (bd a))
  have p := harnack (cf.sub continuous_const) hv bd'
  have nz : len (0:Vec) = 0 := by simp [len,qnormSq,qdot]
  have ng := maximum (cf.sub continuous_const) (v:=0) (R:=R)
    (by linarith [len_nn v]) bd'
  have zup : z v ≤ exp (len v) := by
    have u := integral_mono (μ:=su2Haar) (ci (ce v)) (integrable_const (exp (len v)))
      (fun a => exp_le_exp.mpr (abs_le.mp (x_abs v a)).2)
    simpa [z] using u
  have q : exp (-(4*R))*z v ≤ exp (-(3*len v)) := by
    apply (mul_le_mul_of_nonneg_left zup (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  have r := p.trans (mul_le_mul_of_nonpos_right q ng)
  change raw g v ≤ _ * raw g 0 at r
  rw [e,e,z_zero,mul_one] at r
  rw [eq,eq,z_zero,div_one,sub_le_iff_le_add,div_le_iff₀ (zp _)]
  linarith only [r]

theorem common_component (M : Observation SU2 I) {v : Vec} {R : ℝ} (hv : len v + 2 ≤ R) :
    ∃ p ∈ convexHull ℝ (range fun a => reading M (axis R a)),
      reading M v = (1-exp (-(4*R))) • p + exp (-(4*R)) • reading M 0 := by
  let r := exp (-(4*R))
  have h : 0 < 1-r := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [len_nn v]))
  let p := (1-r)⁻¹ • (reading M v-r • reading M 0)
  refine ⟨p,?_,?_⟩
  · have c : Continuous (fun a => reading M (axis R a)) :=
      continuous_pi fun i => (cont_reading M i).comp
        (cont_axis.comp (continuous_const.prodMk continuous_id'))
    by_contra disjoint
    obtain ⟨l,u,bound,gt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (hull_compact c).isClosed disjoint
    have w := support_margin M hv l (c:=u)
      (fun a => (bound _ (subset_convexHull ℝ _ (mem_range_self a))).le)
    unfold p at gt
    rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,lt_inv_mul_iff₀ h] at gt
    unfold r at gt
    linarith
  · change reading M v = (1-r) • p + r • reading M 0
    rw [show p = _ from rfl,smul_inv_smul₀ h.ne',sub_add_cancel]

end YMMassGap.Opposite.Field
