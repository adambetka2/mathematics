module

public import ym_mass_gap.opposite.angular

/-! Move the external field to a common sphere. The unnormalized
one-link integral has an exact spherical mean formula in field space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

lemma axis_len {r : ℝ} (hr : 0 ≤ r) (a : SU2) : len (axis r a) = r := by
  have e : qnormSq (axis r a) = r^2*qnormSq a.1 := by
    simp only [axis,qnormSq,qdot];ring
  rw [len,e,qnormSq_su2,mul_one,Real.sqrt_sq hr]

lemma axis_exists (v : Vec) : ∃ a : SU2, axis (len v) a = v := by
  rcases (len_nn v).eq_or_lt with h|h
  · refine ⟨1,?_⟩
    have e := len_sq v
    rw [← h] at e
    unfold qnormSq qdot at e
    funext i
    rw [axis,← h,zero_mul]
    fin_cases i <;> norm_num <;> nlinarith
  obtain ⟨a,ha⟩ := direction h
  exact ⟨a,funext fun i => (ha i).symm⟩

lemma cont_axis : Continuous (fun p : ℝ × SU2 => axis p.1 p.2) :=
  continuous_pi fun i => continuous_fst.mul ((continuous_su2_coord i).comp continuous_snd)

lemma compact_ball (R : ℝ) : IsCompact {v | len v ≤ R} := by
  have e : {v | len v ≤ R} = (fun p : ℝ × SU2 => axis p.1 p.2) ''
      (Set.Icc 0 R ×ˢ Set.univ) := by
    ext v
    constructor
    · intro h
      obtain ⟨a,ha⟩ := axis_exists v
      exact ⟨(len v,a),⟨⟨len_nn _,h⟩,Set.mem_univ _⟩,ha⟩
    · rintro ⟨⟨r,a⟩,⟨⟨h,l⟩,_⟩,rfl⟩
      exact (axis_len h a).le.trans l
  rw [e]
  exact (isCompact_Icc.prod isCompact_univ).image cont_axis

lemma step_len (v : Vec) (a : SU2) {r : ℝ} (hr : 0 ≤ r) :
    len (v+axis r a) ≤ len v + r := by
  have e : qnormSq (v+axis r a) = qnormSq v + 2*r*x v a + r^2*qnormSq a.1 := by
    simp only [qnormSq,qdot,Pi.add_apply,axis,x];ring
  rw [qnormSq_su2] at e
  nlinarith only [len_sq v,len_nn v,len_sq (v+axis r a),len_nn (v+axis r a),e,hr,
    mul_le_mul_of_nonneg_left (abs_le.mp (x_abs v a)).2 hr]

lemma boost {r : ℝ} (hr : 0 < r) : 1 < Local.Z r := by
  have h : Continuous (fun u => r*SU2.normTrace u) :=
    SU2.continuous_normTrace.const_mul _
  have g : Continuous (fun u => exp (r*SU2.normTrace u)) := continuous_exp.comp h
  have c : Continuous (fun u => r*SU2.normTrace u+1) := h.add continuous_const
  have e : 0 < ∫ u, exp (r*SU2.normTrace u)-(r*SU2.normTrace u+1) ∂su2Haar := by
    apply cp_pos (a:=1) (g.sub c) (fun u => sub_nonneg.mpr (add_one_le_exp _))
    exact sub_pos.mpr (add_one_lt_exp (by rw [SU2.normTrace_one,mul_one];exact hr.ne'))
  rw [integral_sub (ci g) (ci c),integral_add (ci h) (integrable_const _),
    integral_const_mul,integral_su2Haar_normTrace] at e
  simpa [Local.Z,sub_pos] using e

def raw (f : SU2 → ℝ) (v : Vec) := ∫ u, f u*exp (x v u) ∂su2Haar

variable {f : SU2 → ℝ}
lemma raw_cont (cf : Continuous f) : Continuous (raw f) :=
  cp ((cf.comp continuous_snd).mul (continuous_exp.comp cont_x))

lemma spherical (cf : Continuous f) (v : Vec) (r : ℝ) :
    (∫ a : SU2, raw f (v+axis r a) ∂su2Haar) = raw f v * Local.Z r := by
  have c : Continuous (fun p : SU2 × SU2 => v+axis r p.1) :=
    continuous_const.add (cont_axis.comp (continuous_const.prodMk continuous_fst))
  have g : Continuous (fun p : SU2 × SU2 => f p.2 * exp (x (v+axis r p.1) p.2)) :=
    (cf.comp continuous_snd).mul (continuous_exp.comp (cont_x.comp (c.prodMk continuous_snd)))
  unfold raw
  rw [integral_integral_swap (ci g),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have e (a) : x (v+axis r a) u = x v u + r*SU2.normTrace (a*u⁻¹) := by
    rw [← qdot_su2_eq_normTrace_mul_inv]
    simp only [x,qdot,Pi.add_apply,axis];ring
  simp_rw [e,exp_add,← mul_assoc,integral_const_mul]
  rw [integral_su2Haar_mul_right u⁻¹ (fun y => exp (r*SU2.normTrace y))]
  rfl


theorem maximum (cf : Continuous f) {v : Vec} {R : ℝ} (hv : len v ≤ R)
    (boundary : ∀ a, raw f (axis R a) ≤ 0) : raw f v ≤ 0 := by
  obtain ⟨w,hw,hmax⟩ := (compact_ball R).exists_isMaxOn
    (show {y | len y ≤ R}.Nonempty from ⟨v,hv⟩) (raw_cont cf).continuousOn
  apply (hmax (show v ∈ {y | len y ≤ R} from hv)).trans
  change len w ≤ R at hw
  rcases hw.eq_or_lt with he|hl
  · obtain ⟨a,ha⟩ := axis_exists w
    rw [he] at ha
    rw [← ha]
    exact boundary _
  let r := R-len w
  have pos : 0 < r := sub_pos.mpr hl
  have co : Continuous (fun a => raw f (w+axis r a)) :=
    (raw_cont cf).comp (continuous_const.add (cont_axis.comp
      (continuous_const.prodMk continuous_id')))
  have k : (∫ a : SU2, raw f (w+axis r a) ∂su2Haar) ≤
      ∫ _ : SU2, raw f w ∂su2Haar :=
    integral_mono (ci co) (integrable_const _) fun a =>
      hmax (show len (w+axis r a) ≤ R from
        (step_len w a pos.le).trans (by unfold r;linarith))
  rw [spherical cf,integral_const,probReal_univ,one_smul] at k
  by_contra! p
  exact (lt_mul_of_one_lt_right p (boost pos)).not_ge k

theorem normalized_max (cf : Continuous f) {v : Vec} {R c : ℝ} (hv : len v ≤ R)
    (boundary : ∀ a, raw f (axis R a) / z (axis R a) ≤ c) :
    raw f v / z v ≤ c := by
  have eq (w : Vec) : raw (fun u => f u-c) w = raw f w-c*z w := by
    unfold raw z
    simp_rw [sub_mul]
    rw [integral_sub (ci (show Continuous (fun u => f u*exp (x w u)) from cf.mul (ce w)))
      ((ci (ce w)).const_mul _),integral_const_mul]
  rw [div_le_iff₀ (zp _),← sub_nonpos,← eq]
  apply maximum (f:=fun u => f u-c) (cf.sub continuous_const) hv
  intro a
  rw [eq,sub_nonpos]
  exact (div_le_iff₀ (zp _)).mp (boundary a)

end YMMassGap.Opposite.Field
