module

public import Gromov.Physics.Defect.Estimate
public import Gromov.Physics.Obstruction.Green
public import Gromov.Physics.Transition.Dilation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

def response (F : Expansion) (t r : ℝ) : X →L[ℝ] ℝ :=
  (paired (onB (sym (metricRem F t r))) (onB (sym (stressRem F t r)))).comp values

variable {F : Expansion} {t r : ℝ}

theorem continuous_pair (hf : Regular F) (ht : |t| ≤ 1) (hr : |r| ≤ 1/2) :
    ContinuousOn (metricRem F t r) ball ∧ ContinuousOn (stressRem F t r) ball := by
  have he : ContinuousOn (fun x => remPair F (t,r,x)) ball := by
    intro x hx
    have hh := (smooth (w := (t,r,x)) hf ⟨abs_le.mp ht,abs_le.mp hr,hx⟩).continuousAt
    exact (hh.comp (f := fun y => (t,r,y)) (by fun_prop)).continuousWithinAt
  exact ⟨he.fst, he.snd⟩

theorem response_integral (hf : Regular F) (ht : |t| ≤ 1) (hr : |r| ≤ 1/2) (h k : Test) :
    response F t r (test h k) = ∫ x in unitBall,
      ((∑ i, ∑ j, field h x i j * metricRem F t r x i j) +
       (∑ i, ∑ j, field k x i j * stressRem F t r x i j)) := by
  rw [response, ContinuousLinearMap.comp_apply, values_test, paired_integral]
  obtain ⟨ha,hb⟩ := continuous_pair hf ht hr
  refine integral_congr_ae ?_
  filter_upwards [embedL2B_coeFn h, embedL2B_coeFn k,
    onB_ae (sym_cont ha), onB_ae (sym_cont hb)] with x he hf hg hh
  rw [he,hf,hg,hh,sym,sym,sym_pair,sym_pair]
  rfl

theorem on_test (hf : Regular F) (hc : Cancels F)
    (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/2) (h k : Test) :
    pairing F t r (L t r (test h k)) = r^3 * response F t r (test h k) := by
  obtain ⟨A,ha,hs,agr,he,hd⟩ := Transition.extended t hr hr'
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  have hn := hf.lapse t r
  have hv := hf.shift t r
  rw [pairing,measure_integral hn.continuous hv.continuous
      (b := linMomentum flatMetric A (field h) (field k))
      (agr h k).1 (agr h k).2, ball_green A ha hs h k _ _ hn hv,
      response_integral hf ht hb, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  have hadj := factor t hf hc (in_chart hb (unitBall_subset_closedBallE_one hx)) (he x hx) (hd x hx)
  have h₁ : adjEinsteinH flatMetric A (N F t r) (V F t r) x = r^3 • metricRem F t r x :=
    congrArg Prod.fst hadj
  have h₂ : adjEinsteinK flatMetric A (N F t r) (V F t r) x = r^3 • stressRem F t r x :=
    congrArg Prod.snd hadj
  simp only [h₁,h₂,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_left_comm _ (r^3)]

theorem weak (hf : Regular F) (hc : Cancels F)
    (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/2) (v : X) :
    pairing F t r (L t r v) = r^3 * response F t r v := by
  have hd : DenseRange (fun p : Test × Test => test p.1 p.2) :=
    (denseRange_embedH02 (V := Sym2Tensor)).prodMap (denseRange_embedH01 (V := Sym2Tensor))
  have he : (pairing F t r ∘ L t r) ∘ (fun p : Test × Test => test p.1 p.2) =
      (fun z => r^3 * response F t r z) ∘ (fun p : Test × Test => test p.1 p.2) :=
    funext fun p => on_test hf hc ht hr hr' p.1 p.2
  exact congrFun (hd.equalizer ((pairing F t r).continuous.comp (L t r).continuous)
    (continuous_const.mul (response F t r).continuous) he) v

end Gromov.Physics.Defect
