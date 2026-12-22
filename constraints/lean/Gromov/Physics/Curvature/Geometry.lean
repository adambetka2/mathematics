module

public import Gromov.Physics.Curvature.Deviation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology

open Filter

def rest := WeakConstraint.extend ι (value deviation)
def actual (x : X) := tensor x + rest x

def Known (x : X) (y : Out) : Prop :=
  ∀ v : ℕ → Tests, Tendsto (fun n => ι (v n)) atTop (𝓝 x) →
    ∃ z : ℕ → Out, Tendsto z atTop (𝓝 y) ∧ ∀ᶠ n in atTop,
      (∀ a ∈ ball, IsMetricAt (flatMetric + field (v n).1) a) ∧
      (z n : E → ℝ) =ᵐ[μB] (fun a => Gromov.Physics.riemann (flatMetric + field (v n).1) a 0 1 0 1)

theorem Known.unique {x : X} {y z : Out} (hy : Known x y) (hz : Known x z) : y = z := by
  obtain ⟨v,hv⟩ := WeakConstraint.approximation WeakConstraint.dense x
  obtain ⟨u,hu,hu'⟩ := hy v hv
  obtain ⟨w,hw,hw'⟩ := hz v hv
  refine tendsto_nhds_unique (hu.congr' ?_) hw
  filter_upwards [hu',hw'] with n hn hm
  exact Lp.ext (hn.2.trans hm.2.symm)

structure Valid (δ A : ℝ) : Prop where
  pos : 0 < δ
  coeff : 0 < A
  diff : WeakConstraint.Estimate ι (value deviation) δ A
  good : ∀ v, ‖ι v‖ ≤ δ → Good deviation v
  metric : ∀ v, ‖ι v‖ < δ → ∀ x ∈ ball, IsMetricAt (flatMetric + field v.1) x

theorem valid : ∃ δ A, Valid δ A := by
  obtain ⟨a,A,ha,hA,hg,he⟩ := estimate
  obtain ⟨b,B,hb,_,h⟩ := WeakConstraint.uniform
  refine ⟨min a b,A,by positivity,hA,fun _ _ hv hw =>
    he _ _ (hv.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)),
    fun _ hv => hg _ (hv.trans (min_le_left _ _)),fun v hv => ?_⟩
  exact ((h 0 0 (by simp) (by norm_num)).test (v := v)
    (lt_of_lt_of_le hv (min_le_right _ _))).1

namespace Valid
variable {δ A : ℝ} (h : Valid δ A) {x y : X}
include h

theorem graph (hx : ‖x‖ < δ) :
    WeakConstraint.Graph ι (value deviation) x (rest x) :=
  WeakConstraint.graph h.coeff WeakConstraint.dense h.diff x hx

theorem bound (hx : ‖x‖ < δ) (hy : ‖y‖ < δ) :
    ‖rest x - rest y‖ ≤ A * max ‖x‖ ‖y‖ * ‖x-y‖ :=
  WeakConstraint.Graph.compare h.diff hx hy (h.graph hx) (h.graph hy)

theorem test {v : Tests} (hv : ‖ι v‖ < δ) : rest (ι v) = value deviation v :=
  WeakConstraint.Graph.unique h.diff hv (h.graph hv) (WeakConstraint.Graph.test v)

theorem zero : actual 0 = 0 := by
  have he := h.test (v := 0) (by rw [ι,Sobolev.insert_zero,norm_zero]; exact h.pos)
  rw [ι,Sobolev.insert_zero,zero_value (by simp [deviation,Dilation.residual] : deviation 0 = 0)] at he
  rw [actual,map_zero,he,add_zero]

theorem continuous (hx : ‖x‖ < δ) : ContinuousAt actual x := by
  apply tensor.continuous.continuousAt.add
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z => A * max ‖z‖ ‖x‖ * ‖z-x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z => A * max ‖z‖ ‖x‖ * ‖z-x‖) := by fun_prop
    simpa using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  exact h.bound hz hx

theorem known (hx : ‖x‖ < δ) : Known x (actual x) := by
  intro v hv
  refine ⟨_,(h.continuous hx).tendsto.comp hv,?_⟩
  filter_upwards [hv.norm.eventually (gt_mem_nhds hx)] with n hn
  have hm := h.metric _ hn
  refine ⟨hm,?_⟩
  change (actual (ι (v n)) : E → ℝ) =ᵐ[μB] _
  rw [actual,tensor_test,h.test hn]
  filter_upwards [Lp.coeFn_add (value lin (v n)) (value deviation (v n)),
    coe (lin_good (v n)),coe (h.good (v n) (le_of_lt hn)),
    ae_restrict_mem unitBall_measurableSet] with z h1 h2 h3 hz
  rw [h1,Pi.add_apply,h2,h3]
  exact agree _ (hm _ (unitBall_subset_closedBallE_one hz))

end Valid

end Gromov.Physics.Curvature
