module

public import Gromov.Physics.Sobolev.LocalResult
public import Gromov.Physics.Obstruction.Pair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Nash Einstein.Augmented

def geometric (t r : ℝ) (v : Tests) :=
  einsteinMap (flatMetric + field v.1) (second t r + field v.2)

def tangent (t r : ℝ) (v : Tests) :=
  linEinstein flatMetric (second t r) (field v.1) (field v.2)

def Valid (t r : ℝ) (v : Tests) : Prop :=
  ∀ x ∈ ball, base t r x + perturb v x ∈ domain3

variable {t r : ℝ} {x : E} {v : Tests}

theorem symmetric (v : Test) (x : E) : IsSymm (field v x) := (v.1 x).symm

theorem k_symmetric (t r : ℝ) (v : Test) (x : E) : IsSymm ((second t r + field v) x) := by
  intro i j
  change r * vacK3 t (r • x) i j + field v x i j = r * vacK3 t (r • x) j i + field v x j i
  rw [vacK3_symm t _ i j,symmetric v x i j]

theorem sum_jet (t : ℝ) (hr : |r| ≤ 1/2) (v : Tests) (hx : x ∈ ball) :
    Gromov.Targets.jet 2 (fun y => ((flatMetric + field v.1) y, (second t r + field v.2) y)) x =
      base t r x + perturb v x :=
  Gromov.Nash.jet_add ((flatMetric_isMetric.atPt x).contDiffAt.prodMk (second_smooth t hr hx))
    (smooth_pair v).contDiffAt 2

theorem metric (hr : |r| ≤ 1/2) (hv : Valid t r v) (hx : x ∈ ball) :
    IsMetricAt (flatMetric + field v.1) x := by
  have hh := hv x hx
  rw [← sum_jet _ hr _ hx] at hh
  have hg := flatMetric_isMetric.1.add (smooth_field v.1)
  have hk := (second_smooth t hr hx).add (smooth_field v.2).contDiffAt
  refine isMetricAt_of_jet_mem (r := 2) (Reg.of_global hg) ?_ ?_
  · rw [← fstJet_jet 2 (g := flatMetric + field v.1) hg.contDiffAt hk]
    exact hh
  · apply Filter.Eventually.of_forall
    intro y
    apply (symmDefectCLM_eq_zero_iff _).mpr
    intro i j
    exact congrArg₂ (·+·) ((flatMetric_isMetric.atPt y).symm i j) (symmetric v.1 y i j)

theorem derivative (t : ℝ) (hr : |r| ≤ 1/2) (v : Tests) (hx : x ∈ ball) :
    fderiv ℝ Φ (base t r x) (perturb v x) = tangent t r v x := by
  have hs : IsSymm (second t r x) := fun i j =>
    congrArg (r*·) (vacK3_symm t (r • x) i j)
  exact einsteinOp_dval (flatMetric_isMetric.atPt _) (second_smooth t hr hx) hs
    (Reg.of_global (smooth_field v.1)) (Filter.Eventually.of_forall (symmetric v.1))
    (Reg.of_global (smooth_field v.2))

theorem exact_remainder (hr : |r| ≤ 1/2) (hv : Valid t r v) (hx : x ∈ ball) :
    rem t r v x = geometric t r v x - tangent t r v x := by
  unfold rem Dilation.residual
  rw [derivative t hr v hx,← sum_jet _ hr _ hx]
  have h0 : Φ (base t r x) = 0 := vacuum t hr hx
  rw [h0,sub_zero]
  exact congrArg (· - tangent t r v x) (einsteinOp_eval (metric hr hv hx)
    ((second_smooth t hr hx).add (smooth_field v.2).contDiffAt))

theorem rem_continuous (hr : |r| ≤ 1/2) (hv : Valid t r v) :
    ContinuousOn (rem t r v) ball := by
  intro x hx
  have hb : ContinuousAt (base t r) x :=
    (Gromov.Targets.jet_smooth ((flatMetric_isMetric.atPt x).contDiffAt.prodMk (second_smooth t hr hx)) 2).continuousAt
  have hp : ContinuousAt (perturb v) x := (Gromov.Targets.jet_smooth (smooth_pair v).contDiffAt 2).continuousAt
  have hc {z : Data 3} (hz : z ∈ domain3) : ContDiffAt ℝ ∞ Φ z :=
    (einsteinOp 3).smooth.contDiffAt ((einsteinOp 3).isOpen.mem_nhds hz)
  have ha := hc (base_dom t hr hx)
  exact (((((hc (hv x hx)).continuousAt.comp (f := base t r + perturb v) (hb.add hp)).sub (ha.continuousAt.comp hb))).sub
    (((ha.fderiv_right (m := ∞) (by simp)).continuousAt.comp hb).clm_apply hp)).continuousWithinAt

end Gromov.Physics.Sobolev
