module

public import Gromov.Physics.Curvature.Geometry

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology
open Gromov.Targets

def op : GenOp 3 2 (Pair 3) ℝ where
  dom := domain3
  F := read
  isOpen := (einsteinOp 3).isOpen
  smooth := regular

theorem palatini (v : Tests) (x : E) :
    lin (perturb v x) =
      pderiv 0 (fun y => deltaChristoffel flatMetric (field v.1) y 0 1 1) x -
      pderiv 1 (fun y => deltaChristoffel flatMetric (field v.1) y 0 0 1) x := by
  let f (y : E) := (flatMetric y,zeroExtrinsic y)
  have hg := flatMetric_isMetric.atPt x
  have hh : Reg (field v.1) x := Reg.of_global (smooth_field _)
  have hs : ∀ᶠ y in 𝓝 x, IsSymm (field v.1 y) := Filter.Eventually.of_forall (Sobolev.symmetric _)
  have hc : ContinuousAt (fun t : ℝ => Gromov.Targets.jet 2 flatMetric x +
        t • Gromov.Targets.jet 2 (field v.1) x) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have h0 : Gromov.Targets.jet 2 flatMetric x + (0:ℝ) • Gromov.Targets.jet 2 (field v.1) x ∈
      metricJetDomain 3 2 := by simpa using jet_mem_metricJetDomain 2 hg
  have he : (fun t : ℝ => op.eval (f + t • pair v) x) =ᶠ[𝓝 (0:ℝ)]
      fun t => Gromov.Physics.riemann (flatMetric + t • field v.1) x 0 1 0 1 := by
    filter_upwards [hc ((isOpen_metricJetDomain 3 2).mem_nhds h0)] with t ht
    have hm : IsMetricAt (flatMetric + t • field v.1) x := by
      refine isMetricAt_of_jet_mem (r := 2) (Reg.of_global
        (flatMetric_isMetric.1.add ((smooth_field v.1).const_smul t))) ?_ ?_
      · rwa [jet_add_smul hg.contDiffAt hh.atPt]
      · apply Filter.Eventually.of_forall
        intro y
        rw [symmDefectCLM_eq_zero_iff]
        intro i j
        change flatMetric y i j + t * field v.1 y i j = flatMetric y j i + t * field v.1 y j i
        rw [(flatMetric_isMetric.atPt _).symm i j,Sobolev.symmetric _ _ i j]
    have hk : ContDiffAt ℝ ∞ (zeroExtrinsic + t • field v.2) x :=
      zeroExtrinsic_contDiff.contDiffAt.add ((smooth_field v.2).contDiffAt.const_smul t)
    exact (congrArg (riemannJet2 0 1 0 1) (fstJet_jet 2 hm.contDiffAt hk)).trans
      (riemannJet2_jet _ _ _ _ hm)
  have hi := (hasDerivAt_riemann_palatini hg hh hs 0 1 0 1).congr_of_eventuallyEq he
  have hd : Gromov.Targets.jet 2 f x ∈ op.dom := by unfold f; rw [fixed]; exact dom
  have hu := op.dval_eq_of_hasDerivAt (hg.contDiffAt.prodMk zeroExtrinsic_contDiff.contDiffAt)
    (smooth_pair v).contDiffAt hd hi
  change fderiv ℝ read (Gromov.Targets.jet 2 f x) (perturb v x) = _ at hu
  unfold f at hu
  rw [fixed] at hu
  simp only [covDeriv12,christoffel_flat,zero_mul,Finset.sum_const_zero,add_zero,sub_zero] at hu
  exact hu

theorem off_diagonal (v : Tests) (h0 : ∀ x, field v.1 x 0 0 = 0)
    (h1 : ∀ x, field v.1 x 1 1 = 0) (x : E) :
    lin (perturb v x) = pderiv 0 (pderiv 1 (fun y => field v.1 y 0 1)) x := by
  have hs (y : E) := Sobolev.symmetric v.1 y 1 0
  have ha (y : E) : deltaChristoffel flatMetric (field v.1) y 0 1 1 =
      pderiv 1 (fun y => field v.1 y 0 1) y := by
    simp [deltaChristoffel,invMetric_flat,covDerivMat_flat,matOne,Matrix.one_apply,h1,hs,
      pderiv_const]
    ring
  have hb (y : E) : deltaChristoffel flatMetric (field v.1) y 0 0 1 = 0 := by
    simp [deltaChristoffel,invMetric_flat,covDerivMat_flat,matOne,Matrix.one_apply,h0,hs,
      pderiv_const]
  rw [palatini]
  simp_rw [ha,hb,pderiv_const,sub_zero]

end Gromov.Physics.Curvature
