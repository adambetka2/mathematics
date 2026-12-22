module

public import Gromov.Physics.WeakConstraint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology

abbrev V := Data 3
abbrev E := Vec 3
def g₀ : V := Gromov.Targets.jet 2 (fun y => (flatMetric y,zeroExtrinsic y)) 0
def read (z : V) := riemannJet2 0 1 0 1 (fstJet 2 z)
def lin := fderiv ℝ read g₀

theorem fixed (x : E) :
    Gromov.Targets.jet 2 (fun y => (flatMetric y,zeroExtrinsic y)) x = g₀ := by
  let c : Pair 3 := (matOne 3,0)
  funext i
  change iteratedFDeriv ℝ i.val (fun _ : E => c) x = iteratedFDeriv ℝ i.val (fun _ : E => c) 0
  by_cases hi : i.val = 0
  · rw [hi]; apply ContinuousMultilinearMap.ext; intro v; simp
  · rw [iteratedFDeriv_const_of_ne hi]; rfl

theorem invariant (a : ℝ) : stretch a 2 g₀ = g₀ := by
  let c : Pair 3 := (matOne 3,0)
  funext i
  apply ContinuousMultilinearMap.ext
  intro v
  rw [stretch_apply]
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    subst i
    change ((a^0) • (iteratedFDeriv ℝ 0 (fun _ : E => c) 0 v).1,
      a^1 • (iteratedFDeriv ℝ 0 (fun _ : E => c) 0 v).2) =
      iteratedFDeriv ℝ 0 (fun _ : E => c) 0 v
    simp [c]
  · have hz : g₀ i = 0 := congrFun (iteratedFDeriv_const_of_ne hi c) (0:E)
    simp [hz]

theorem dom : g₀ ∈ domain3 :=
  jet_mem_einsteinMetricJetDomain 2 (flatMetric_isMetric.atPt _) zeroExtrinsic_contDiff.contDiffAt

theorem flat_zero : read g₀ = 0 := by
  unfold read g₀
  rw [fstJet_jet _ (flatMetric_isMetric.atPt _).contDiffAt zeroExtrinsic_contDiff.contDiffAt,
    riemannJet2_jet _ _ _ _ (flatMetric_isMetric.atPt _)]
  exact vacMetric3_riemann _ _ _ _ _

theorem regular : ContDiffOn ℝ ∞ read domain3 :=
  (riemannJet2_contDiffOn 0 1 0 1).comp
    (ContinuousLinearMap.contDiff (fstJet (n := 3) 2)).contDiffOn fun _ hz => hz

theorem weight (a : ℝ) {z : V} (hz : z ∈ domain3) :
    read (stretch a 2 z) = a^2 * read z := by
  rw [read,Dilation.fst,Dilation.riemann a _ _ _ _ (show fstJet 2 z ∈ metricJetDomain 3 2 from hz)]
  rfl

theorem lin_weight (a : ℝ) (z : V) : lin (stretch a 2 z) = a^2 * lin z := by
  have hd := (regular.contDiffAt ((einsteinOp 3).isOpen.mem_nhds dom)).differentiableAt (by simp)
  have he : (fun w => a^2 • read w) =ᶠ[𝓝 g₀] read ∘ stretch a 2 :=
    Filter.eventually_of_mem ((einsteinOp 3).isOpen.mem_nhds dom) fun _ hz => (weight a hz).symm
  have hx : DifferentiableAt ℝ read (stretch a 2 g₀) := by rw [invariant]; exact hd
  have hh := hx.hasFDerivAt.comp g₀ (stretch (n := 3) a 2).hasFDerivAt
  have h := DFunLike.congr_fun ((hh.congr_of_eventuallyEq he).unique
    (hd.hasFDerivAt.const_smul (a^2))) z
  rw [invariant] at h
  exact h

def deviation (z : V) := Dilation.residual read g₀ z

theorem deviation_weight (a : ℝ) {z : V} (hz : g₀ + z ∈ domain3) :
    deviation (stretch a 2 z) = a^2 * deviation z := by
  have he := weight a hz
  rw [map_add,invariant] at he
  unfold deviation Dilation.residual
  rw [he,flat_zero,sub_zero,sub_zero,mul_sub]
  exact congrArg (_ - ·) (lin_weight a z)

theorem agree (v : Tests) {x : E} (hx : IsMetricAt (flatMetric + field v.1) x) :
    lin (perturb v x) + deviation (perturb v x) =
      Gromov.Physics.riemann (flatMetric + field v.1) x 0 1 0 1 := by
  unfold deviation Dilation.residual lin
  rw [flat_zero,sub_zero,add_sub_cancel,← fixed x]
  have hh : ContDiffAt ℝ ∞ (fun y => (flatMetric y,zeroExtrinsic y)) x :=
    (flatMetric_isMetric.atPt _).contDiffAt.prodMk zeroExtrinsic_contDiff.contDiffAt
  rw [Dilation.perturb,← jet_add hh (smooth_pair v).contDiffAt,read]
  have hk : ContDiffAt ℝ ∞ (zeroExtrinsic + field v.2) x :=
    zeroExtrinsic_contDiff.contDiffAt.add (smooth_field _).contDiffAt
  exact (congrArg (riemannJet2 0 1 0 1) (fstJet_jet 2 hx.contDiffAt hk)).trans
    (riemannJet2_jet _ _ _ _ hx)

end Gromov.Physics.Curvature
