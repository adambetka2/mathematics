module

public import Gromov.Physics.Dilation.Space

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature

variable {n d : ℕ}

theorem domain (r : ℝ) (z : Tower n d (SMat n)) :
    spatial r d z ∈ metricJetDomain n d ↔ z ∈ metricJetDomain n d := by
  simp [metricJetDomain, spatial_zero]

theorem inv (r : ℝ) (z : Tower n d (SMat n)) :
    invMetricJet d (spatial r d z) = invMetricJet d z := by
  rw [invMetricJet,spatial_zero,invMetricJet]

theorem connection (r : ℝ) (l i j : Fin n) (z : Tower n 1 (SMat n)) :
    christoffelJet1 l i j (spatial r 1 z) = r * christoffelJet1 l i j z := by
  unfold christoffelJet1
  rw [inv,mul_left_comm r]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  simp [jetSMat1,spatial_one]
  ring

theorem connection_d (r : ℝ) (a l i j : Fin n)
    {z : Tower n 2 (SMat n)} (hz : z ∈ metricJetDomain n 2) :
    jetPDeriv a (christoffelJet1 l i j) (spatial r 2 z) =
      r^2 * jetPDeriv a (christoffelJet1 l i j) z := by
  have hu : truncateTower (Nat.le_succ 1) z ∈ metricJetDomain n 1 := hz
  have hh (w : Tower n 1 (SMat n)) (hw : w ∈ metricJetDomain n 1) :=
    ((christoffelJet1_contDiffOn l i j).contDiffAt
      ((isOpen_metricJetDomain _ _).mem_nhds hw)).differentiableAt (by simp)
  rw [pow_two]
  exact total (connection r l i j) a z (hh _ hu) (hh _ ((domain _ _).mpr hu))

theorem riemann (r : ℝ) (l j k i : Fin n)
    {z : Tower n 2 (SMat n)} (hz : z ∈ metricJetDomain n 2) :
    riemannJet2 l j k i (spatial r 2 z) = r^2 * riemannJet2 l j k i z := by
  unfold riemannJet2
  rw [connection_d r _ _ _ _ hz,connection_d r _ _ _ _ hz,truncate,mul_add,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun m _ => by simp only [connection]; ring

theorem scalar (r : ℝ) {z : Tower n 2 (SMat n)} (hz : z ∈ metricJetDomain n 2) :
    scalarCurvJet2 (spatial r 2 z) = r^2 * scalarCurvJet2 z := by
  simp only [scalarCurvJet2,inv,ricciJet2,riemann r _ _ _ _ hz,← mul_sum,
    mul_left_comm _ (r^2)]

end Gromov.Physics.Dilation
