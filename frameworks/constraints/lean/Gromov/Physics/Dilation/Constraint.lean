module

public import Gromov.Physics.Dilation.Bundle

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

variable {n : ℕ} (r : ℝ)

theorem val_comp (z : Bundle n 1) (i j : Fin n) :
    jetSMat0 1 i j (sndJet 1 (stretch r 1 z)) = r * jetSMat0 1 i j (sndJet 1 z) := by
  simp [jetSMat0,val_k]

theorem cov (k i j : Fin n) (z : Bundle n 1) :
    covDerivKJet1 k i j (stretch r 1 z) = r^2 * covDerivKJet1 k i j z := by
  simp only [covDerivKJet1,jetSMat1,fst,val_comp,connection,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem trace (z : Data n) :
    traceKJet 2 (stretch r 2 z) = r * traceKJet 2 z := by
  simp [traceKJet,fst,inv,jetSMat0,val_k,mul_left_comm _ r,← mul_sum]

theorem normK (z : Data n) :
    innerKJet 2 (stretch r 2 z) = r^2 * innerKJet 2 z := by
  simp [innerKJet,fst,inv,jetSMat0,val_k,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => ?_
  ring

theorem hamiltonian {z : Data n} (hz : z ∈ (einsteinOp n).dom) :
    hamiltonianJet2 (stretch r 2 z) = r^2 * hamiltonianJet2 z := by
  rw [hamiltonianJet2,fst,scalar r (show fstJet 2 z ∈ metricJetDomain n 2 from hz),
    trace,normK,hamiltonianJet2]
  ring

theorem momentum (z : Data n) :
    momentumJet2 (stretch r 2 z) = r^2 • momentumJet2 z := by
  funext j
  simp only [momentumJet2,fst,inv,shift,cov,Pi.smul_apply,smul_eq_mul,
    mul_left_comm _ (r^2),← mul_sum,← mul_sub]

theorem constraint {z : Data n} (hz : z ∈ (einsteinOp n).dom) :
    (einsteinOp n).F (stretch r 2 z) = r^2 • (einsteinOp n).F z :=
  Prod.ext (hamiltonian r hz) (momentum r z)

theorem linear {z : Data n} (hz : z ∈ (einsteinOp n).dom) (v : Data n) :
    fderiv ℝ (einsteinOp n).F (stretch r 2 z) (stretch r 2 v) =
      r^2 • fderiv ℝ (einsteinOp n).F z v := by
  have hd {w : Data n} (hw : w ∈ (einsteinOp n).dom) :=
    ((einsteinOp n).smooth.contDiffAt
      ((einsteinOp n).isOpen.mem_nhds hw)).differentiableAt (by simp)
  have he : (fun a => r^2 • (einsteinOp n).F a) =ᶠ[𝓝 z] (einsteinOp n).F ∘ stretch r 2 :=
    Filter.eventually_of_mem ((einsteinOp n).isOpen.mem_nhds hz) fun _ ha =>
      (constraint r ha).symm
  have hh := (hd ((stretch_dom r z).mpr hz)).hasFDerivAt.comp z
    (stretch (n := n) r 2).hasFDerivAt
  exact DFunLike.congr_fun ((hh.congr_of_eventuallyEq he).unique
    ((hd hz).hasFDerivAt.const_smul (r^2))) v

end Gromov.Physics.Dilation
