module

public import Gromov.Physics.Modes.Seed

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology

def signal := pderiv 0 (pderiv 1 (pderiv 2 potential))

theorem signal_smooth : ContDiff ℝ ∞ signal :=
  pderiv_contDiff 0 (pderiv_contDiff 1 (pderiv_contDiff 2 smooth))

theorem near {f g : E → ℝ} (i : Fin 3) (he : f =ᶠ[𝓝 0] g) :
    pderiv i f =ᶠ[𝓝 0] pderiv i g :=
  (eventually_eventually_nhds.mpr he).mono fun _ h => pderiv_congr i h

theorem signal_zero : signal 0 = 1 := by
  let m (x : E) := x 0 * x 1 * x 2
  have he : potential =ᶠ[𝓝 0] m := by
    have hh : toE3 (0:E) ∈ Metric.ball (0:EuclVec) (1/4) := by simp
    filter_upwards [toE3.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hh)] with y hy
    have hy' : toE3 y ∈ Metric.closedBall (0:EuclVec) (1/4) := Metric.ball_subset_closedBall hy
    simp [potential,rawBump,rawBumpE3.one_of_mem_closedBall hy',m]
  have hc (i : Fin 3) (x : E) : DifferentiableAt ℝ (fun y : E => y i) x := by fun_prop
  have hm : pderiv 2 m = (fun y : E => y 0 * y 1) := by
    funext y
    unfold m
    rw [pderiv_mul 2 (show DifferentiableAt ℝ (fun z : E => z 0 * z 1) y from (hc 0 y).mul (hc 1 y)) (hc 2 y),pderiv_mul 2 (hc 0 y) (hc 1 y)]
    simp [pderiv_coord]
  have hn : pderiv 1 (fun y : E => y 0 * y 1) = fun y => y 0 := by
    funext y
    rw [pderiv_mul 1 (hc 0 y) (hc 1 y)]
    simp [pderiv_coord]
  rw [signal,pderiv_congr 0 (near 1 (near 2 he)),hm,hn,pderiv_coord,ite_eq_left rfl]

def φ : CcInfB ℝ := ⟨potential,smooth,
  HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1/2))
    (subset_closure.trans inside),inside.trans (closedBallE_subset_unitBall (by norm_num))⟩

def signalTest := pderivCcInfB 0 (pderivCcInfB 1 (pderivCcInfB 2 φ))

theorem signal_unit : 0 < lpNorm signal 2 volume := by
  have hh : MemLp signal 2 volume := CcInfB.memLp_R3 signalTest
  refine lt_of_le_of_ne lpNorm_nonneg ?_
  intro h
  have he := Measure.eq_of_ae_eq ((lpNorm_eq_zero hh (by norm_num)).mp h.symm)
    signal_smooth.continuous continuous_const
  have hz := signal_zero
  rw [he] at hz
  exact zero_ne_one hz

theorem read_seed {h : Test} (hh : field h = curl potential) (x : E) :
    lin (perturb (h,0) x) = signal x := by
  rw [off_diagonal (h,0) (by intro y; change field h y 0 0 = _; rw [hh]; rfl)
    (by intro y; change field h y 1 1 = _; rw [hh]; rfl)]
  change pderiv 0 (pderiv 1 (fun y => field h y 0 1)) x = _
  rw [hh]
  rfl

end Gromov.Physics.Modes
