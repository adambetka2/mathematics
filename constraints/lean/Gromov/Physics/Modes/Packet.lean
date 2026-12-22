module

public import Gromov.Physics.Modes.Copy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology

variable {a : ℝ} {h : Test}

def packet (ha : 1 ≤ a) (h : Test) : Tests := (copy ha a⁻¹ h,0)
def pulse (ha : 1 ≤ a) (h : Test) := ι (packet ha h)

theorem packet_field (ha : 1 ≤ a) (h : Test) (x : E) :
    field (packet ha h).1 x = a⁻¹ • field h (a^2 • x) := rfl

theorem copied_hessian {g : E → ℝ} (hc : ContDiff ℝ ∞ g) (x : E) (i j : Fin 3) (a : ℝ) :
    pderiv i (pderiv j (fun z : E => a⁻¹ * g (a^2 • z))) x =
    a⁻¹*(a^2)^2*pderiv i (pderiv j g) (a^2 • x) := by
  have hu : ContDiff ℝ ∞ (fun z : E => g (a^2 • z)) := hc.comp
    (by fun_prop : ContDiff ℝ ∞ (fun z : E => a^2 • z))
  have hj : pderiv j (fun z : E => a⁻¹ * g (a^2 • z)) =
      fun y => a⁻¹ * pderiv j (fun z : E => g (a^2 • z)) y :=
    funext fun y => pderiv_const_mul _ _ (hu.differentiable (by simp) y)
  rw [hj,pderiv_const_mul i _ ((pderiv_contDiff j hu).differentiable (by simp) x),
    scale_deriv2 hc x (a^2),← mul_assoc]

theorem read_packet (ha : 1 ≤ a) (hh : field h = curl potential) (x : E) :
    lin (perturb (packet ha h) x) = a^3 * signal (a^2 • x) := by
  have he (y : E) : field (packet ha h).1 y 0 1 = a⁻¹ * pderiv 2 potential (a^2 • y) := by
    rw [packet_field,hh]
    rfl
  rw [off_diagonal _ (by intro y; rw [packet_field,hh]; change a⁻¹ * 0 = 0; simp)
    (by intro y; rw [packet_field,hh]; change a⁻¹ * 0 = 0; simp)]
  simp_rw [he]
  have hc := pderiv_contDiff 2 smooth
  rw [copied_hessian hc]
  have hp := lt_of_lt_of_le one_pos ha
  rw [show a⁻¹*(a^2)^2 = a^3 by field_simp]
  rfl

theorem tensor_packet (ha : 1 ≤ a) (hh : field h = curl potential) :
    tensor (pulse ha h) = embedL2B (copy ha (a^3) signalTest) := by
  rw [pulse,tensor_test]
  apply Lp.ext
  filter_upwards [Curvature.coe (lin_good (packet ha h)),
    embedL2B_coeFn (copy ha (a^3) signalTest)] with x he hf
  rw [he,hf,read_packet ha hh]
  rfl

theorem size_packet (ha : 1 ≤ a) (hh : field h = curl potential) :
    ‖tensor (pulse ha h)‖ = lpNorm signal 2 volume := by
  rw [tensor_packet ha hh,← zeroExt.norm_map,zeroExt_embedL2B]
  have hp := lt_of_lt_of_le one_pos ha
  rw [norm_copy ha (by positivity),div_self (by positivity),one_mul,Sobolev.embed_norm]
  rfl

theorem flat_zero (ha : 1 ≤ a) (hh : field h = curl potential) : flat (pulse ha h) = 0 := by
  have H := vacuum_agrees 0 (r := 0) (by norm_num)
  rw [zero_radius,show second 0 0 = zeroExtrinsic by funext x; simp [second]; rfl] at H
  let v := packet ha h
  obtain ⟨hl,hm⟩ := H v.1 v.2
  have he (x : E) : linHamiltonian flatMetric zeroExtrinsic (field v.1) (field v.2) x = 0 := by
    rw [linHamiltonian_flat_entrywise]
    have hn (i j k l : Fin 3) : pderiv i (pderiv j (fun z => field v.1 z k l)) x =
        a⁻¹*(a^2)^2*pderiv i (pderiv j (fun z => field h z k l)) (a^2 • x) := by
      let g := fun z => field h z k l
      have hc : ContDiff ℝ ∞ g :=
        contDiff_pi.mp (contDiff_pi.mp (smooth_field h) k) l
      exact copied_hessian hc x i j a
    have hz := coordinate (a^2 • x)
    rw [← hh,linHamiltonian_flat_entrywise] at hz
    simp only [hn,← mul_sum,← mul_sub,hz,mul_zero]
  have hb (x : E) : linMomentum flatMetric zeroExtrinsic (field v.1) (field v.2) x = 0 := by
    rw [linMomentum_flat_eq (smooth_field _) (Sobolev.symmetric _)]
    change flatLinM zeroExtrinsic x = 0
    funext i
    simp [flatLinM,zeroExtrinsic,pderiv_const]
  apply Prod.ext
  · apply Lp.ext
    exact hl.trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall he) (Lp.coeFn_zero ℝ 2 μB).symm)
  · apply Lp.ext
    refine hm.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero EuclVec 2 μB).symm)
    exact Filter.Eventually.of_forall fun x => (congrArg toE3 (hb x)).trans (map_zero _)

end Gromov.Physics.Modes
