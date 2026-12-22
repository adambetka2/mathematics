module

public import Gromov.Physics.Curvature.Jet

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology

abbrev Out := L2B ℝ
abbrev ι := Dilation.insert

def value (F : V → ℝ) (v : Tests) : Out := Obstruction.onB (fun x => F (perturb v x))
def Good (F : V → ℝ) (v : Tests) := ContinuousOn (fun x => F (perturb v x)) ball

theorem lin_good (v : Tests) : Good lin v := fun _x _ =>
  (lin.continuous.continuousAt.comp (f := Dilation.perturb v)
    (Gromov.Targets.jet_smooth (smooth_pair v).contDiffAt 2).continuousAt).continuousWithinAt

theorem deviation_good (v : Tests) (h : ∀ x ∈ ball, g₀ + perturb v x ∈ domain3) : Good deviation v := by
  intro x hx
  have hp : ContinuousAt (Dilation.perturb v) x :=
    (Gromov.Targets.jet_smooth (smooth_pair v).contDiffAt 2).continuousAt
  have hf := (regular.contDiffAt ((einsteinOp 3).isOpen.mem_nhds (h x hx))).continuousAt
  have hh : ContinuousAt (fun y => g₀ + perturb v y) x := continuousAt_const.add hp
  exact (((hf.comp (f := fun y => g₀ + perturb v y) hh).sub continuousAt_const).sub
    (lin.continuous.continuousAt.comp hp)).continuousWithinAt

theorem coe {F : V → ℝ} {v : Tests} (hv : Good F v) :
    (value F v : E → ℝ) =ᵐ[μB] (fun x => F (perturb v x)) := Obstruction.onB_ae hv

theorem compare {F : V → ℝ} {v w : Tests} (hv : Good F v) (hw : Good F w)
    {W : E → ℝ} (hW : Sobolev.Controlled W Sobolev.total) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ ball, ‖F (perturb v x) - F (perturb w x)‖ ≤ a * W x) :
    ‖value F v - value F w‖ ≤ a * Sobolev.total := by
  let B := hW.mem.toLp W
  have hn : ‖B‖ ≤ Sobolev.total := by
    rw [Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp hW.mem),toReal_eLpNorm]
    exact hW.bound
  refine le_trans (b := a * ‖B‖) ?_ (mul_le_mul_of_nonneg_left hn ha)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (value F v) (value F w),coe hv,coe hw,
    MemLp.coeFn_toLp hW.mem,ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 h4 hx
  rw [h1,Pi.sub_apply,h2,h3,show B x = W x from h4,Real.norm_eq_abs (W x),
    abs_of_nonneg (hW.pos x)]
  exact h x (unitBall_subset_closedBallE_one hx)

def bound := ‖lin‖ * Sobolev.C * Sobolev.total + 1
theorem bound_pos : 0 < bound := by
  have h := Sobolev.C_pos
  have h' := Sobolev.total_pos
  unfold bound
  positivity

theorem linear_bound (v w : Tests) :
    ‖value lin v - value lin w‖ ≤ bound * ‖ι v - ι w‖ := by
  obtain ⟨W,hW,hu⟩ := Sobolev.triple v w
  have hc := Sobolev.C_pos
  have ht := Sobolev.total_pos
  let a := ‖lin‖ * (Sobolev.C * ‖ι v - ι w‖)
  have he (x) (hx : x ∈ ball) : ‖lin (perturb v x) - lin (perturb w x)‖ ≤ a * W x := by
    obtain ⟨u,_,hw,_,_,hh⟩ := hu x hx
    let z := perturb v x - perturb w x
    rw [← map_sub]
    calc
      _ = W x * ‖lin (stretch u 2 z)‖ := by
        rw [lin_weight,norm_mul,Real.norm_eq_abs (u^2),abs_of_nonneg (sq_nonneg _),← mul_assoc,hw,one_mul]
      _ ≤ W x * a :=
        mul_le_mul_of_nonneg_left ((lin.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) (hW.pos x)
      _ = _ := mul_comm _ _
  refine (compare (lin_good v) (lin_good w) hW (by unfold a; positivity) he).trans ?_
  unfold a bound
  linarith only [norm_nonneg (ι v - ι w)]

theorem zero_value {F : V → ℝ} (hF : F 0 = 0) : value F 0 = 0 := by
  have he : (fun x => F (perturb 0 x)) = (0 : E → ℝ) := by
    funext x
    have hz : perturb 0 x = 0 := by simpa using perturb_sub 0 0 x
    simp [hz,hF]
  have hc : Good F 0 := by rw [Good,he]; exact continuousOn_const
  apply Lp.ext
  exact (coe hc).trans ((Filter.EventuallyEq.of_eq he).trans (Lp.coeFn_zero ℝ 2 μB).symm)

end Gromov.Physics.Curvature
