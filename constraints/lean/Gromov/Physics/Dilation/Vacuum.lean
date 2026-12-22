module

public import Gromov.Physics.Dilation.Constraint
public import Gromov.Physics.Transition.Joint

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
open Einstein.Augmented Einstein.FlatCorrection Shrinking

def base (t r : ℝ) (x : Vec 3) : Data 3 :=
  Gromov.Targets.jet 2 (fun y => (flatMetric y, second t r y)) x

variable {r : ℝ} {x : Vec 3}

theorem second_smooth (t : ℝ) (hr : |r| ≤ 1/2) (hx : x ∈ ball) :
    ContDiffAt ℝ ∞ (second t r) x :=
  ((vacK3_contDiffAt_patch t (in_chart hr hx)).comp
    (f := fun y : Vec 3 => r • y) x (by fun_prop)).const_smul r

theorem base_dom (t : ℝ) (hr : |r| ≤ 1/2) (hx : x ∈ ball) :
    base t r x ∈ (einsteinOp 3).dom :=
  jet_mem_einsteinMetricJetDomain 2 (vacMetric3_isMetric.atPt _) (second_smooth t hr hx)

theorem base_shift (t a : ℝ) (hr : |r| ≤ 1/2) (hx : x ∈ ball) :
    stretch a 2 (base t r x) =
      stretch (a*r) 2 (Transition.jets 2 ((t,r),x)) := by
  let f (z : Vec 3) := (vacMetric3 z,vacK3 t z)
  let B : Vec 3 →L[ℝ] Vec 3 := r • ContinuousLinearMap.id ℝ _
  let M := (ContinuousLinearMap.fst ℝ (SMat 3) (SMat 3)).prod
    (r • ContinuousLinearMap.snd ℝ _ _)
  have hc : ContDiffAt ℝ ∞ f (B x) :=
    (vacMetric3_isMetric.atPt _).contDiffAt.prodMk (vacK3_contDiffAt_patch t (in_chart hr hx))
  funext i
  apply ContinuousMultilinearMap.ext
  intro v
  have he : base t r x i v = M (r^i.val • (Transition.jets 2 ((t,r),x) i v)) := by
    change iteratedFDeriv ℝ i.val (M ∘ (f ∘ B)) x v =
      M (r^i.val • iteratedFDeriv ℝ i.val f (B x) v)
    rw [M.iteratedFDeriv_comp_left (hc.comp x B.contDiff.contDiffAt) (by simp),
      Scaling.iterated_comp_at i.val B hc]
    change M (iteratedFDeriv ℝ i.val f (B x) (fun j => r • v j)) = _
    rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => r) v]
    simp
  rw [stretch_apply,he,stretch_apply]
  split <;> simp [M,mul_pow,pow_succ',smul_smul,mul_assoc,mul_comm,mul_left_comm]

theorem vacuum (t : ℝ) (hr : |r| ≤ 1/2) (hx : x ∈ ball) :
    (einsteinOp 3).F (base t r x) = 0 := by
  have hm := vacMetric3_isMetric.atPt (r • x)
  have hk := vacK3_contDiffAt_patch t (in_chart hr hx)
  have hu : Transition.jets 2 ((t,r),x) ∈ (einsteinOp 3).dom :=
    jet_mem_einsteinMetricJetDomain 2 hm hk
  have he : (einsteinOp 3).F (Transition.jets 2 ((t,r),x)) = 0 :=
    (einsteinOp_eval hm hk).trans (vacK3_vacuum t (in_chart hr hx))
  have hh := constraint 1 (base_dom t hr hx)
  rw [base_shift t 1 hr hx,one_mul,constraint r hu,he] at hh
  simpa using hh.symm

theorem entry_cont (i : ℕ) : Continuous (fun r => entry 3 r i) := by
  let P := (ContinuousLinearMap.fst ℝ (SMat 3) (SMat 3)).prod
    (0 : Pair 3 →L[ℝ] SMat 3)
  let Q := (0 : Pair 3 →L[ℝ] SMat 3).prod (ContinuousLinearMap.snd ℝ _ _)
  have he (r : ℝ) : entry 3 r i = r^i • P + (if i < 2 then r^(i+1) else 0) • Q := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext <;> simp [entry,P,Q] <;> split <;> simp
  simp_rw [he]
  split <;> fun_prop

theorem stretch_cont : Continuous (fun w : ℝ × Data 3 => stretch w.1 2 w.2) := by
  refine continuous_pi fun i => ?_
  let T := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin i.val => R 3) (Pair 3) (Pair 3)
  exact (T.continuous.comp ((entry_cont i.val).comp continuous_fst)).clm_apply
    ((continuous_apply i).comp continuous_snd)

end Gromov.Physics.Dilation
