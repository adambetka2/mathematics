module

public import Gromov.Physics.Transition.Dual

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking Obstruction

variable {t r δ : ℝ} (hd : Healthy δ) (hp : Good hd (t,r)) (hr : 0 < r)

include hd hp hr in
theorem inverse_pair {K : Tensor} (hk : Extended t r K)
    (n : CcInfB ℝ) (v : CcInfB EuclVec) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    (r^4*t) * paired (embedL2B n) (embedL2B v) (source ρ j) =
      ∫ x in unitBall, ∑ e, adjField K n.1 (V v) x e * out ρ j ((t,r),x) e := by
  have H (x) (hx : x ∈ unitBall) : ((t,r),x) ∈ region δ :=
    ⟨hp, unitBall_subset_closedBallE_one hx⟩
  have hc : ContDiff ℝ ∞ (adjField K n.1 (V v)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      einsteinFlat_adj_contDiffAt (flatMetric_isMetric.atPt x)
        hk.1.contDiffAt (CcInfB.contDiff n).contDiffAt (V_smooth v).contDiffAt
  have ho : (op (t,r)).SmoothOn unitBall :=
    slice_op fun x hx => smooth_op hd (H x hx)
  have he := DiffOp3.adj_integral_on unitBall_isOpen ho hc
    (adj_compact K n v).1 (adj_compact K n v).2
    (fun _ _ => (input_smooth ρ j).contDiffAt)
  rw [test_source, ← integral_const_mul, ← integral_indicator unitBall_measurableSet,
    ← integral_indicator unitBall_measurableSet]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (he.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  · by_cases hx : x ∈ unitBall
    · have h₁ : (op (t,r)).apply (adjField K n.1 (V v)) x =
          (r^4*t) • read (n.1 x) (V v x) :=
        rescaled_apply hk _ _ (CcInfB.contDiff n) (V_smooth v) hr
          (hp.2.2.trans hd.small) hx (hd.aug _ (H x hx))
      rw [Set.indicator_of_mem hx, h₁, dot_input]
    · have hz := input_off ρ j x (fun h => hx (support_subset ρ j h))
      simp [hx,hz]
  · by_cases hx : x ∈ unitBall
    · rw [Set.indicator_of_mem hx]
      rfl
    · have hz := adj_off K n v (fun h => hx (support_subset n v h)) (x := x)
      simp [hx,hz]

include hd hp hr in
theorem identity (ρ : CcInfB ℝ) (j : CcInfB EuclVec) (a b : Test)
    (ha : a.1 = (fun x => result .inl ρ j ((t,r),x)))
    (hb : b.1 = (fun x => result .inr ρ j ((t,r),x))) :
    L t r (test a b) = (r^4*t) • source ρ j := by
  obtain ⟨K,hk⟩ := extended t hr (hp.2.2.trans hd.small)
  have hg := hk.2.2.1 a b
  apply separate
  intro n v
  rw [test_integral n v (b := linMomentum flatMetric K (field a) (field b)) hg.1 hg.2,
    ball_green K hk.1 hk.2.1 a b _ _ (CcInfB.contDiff n) (V_smooth v),
    map_smul, smul_eq_mul, inverse_pair hd hp hr hk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [dot_adj hk.2.1, field, ha, hb]

end Gromov.Physics.Transition
