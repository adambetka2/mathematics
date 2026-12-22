module

public import Gromov.Physics.Sensors.Loads

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

theorem dot_state {K : Tensor} (hs : ∀ x, IsSymm (K x)) (n : CcInfB ℝ) (v : CcInfB EuclVec)
    (fast : Bool) (ρ : Bump) (l : Fin 10) (p : P) (x : Vec 3) :
    (∑ e, adjField K n.1 (V v) x e * response fast ρ l (p,x) e) =
      (∑ i, ∑ b, (component .inl fast ρ l (p,x)).val i b * adjEinsteinH flatMetric K n.1 (V v) x i b)
      + (∑ i, ∑ b, (component .inr fast ρ l (p,x)).val i b * adjEinsteinK flatMetric K n.1 (V v) x i b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact congrArg₂ (· + ·)
    (swap_symm _ _ (adjEinsteinH_symm (flatMetric_isMetric.atPt x)
      (Filter.Eventually.of_forall hs) (CcInfB.contDiff n).contDiffAt))
    (swap_symm _ _ (adjEinsteinK_symm (flatMetric_isMetric.atPt x) (hs x)))

variable {t r δ : ℝ} (hd : Healthy δ) (hp : Good hd (t,r)) (hr : 0 < r)

lemma seed_sum (a : State) (φ : Bump) (i : Fin 10) (x : Vec 3) :
    ∑ j, a j * seed φ i x j = a i * φ.1 x := by simp [seed,Pi.single_apply]

include hd hp hr in
theorem pair_inverse {K : Tensor} (hk : Extended t r K)
    (n : Bump) (v : CcInfB EuclVec) (fast : Bool) (φ : Bump) (i : Fin 10) :
    (r^3*factor fast t i) * measure n.1 (V v) (column t r φ i) =
      ∫ x in unitBall, ∑ e, adjField K n.1 (V v) x e * response fast φ i ((t,r),x) e := by
  have H (x) (hx : x ∈ unitBall) : ((t,r),x) ∈ region δ :=
    ⟨hp, unitBall_subset_closedBallE_one hx⟩
  have hc : ContDiff ℝ ∞ (adjField K n.1 (V v)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      einsteinFlat_adj_contDiffAt (flatMetric_isMetric.atPt x)
        hk.1.contDiffAt (CcInfB.contDiff n).contDiffAt (V_smooth v).contDiffAt
  have ho : (res fast (t,r)).SmoothOn unitBall :=
    slice_op fun x hx => smooth_res hd (H x hx) fast
  have he := DiffOp3.adj_integral_on unitBall_isOpen ho hc
    (adj_compact K n v).1 (adj_compact K n v).2
    (fun _ _ => (seed_smooth φ i).contDiffAt)
  rw [column_pair (CcInfB.contDiff n) (V_smooth v) φ hr, avg, ← integral_const_mul,
    ← integral_const_mul, ← integral_indicator unitBall_measurableSet]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (he.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  · dsimp only
    rw [seed_sum]
    by_cases hx : x ∈ unitBall
    · rw [apply_res fast hk _ _ (CcInfB.contDiff n) (V_smooth v) hr
          (hp.2.2.trans hd.small) hx (hd.aug _ (H x hx))]
      ring
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (CcInfB.tsupport_subset φ h))]
  · by_cases hx : x ∈ unitBall
    · rw [Set.indicator_of_mem hx]
      rfl
    · have hz := adj_off K n v (fun h => hx (support_subset n v h)) (x := x)
      simp [hx,hz]

include hd hp hr in
theorem image (fast : Bool) (φ : Bump) (i : Fin 10) (a b : Test)
    (ha : a.1 = (fun x => component .inl fast φ i ((t,r),x)))
    (hb : b.1 = (fun x => component .inr fast φ i ((t,r),x))) :
    L t r (test a b) = (r^3*factor fast t i) • column t r φ i := by
  obtain ⟨K,hk⟩ := extended t hr (hp.2.2.trans hd.small)
  have hg := hk.2.2.1 a b
  apply separate
  intro n v
  rw [test_integral n v (b := linMomentum flatMetric K (field a) (field b)) hg.1 hg.2,
    Obstruction.ball_green K hk.1 hk.2.1 a b _ _ (CcInfB.contDiff n) (V_smooth v),
    ← measure_test, map_smul, smul_eq_mul, pair_inverse hd hp hr hk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [dot_state hk.2.1, field, ha, hb]

end Gromov.Physics.Sensors
