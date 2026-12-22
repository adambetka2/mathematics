module

public import Gromov.Physics.Curvature.Readout

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Curvature
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Einstein.Augmented Gromov.Nash
open scoped Topology

open WeakConstraint Filter

theorem ι_add (v w : Tests) : ι (v+w) = ι v + ι w := by simp [ι,Dilation.insert,test]
theorem ι_smul (c : ℝ) (v : Tests) : ι (c • v) = c • ι v := by
  simp [ι,Dilation.insert,test]

theorem lin_add (v w : Tests) : value lin (v+w) = value lin v + value lin w := by
  apply Lp.ext
  filter_upwards [coe (lin_good (v+w)),coe (lin_good v),coe (lin_good w),
    Lp.coeFn_add (value lin v) (value lin w)] with x he hv hw h
  have hh : perturb (v+w) x = perturb v x + perturb w x := by
    have hu := perturb_sub (v+w) w x
    rw [add_sub_cancel_right] at hu
    exact (sub_eq_iff_eq_add.mp hu.symm)
  rw [h,Pi.add_apply,he,hv,hw,hh,map_add]

theorem lin_smul (c : ℝ) (v : Tests) : value lin (c • v) = c • value lin v := by
  apply Lp.ext
  filter_upwards [coe (lin_good (c • v)),coe (lin_good v),Lp.coeFn_smul c (value lin v)]
    with x he hv h
  have hh : perturb (c • v) x = c • perturb v x := jet_const_smul (smooth_pair v).contDiffAt c 2
  rw [h,Pi.smul_apply,he,hv,hh,map_smul]

abbrev Relation := Graph ι (value lin)
def limit := WeakConstraint.extend ι (value lin)

theorem graph_limit (x : X) : Relation x (limit x) := by
  obtain ⟨v,hv⟩ := approximation dense x
  have hc : CauchySeq (fun n => value lin (v n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp := bound_pos
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/bound) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hh := (lt_div_iff₀' hp).mp (hN m hm n hn)
    rw [dist_eq_norm] at hh ⊢
    exact lt_of_le_of_lt (linear_bound _ _) hh
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have he : ∃ z, Relation x z := ⟨y,v,hv,hy⟩
  rw [limit,WeakConstraint.extend,dite_eq_left he]
  exact he.choose_spec

theorem norm_diff {x y : X} {u w : Out} (hu : Relation x u) (hw : Relation y w) :
    ‖u-w‖ ≤ bound * ‖x-y‖ := by
  obtain ⟨v,hv,hv'⟩ := hu
  obtain ⟨z,hz,hz'⟩ := hw
  exact le_of_tendsto_of_tendsto (hv'.sub hz').norm (tendsto_const_nhds.mul (hv.sub hz).norm)
    (Eventually.of_forall fun _ => linear_bound _ _)

theorem identify {x : X} {u : Out} (h : Relation x u) : limit x = u := by
  simpa [sub_eq_zero] using norm_diff (graph_limit x) h

def tensor : X →L[ℝ] Out := by
  let T : X →ₗ[ℝ] Out :=
    { toFun := limit
      map_add' := by
        intro x y
        obtain ⟨v,hv,hv'⟩ := graph_limit x
        obtain ⟨w,hw,hw'⟩ := graph_limit y
        apply identify
        refine ⟨fun n => v n + w n,?_,?_⟩
        · simp_rw [ι_add]; exact hv.add hw
        · simp_rw [lin_add]; exact hv'.add hw'
      map_smul' := by
        intro c x
        obtain ⟨v,hv,hv'⟩ := graph_limit x
        apply identify
        refine ⟨fun n => c • v n,?_,?_⟩
        · simp_rw [ι_smul]; exact hv.const_smul c
        · simp_rw [lin_smul]; exact hv'.const_smul c }
  apply T.mkContinuous bound
  intro x
  have hh : ‖T x - T 0‖ ≤ bound * ‖x-0‖ := norm_diff (graph_limit x) (graph_limit 0)
  simpa using hh

theorem tensor_test (v : Tests) : tensor (ι v) = value lin v :=
  identify (Graph.test v)

end Gromov.Physics.Curvature
