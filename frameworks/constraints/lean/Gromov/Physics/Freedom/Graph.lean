module

public import Gromov.Physics.Modes
public import Gromov.Physics.Obstruction.Residual

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Freedom
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Modes Obstruction
open scoped NNReal

abbrev H := H02 Sym2Tensor
abbrev D := L2B Sym2Tensor
abbrev Z := H × D

def metric : Z →L[ℝ] X := (ContinuousLinearMap.fst ℝ H D).prod 0
def output : Z →L[ℝ] Out := tensor.comp metric
def val : X →L[ℝ] D := (ContinuousLinearMap.fst ℝ D D).comp values
def graph (M : ℝ) : Z →L[ℝ] (Y × D) :=
  (flat.comp metric).prod ((ContinuousLinearMap.snd ℝ H D) - M • (val.comp metric))

theorem metric_bound (z : Z) : ‖metric z‖ ≤ ‖z‖ := by
  change ‖(z.1,(0:H01 Sym2Tensor))‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (norm_fst_le z) (by simp)

theorem graph_bound {M : ℝ} (hM : 0 < M) {z : Z} (hz : graph M z = 0) :
    flat (metric z) = 0 ∧ M*‖values (metric z)‖ ≤ ‖z‖ := by
  have he : z.2 - M • val (metric z) = 0 := congrArg Prod.snd hz
  have hk : (values (metric z)).2 = 0 := by
    change restrictB (0 : L2R3 Sym2Tensor) = 0
    exact map_zero _
  refine ⟨congrArg Prod.fst hz,?_⟩
  rw [Prod.norm_def,hk,norm_zero,max_eq_left (norm_nonneg _)]
  have hu := norm_snd_le z
  rw [sub_eq_zero.mp he,norm_smul,Real.norm_eq_abs,abs_of_pos hM] at hu
  exact hu

def lift (M : ℝ) (h : Test) (n : ℕ) : Z := ((sequence h n).1,M • val (sequence h n))

theorem metric_lift (M : ℝ) (h : Test) (n : ℕ) :
    metric (lift M h n) = sequence h n := by
  change ((sequence h n).1,(0:H01 Sym2Tensor)) = ((sequence h n).1,embedH01 (0:Test))
  rw [map_zero]

theorem lift_zero (M : ℝ) {h : Test} (hh : field h = curl potential) (n : ℕ) :
    graph M (lift M h n) = 0 := by
  change (flat (metric (lift M h n)),M • val (sequence h n) - M • val (metric (lift M h n))) =
    ((0:Y),(0:D))
  rw [metric_lift,sub_self,Modes.sequence,Modes.flat_zero _ hh]

theorem lift_bound (M : ℝ) (h : Test) :
    ∀ᶠ n in atTop, ‖lift M h n‖ ≤ ‖embedH02 h‖ + 1 := by
  have ht : Tendsto (fun n => M • val (sequence h n)) atTop (𝓝 0) := by
    have hu := (((restrictB (V := Sym2Tensor)).continuous.tendsto 0).comp (val_limit h)).const_smul M
    rw [map_zero,smul_zero] at hu
    exact hu
  filter_upwards [ht.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)] with n hn
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le (sequence h n)).trans ((Modes.uniform h n).trans
    (le_add_of_nonneg_right zero_le_one))) (hn.trans (le_add_of_nonneg_left (norm_nonneg _)))

end Gromov.Physics.Freedom
