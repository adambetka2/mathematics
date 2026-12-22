module

public import Gromov.Physics.Prescribe
public import Gromov.Physics.Antipodal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Observation
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal
open Prescribe

variable {U : Submodule ℝ Out} {t r s c K ε ρ : ℝ} {σ : Y × U → X}
  {f : Y} {w u v : U} {m : ℕ}

abbrev Data := X × Out

def member (s : ℝ) (σ : Y × U → X) (f : Y) (w u : U) : Data :=
  (σ (f,w+u),curvature s (σ (f,w+u)))

def room (t r s c ρ : ℝ) (f : Y) (w : U) : Prop :=
  s*(price t r (f,w)+ρ) ≤ c*d t r

structure Slice (t r s c K ε ρ : ℝ) (σ : Y × U → X) (f : Y) (w : U) : Prop where
  chart : Section t r s K c ε U σ
  cost : 1 ≤ K
  small : 0 < ε
  scale : 0 < s
  positive : 0 < ρ
  fits : room t r s c ρ f w

namespace Slice
variable (h : Slice t r s c K ε ρ σ f w)
include h

theorem admissible (hu : ‖u‖ ≤ ρ) : Prescribe.fits t r s c (f,w+u) := by
  apply le_trans _ h.fits
  unfold price
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add le_rfl hu))) h.scale.le

theorem realizes (hu : ‖u‖ ≤ ρ) :
    Realizes t r s (member s σ f w u).1 (f,w+u) := h.chart.solves _ (h.admissible hu)

theorem data (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖u-v‖ ≤ K*‖(member s σ f w u).1 - (member s σ f w v).1‖ ∧
    ‖(member s σ f w u).1 - (member s σ f w v).1‖ ≤ K*‖u-v‖ := by
  have he := h.chart.stable _ _ (h.admissible hu) (h.admissible hv)
  simpa only [price,profile,Prod.fst_sub,Prod.snd_sub,sub_self,map_zero,norm_zero,zero_add,
    add_sub_add_left_eq_sub,member] using he

theorem curvature_diff (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖u-v‖ ≤ ‖(member s σ f w u).2 - (member s σ f w v).2‖ ∧
    ‖(member s σ f w u).2 - (member s σ f w v).2 - (u.val-v.val)‖ ≤ ε*‖u-v‖ := by
  have he := h.chart.slice f _ _ (h.admissible hu) (h.admissible hv)
  simpa only [add_sub_add_left_eq_sub,Submodule.coe_add,member] using he

theorem curvature_upper (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖(member s σ f w u).2 - (member s σ f w v).2‖ ≤ (1+ε)*‖u-v‖ := by
  have he := (h.curvature_diff hu hv).2
  rw [add_mul,one_mul,add_comm]
  exact (norm_le_norm_sub_add _ (u.val-v.val)).trans (add_le_add he le_rfl)

theorem continuous :
    ContinuousOn (member s σ f w) {u : U | ‖u‖ ≤ ρ} := by
  have hk : 0 < K := lt_of_lt_of_le one_pos h.cost
  have he := h.small
  let L : ℝ≥0 := ⟨max K (1+ε),by positivity⟩
  apply LipschitzOnWith.continuousOn (K := L)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
  exact max_le ((h.data hu hv).2.trans (mul_le_mul_of_nonneg_right
    (show K ≤ (L:ℝ) from le_max_left _ _) (norm_nonneg _)))
    ((h.curvature_upper hu hv).trans (mul_le_mul_of_nonneg_right
      (show 1+ε ≤ (L:ℝ) from le_max_right _ _) (norm_nonneg _)))

end Slice

end Gromov.Physics.Observation
