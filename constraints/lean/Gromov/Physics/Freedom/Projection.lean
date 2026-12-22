module

public import Gromov.Physics.Freedom.Small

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

structure Projection (U : Submodule ℝ Out) (P : Out →L[ℝ] U) : Prop where
  fixed : ∀ u : U, P u.val = u
  bound : ∀ y, ‖P y‖ ≤ ‖y‖
  reads : ∀ y, ∀ u : U, ⟪P y,u⟫ = ⟪y,u.val⟫

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U}

theorem projection (h : IsClosed (U : Set Out)) : ∃ P : Out →L[ℝ] U, Projection U P := by
  let _ : CompleteSpace U := h.completeSpace_coe
  exact ⟨U.orthogonalProjectionOnto,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    U.norm_orthogonalProjectionOnto_apply_le,
    fun y u => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u y⟩

theorem Projection.iff (hp : Projection U P) (y : Out) (w : U) :
    P y = w ↔ ∀ z ∈ U, ⟪y - w.val,z⟫ = 0 := by
  constructor
  · intro he z hz
    rw [inner_sub_left,← show ⟪P y,⟨z,hz⟩⟫ = ⟪y,z⟫ from hp.reads y ⟨z,hz⟩,he]
    exact sub_self _
  · intro h
    have hu : ⟪P y - w,P y - w⟫ = 0 := by
      rw [inner_sub_left,hp.reads]
      have he := h _ (P y - w).2
      rw [inner_sub_left] at he
      exact he
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hu)

theorem Projection.error (hp : Projection U P) (y : Out) (w : U) :
    ‖y - (P y).val‖ ≤ 2*‖y - w.val‖ := by
  have he := hp.bound (y-w.val)
  rw [map_sub,hp.fixed] at he
  have h₀ : ‖w.val - (P y).val‖ ≤ ‖y - w.val‖ := by
    rw [norm_sub_rev]
    exact he
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ w.val _).trans (add_le_add le_rfl h₀)

end Gromov.Physics.Freedom
