module

public import Gromov.Physics.Freedom.Graph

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

theorem signals :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ M : ℝ, ∃ z : ℕ → Z,
      (∀ n, graph M (z n) = 0 ∧ ‖z n‖ ≤ C) ∧
        ∀ n m, m < n → ε ≤ ‖output (z n) - output (z m)‖ := by
  obtain ⟨h,hh,_⟩ := seed
  obtain ⟨ε,hε,φ,hφ,hd⟩ := separated hh
  refine ⟨‖embedH02 h‖+1,ε,by positivity,hε,fun M => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hφ.eventually (lift_bound M h))
  refine ⟨fun n => lift M h (φ (N+n)),fun n => ⟨lift_zero M hh _,hN _ (Nat.le_add_right _ _)⟩,
    fun n m hm => ?_⟩
  simp only [output,ContinuousLinearMap.comp_apply,metric_lift]
  exact hd _ _ (Nat.add_lt_add_left hm N)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

structure Base (A : Out →L[ℝ] F) (C M : ℝ) (U : Submodule ℝ Out) (B : U →L[ℝ] X) : Prop where
  closed : IsClosed (U : Set Out)
  infinite : ¬FiniteDimensional ℝ U
  silent : ∀ u : U, A u.val = 0
  flat : ∀ u, Shrinking.flat (B u) = 0
  right : ∀ u, tensor (B u) = u.val
  bound : ∀ u, ‖B u‖ ≤ C*‖u‖
  small : ∀ u, M*‖values (B u)‖ ≤ C*‖u‖

theorem common :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 0 < M →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (A : Out →L[ℝ] F), ∃ (U : Submodule ℝ Out) (B : U →L[ℝ] X), Base A D M U B := by
  obtain ⟨C,ε,hC,hε,H⟩ := signals
  let θ := ε/2/(2*C+1)
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ⁻¹,by positivity,fun M hM F _ _ _ A => ?_⟩
  obtain ⟨z,hz,hd⟩ := H M
  obtain ⟨S,hg,hA,hc,hi,hb⟩ := subspace (K := LinearMap.ker (graph M).toLinearMap)
    (T := output) (z := z) hC hε (graph M).isClosed_ker hz hd (A.comp output)
  obtain ⟨U,hu,hj,B,hB⟩ := closed_range (T := output) hθ hc hi hb
  have he (u) := graph_bound hM (z := B u) (hg (hB u).1)
  refine ⟨U,metric.comp B,hu,hj,fun u => ?_,fun u => (he u).1,fun u => (hB u).2.1,
    fun u => (metric_bound _).trans (hB u).2.2,fun u => (he u).2.trans (hB u).2.2⟩
  rw [← (hB u).2.1]
  exact hA (hB u).1

end Gromov.Physics.Freedom
