module

public import Gromov.Physics.Observation.Slice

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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : ℝ}

theorem coincidence (hρ : 0 < ρ) (hr : ¬FiniteDimensional ℝ V)
    {g : V → F} (hg : ContinuousOn g {u | ‖u‖ = ρ}) :
    ∃ u : V, ‖u‖ = ρ ∧ g u = g (-u) := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  obtain ⟨u,hu,he⟩ := Antipodal.finite_outputs hρ hr (e.continuous.comp_continuousOn hg)
  exact ⟨u,hu,e.injective he⟩

theorem orthogonal (hρ : 0 < ρ) (hr : ¬FiniteDimensional ℝ V)
    {g : V → F} (hg : ContinuousOn g {u | ‖u‖ = ρ}) :
    ∃ w : ℕ → V, (∀ n, ‖w n‖ = ρ ∧ g (w n) = g (-w n)) ∧ ∀ n k, k < n → ⟪w n,w k⟫ = 0 := by
  have he (s : Set V) (hs : s.Finite) :
      ∃ u : V, (‖u‖ = ρ ∧ g u = g (-u)) ∧ ∀ v ∈ s, ⟪u,v⟫ = 0 := by
    let _ := hs.fintype
    let f (u : V) (v : s) := ⟪u,v.val⟫
    have hf : Continuous f := continuous_pi fun v => continuous_id.inner continuous_const
    obtain ⟨u,hu,he⟩ := coincidence (F := F × (s → ℝ)) hρ hr (hg.prodMk hf.continuousOn)
    have h₁ : g u = g (-u) := congrArg Prod.fst he
    have h₂ : f u = f (-u) := congrArg Prod.snd he
    refine ⟨u,⟨hu,h₁⟩,fun v hv => ?_⟩
    have hh : ⟪u,v⟫ = ⟪-u,v⟫ := congrFun h₂ ⟨v,hv⟩
    rw [inner_neg_left] at hh
    linarith
  obtain ⟨w,hw⟩ := Set.seq_of_forall_finite_exists he
  exact ⟨w,fun n => (hw n).1,fun n k hk => (hw n).2 _ ⟨k,hk,rfl⟩⟩

theorem opposite (u : V) : ‖u - (-u)‖ = 2*‖u‖ := by
  rw [sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]

end Gromov.Physics.Observation
