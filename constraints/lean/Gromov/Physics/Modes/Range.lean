module

public import Gromov.Physics.Modes.Subspace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

open scoped NNReal

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem closed_range {S : Submodule ℝ V} {T : V →L[ℝ] W} {θ : ℝ} (hθ : 0 < θ)
    (hs : IsClosed (S : Set V)) (hi : ¬FiniteDimensional ℝ S)
    (hb : ∀ x ∈ S, θ*‖x‖ ≤ ‖T x‖) :
    ∃ U : Submodule ℝ W, IsClosed (U : Set W) ∧ ¬FiniteDimensional ℝ U ∧
      ∃ B : U →L[ℝ] V, ∀ u, B u ∈ S ∧ T (B u) = u.val ∧ ‖B u‖ ≤ θ⁻¹*‖u‖ := by
  let _ : CompleteSpace S := hs.completeSpace_coe
  let D := T.comp S.subtypeL
  let U := LinearMap.range D.toLinearMap
  have he (x : S) : ‖x‖ ≤ θ⁻¹*‖D x‖ :=
    (le_inv_mul_iff₀ hθ).mpr (hb _ x.2)
  have ha := D.antilipschitz_of_bound (K := ⟨θ⁻¹,by positivity⟩) he
  let e : S ≃ₗ[ℝ] U := LinearEquiv.ofInjective D.toLinearMap ha.injective
  have hD (u : U) : D (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  have hn (u : U) : ‖e.symm u‖ ≤ θ⁻¹*‖u‖ := by
    have hu := he (e.symm u)
    rw [hD] at hu
    exact hu
  let I := e.toContinuousLinearEquivOfBounds ‖D‖ θ⁻¹ (fun x => D.le_opNorm x) hn
  refine ⟨U,ha.isClosed_range D.uniformContinuous,fun hf => hi
    (FiniteDimensional.of_injective e.toLinearMap e.injective),
    S.subtypeL.comp I.symm.toContinuousLinearMap,fun u => ⟨(e.symm u).2,hD u,hn u⟩⟩

theorem bounded_below :
    ∃ θ : ℝ, 0 < θ ∧ ∀ t r : ℝ, ∀ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (A : X →L[ℝ] F), ∃ S : Submodule ℝ X, IsClosed (S : Set X) ∧
        ¬FiniteDimensional ℝ S ∧ ∀ x ∈ S, L t r x = 0 ∧ A x = 0 ∧ θ*‖x‖ ≤ ‖tensor x‖ := by
  obtain ⟨C,ε,hC,hε,H⟩ := packets
  refine ⟨ε/2/(2*C+1),by positivity,fun t r R hR F _ _ _ A => ?_⟩
  obtain ⟨z,hz,hd⟩ := H t r R hR
  obtain ⟨S,hS,hA,hc,hi,hb⟩ := subspace (K := LinearMap.ker (L t r).toLinearMap)
    (T := tensor) (z := z) hC hε (L t r).isClosed_ker hz hd A
  exact ⟨S,hc,hi,fun x hx => ⟨hS hx,hA hx,hb x hx⟩⟩

end Gromov.Physics.Modes
