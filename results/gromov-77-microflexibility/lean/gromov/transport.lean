module

public import gromov.density

@[expose] public section

/-! Transform the linearized metric between two arbitrary atlas charts.
The two partials of a displacement and the two partials of the base
transform by the same derivative of the transition. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X Y : M → R q} {c d : Chart n M} {x : R n}

lemma polar (A B : Fin n → Fin q → ℝ) (u v : R n) :
    (∑ r, ((∑ i, u i * A i r) * (∑ i, v i * B i r) +
      (∑ i, v i * A i r) * (∑ i, u i * B i r))) =
      ∑ i, ∑ j, u i * v j * ∑ r, (A i r * B j r + A j r * B i r) := by
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem partial_change (hx : x ∈ overlap c d) (hX : SmoothMap n X) (i : Fin n) (r : Fin q) :
    partialMap X c x i r =
      ∑ a, J c d x i a * partialMap X d (changeCoord c d x) a r := by
  unfold partialMap
  rw [deriv_change hx hX,ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← basis_sum (fderiv ℝ (changeCoord c d) x (basisVector i))]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem linearized_change (hx : x ∈ overlap c d) (hX : SmoothMap n X) (hY : SmoothMap n Y)
    (i j : Fin n) : linearized X Y c x i j =
      ∑ a, ∑ b, J c d x i a * J c d x j b * linearized X Y d (changeCoord c d x) a b := by
  unfold linearized
  conv_lhs => simp only [partial_change hx hX,partial_change hx hY]
  exact polar _ _ _ _

theorem linearized_weight (hx : x ∈ overlap c d) (hX : SmoothMap n X) (hY : SmoothMap n Y)
    {h : Tensors n M} (hh : SmoothTensor h) {t : ℝ}
    (hlocal : ∀ i j, linearized X Y d (changeCoord c d x) i j = t * h d (changeCoord c d x) i j)
    (i j : Fin n) : linearized X Y c x i j = t * h c x i j := by
  rw [linearized_change hx hX hY,hh.2.2 c d x hx.1 hx.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlocal]
  exact mul_left_comm _ _ _

end Gromov.Targets
end
