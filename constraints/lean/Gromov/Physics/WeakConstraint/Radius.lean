module

public import Gromov.Physics.WeakConstraint.Coordinates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

def reach (d B s : ℝ) := d / (B*s)
def constant (δ A K : ℝ) := (1+4*K*A)*factor δ

theorem constant_pos {δ A K : ℝ} (hδ : 0 < δ) (ha : 0 < A) (hk : 0 < K) :
    0 < constant δ A K := by
  have hh : 0 < factor δ := lt_of_lt_of_le one_pos (factor_ge hδ)
  unfold constant
  positivity

theorem Regular.coordinates {t r δ A d s K : ℝ} (h : Regular t r δ A)
    (hd : 0 < d) (hd1 : d ≤ 1) (hs : 0 < s) (hK : 0 < K)
    {R : Y →L[ℝ] X} (hR : ∀ f, d * ‖R f‖ ≤ K * ‖f‖) :
    Chart R (nonlinear t r s) (reach d (constant δ A K) s) ∧
    ∀ x : X, ‖x‖ ≤ reach d (constant δ A K) s → ‖s • x‖ < δ := by
  let B := constant δ A K
  let ρ := reach d B s
  have hA := h.coeff
  have hF : 0 < factor δ := lt_of_lt_of_le one_pos (factor_ge h.pos)
  have hB : 0 < B := constant_pos h.pos hA hK
  have hp : 0 < ρ := by unfold ρ reach; positivity
  have hh (x : X) (hx : ‖x‖ ≤ ρ) : B * s * ‖x‖ ≤ d := (le_div_iff₀' (by positivity)).mp hx
  have hd' (x : X) (hx : ‖x‖ ≤ ρ) : factor δ * s * ‖x‖ ≤ 1 := by
    refine le_trans ?_ ((hh x hx).trans hd1)
    have ht : factor δ ≤ B := le_mul_of_one_le_left hF.le (le_add_of_nonneg_right (by positivity))
    gcongr
  obtain ⟨hz,he⟩ := h.quadratic hs
  refine ⟨⟨hp,hz,?_⟩,fun x hx => inside h.pos hs (hd' x hx)⟩
  intro x y hx hy
  have hxy := he x y (hd' x hx) (hd' y hy)
  have hm : 4*K*A*factor δ * s * ‖x‖ ≤ d ∧ 4*K*A*factor δ * s * ‖y‖ ≤ d := by
    have hu : 4*K*A*factor δ ≤ B :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hF.le
    exact ⟨le_trans (by gcongr) (hh x hx),le_trans (by gcongr) (hh y hy)⟩
  have ht : K * (A * (factor δ * s) * (‖x‖+‖y‖)) ≤ d/2 := by linarith only [hm.1,hm.2]
  rw [← map_sub]
  apply le_of_mul_le_mul_left _ hd
  refine (hR _).trans ((mul_le_mul_of_nonneg_left hxy hK.le).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (by ring)

end Gromov.Physics.WeakConstraint
