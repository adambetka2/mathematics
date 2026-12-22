module

public import MassGap.Lattice.Slab.Moments

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

def Comparison (S D : DiscreteOSSystem) (n m : ℕ) (e ρ η : ℝ) : Prop :=
  ∀ v : OSHilbert D, ⟪v,osVac D⟫ = 0 →
    ∃ (x : OSHilbert S) (u w : OSHilbert D),
      ⟪x,osVac S⟫ = 0 ∧ v = u + w ∧ ⟪u,w⟫ = 0 ∧ ‖x‖^2 = ‖u‖^2 ∧
      moment D u m ≤ moment S x n + e * ‖u‖^2 ∧
      moment D w m ≤ ρ * ‖w‖^2 ∧
      ⟪(osTransfer D)^[m] u,w⟫ ≤ η * ‖u‖ * ‖w‖

lemma iter_add (S : DiscreteOSSystem) (n : ℕ) (x y : OSHilbert S) :
    (osTransfer S)^[n] (x+y) = (osTransfer S)^[n] x + (osTransfer S)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma iter_scale (S : DiscreteOSSystem) (n : ℕ) (c : ℝ) (x : OSHilbert S) :
    (osTransfer S)^[n] (c • x) = c • (osTransfer S)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

lemma mixed (S : DiscreteOSSystem) (n : ℕ) (u w : OSHilbert S) :
    moment S (u+w) n = moment S u n + moment S w n + 2 * ⟪(osTransfer S)^[n] u,w⟫ := by
  unfold moment
  rw [iter_add,inner_add_left,inner_add_right,inner_add_right,
    ← move S u w, real_inner_comm _ w]
  ring

lemma square_price {a d t s : ℝ} (hs : 0 < s) :
    2 * (t*a*d) ≤ t^2/s * a^2 + s * d^2 := by
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, ← mul_assoc s (_ / _), mul_div_cancel₀ _ hs.ne']
  linarith only [sq_nonneg (t*a-s*d)]

end YMMassGap.Slab
end
