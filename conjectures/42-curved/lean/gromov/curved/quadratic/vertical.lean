module

public import gromov.curved.quadratic.momentum
public import gromov.curved.conormal_cut

@[expose] public section

/-! A cubic change fixes the residual functions. The companion Hessian change only affects its one omitted row. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν}

namespace Board
variable (B : Board A ξ d)
variable (i : Cut) (u : Fin n → Pol n q)
def V (m : ℕ) := vertical (A.index (B.P.axis i)) u m

lemma at_zero (r : Fin n ⊕ ν) (s : SymSlot n) :
    dx (B.V i u 0) (A.bundle r s) =
      C (A.c r (A.index (B.P.axis i))) * Conormal.square Sym2.mk u s :=
  A.move_cut (fun _ => r) _ _ s s

lemma at_one (r : Fin n ⊕ ν) (s : SymSlot n) :
    dx (B.V i u 1) (A.bundle r s) = 0 := by
  let f : SymSlot n → Fin n ⊕ ν := fun _ => r
  change dx (B.V i u 1) (A.bundle.submatrix f _root_.id s s) = 0
  rw [A.sub]
  apply symbol_fixed (A.fc f) (A.fd f) (move_U _ _ _)
  intro k a b
  change Ambient.motion _ _ 1 (H k a b) = 0
  simp [move_H]

lemma fixed_z {m : ℕ} (hm : m = 0 ∨ m = 1) (a s : SymSlot n) :
    dx (B.V i u m) (B.Z a s) = 0 := by
  obtain ⟨j,rfl⟩ := B.e.surjective a
  rw [B.entry]
  have hv (r : Fin n ⊕ ν) (hr : r ≠ .inr (B.P.axis i)) :
      dx (B.V i u m) (A.bundle r s) = 0 := by
    rcases hm with rfl|rfl
    · rw [B.at_zero,A.miss _ _ hr,map_zero,zero_mul]
    exact B.at_one i u r s
  rcases j with j|j|k
  · exact hv _ (by simp)
  · exact hv _ (by simp [Ne.symm (B.P.omit_row j i)])
  · rw [pick,Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _

lemma fixed_col {m : ℕ} (hm : m = 0 ∨ m = 1) (k : Bool) (s : SymSlot n) :
    dx (B.V i u m) (B.col k s) = 0 := by
  rw [col,adjugate_apply]
  apply fixed_det
  intro a j
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _
  exact B.fixed_z i u hm a j

lemma still_out (j k) : dx (B.V i u 1) (B.out j k) = 0 := by
  rw [out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,B.at_one,B.fixed_col i u (.inr rfl),zero_mul,mul_zero,
    add_zero,Finset.sum_const_zero]

lemma still_six (a) : dx (B.V i u 1) (B.six a) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := columns a <;> simp only [six,join_fst,join_snd,B.still_out]

omit [CharZero K] in
lemma eval_square (z : Sym n K) :
    ∑ s, eval₂Hom p ξ (Conormal.square Sym2.mk u s) * z s = quad z (p ∘ u) := by
  simp only [Conormal.square,eval₂Hom_C,map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold quad
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,single_weight,vary,Adapter.contract,LinearMap.coe_mk,
    AddHom.coe_mk,Function.comp_apply]
  simp only [Finset.mul_sum,Sym2.eq_swap]

lemma shift_out (j k) :
    eval₂Hom p ξ (dx (B.V i u 0) (B.out j k)) =
      (if j = i then p A.scale else 0) * quad (B.vec k) (p ∘ u) := by
  rw [out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,B.at_zero,B.fixed_col i u (.inl rfl),mul_zero,add_zero,
    map_sum,map_mul,eval₂Hom_C,Adapter.c,A.pivot,B.P.axis.injective.eq_iff,
    apply_ite p,map_zero,mul_assoc,← Finset.mul_sum]
  exact congrArg (_ * ·) (eval_square (p := p) (ξ := ξ) u (B.vec k))

end Board

end Gromov.Curved.Conormal.Quadratic
end
