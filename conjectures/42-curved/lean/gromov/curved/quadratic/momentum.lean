module

public import gromov.curved.quadratic.minors

@[expose] public section

/-! Differentiate the selected equations in the covector. The residual gradient is minus the symmetric kernel vector applied to the left relation. -/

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
def changeCol (k : Bool) (i : Fin n) (s : SymSlot n) :=
  eval₂Hom p ξ (pderiv i (B.col k s))

lemma change_out (k : Bool) (i : Fin n) (j : Fin n ⊕ ν) :
    eval₂Hom p ξ (pderiv i ((A.bundle *ᵥ B.col k) j)) =
      (A.B' ξ i *ᵥ B.vec k) j + (A.B ξ *ᵥ B.changeCol k i) j := by
  simp only [mulVec,dotProduct,map_sum,pderiv_mul,map_add,map_mul,Finset.sum_add_distrib,
    Adapter.B',Adapter.B,Matrix.map_apply,changeCol,vec,Function.comp_apply]

lemma kills_change (k : Bool) (i : Fin n) (r : Fin d) :
    (A.mat *ᵥ B.changeCol k i) (B.P.row r) = 0 := by
  have he := B.change_out k i (.inr (B.P.row r))
  rw [A.right',zero_add,A.right,show (A.bundle *ᵥ B.col k) (.inr (B.P.row r)) = 0 from
    B.col_zero k (.inr r),map_zero,map_zero] at he
  exact he.symm

lemma contracts_change (k : Bool) (i j : Fin n) :
    Adapter.contract ξ (B.changeCol k i) j = -B.vec k (Sym2.mk i j) := by
  have he := B.change_out k i (.inl j)
  rw [A.left',A.left,show (A.bundle *ᵥ B.col k) (.inl j) = 0 from B.col_zero k (.inl j),
    map_zero,map_zero,← mul_add] at he
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp he.symm).resolve_left A.unit)

theorem momentum (a : Cut) (k : Bool) (i : Fin n) :
    eval₂Hom p ξ (pderiv i (B.out a k)) = -vary (B.vec k) (B.F.u a) i := by
  rw [out,B.change_out,A.right',zero_add,A.right,B.value _ _ (B.kills_change k i)]
  simp only [dotProduct,B.contracts_change,mul_neg,Finset.sum_neg_distrib]
  simp only [vary,Adapter.contract,
    LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Sym2.eq_swap]

def v := B.F.gradients (B.vec false) (B.vec true)

lemma gradient (a : I) (i : Fin n) :
    eval₂Hom p ξ (pderiv i (B.six a)) = -B.v a i := by
  obtain ⟨j,rfl|rfl⟩ := columns a <;> simp only [six,v,Frame.gradients,join_fst,join_snd,B.momentum]

theorem speed_eq (u : Fin n → Pol n q) (a : I) :
    eval₂Hom p ξ (speed u (B.six a)) = -((p ∘ u) ⬝ᵥ B.v a) := by
  simp only [speed,map_mul,map_sum,B.gradient,neg_mul,Finset.sum_neg_distrib,eval₂Hom_C]
  exact congrArg Neg.neg (dotProduct_comm _ _)

end Board

end Gromov.Curved.Conormal.Quadratic
end
