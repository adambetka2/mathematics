module

public import gromov.curved.conormal_bundle

@[expose] public section

/-! Split the pencil into contraction of the symmetric density by a covector and the fixed normal equations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

abbrev Sym (n : ℕ) (K : Type) := SymSlot n → K

def contract (ξ : Fin n → K) : Sym n K →ₗ[K] (Fin n → K) where
  toFun := fun z j => ∑ i, ξ i * z (Sym2.mk i j)
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm]

omit [CharZero K] in
lemma contract_onto (h : ξ ≠ 0) : Function.Surjective (contract ξ) := by
  intro y
  by_contra hn
  obtain ⟨b,hb,hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show y ∉ LinearMap.range (contract ξ) from hn) inferInstance
  have he (z) : b (contract ξ z) = 0 := by
    have hh : b (contract ξ z) ∈ (LinearMap.range (contract ξ)).map b :=
      ⟨_,⟨z,rfl⟩,rfl⟩
    rw [hs] at hh
    exact hh
  have hne : b ≠ 0 := by intro hh; simp [hh] at hb
  obtain ⟨i,hi⟩ := TwoJet.dir_detect ξ h _ hne
  apply hi
  let z := TwoJet.square K (TwoJet.dir K i)
  have heq : TwoJet.symbol K K n z ξ = contract ξ z.1 := by
    ext j
    simp only [TwoJet.symbol,LinearMap.coe_mk,AddHom.coe_mk,contract,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]
  exact heq ▸ he _

def normalEntry (l : ν) (s : SymSlot n) :=
  ∑ r, A.normal l r * (∑ i, ∑ j, H r i j * unitRows (Pol n q) (Sym2.mk i j) s)

def mat : Matrix ν (SymSlot n) K := Matrix.of fun l s => p (A.normalEntry l s)

lemma lower (l : ν) (s : SymSlot n) : A.bundle (.inr l) s = C (A.normalEntry l s) := by
  simp [bundle,symbolMatrix,Stack.matrix,gradientMatrix,c,d,normalEntry,
    Stack.zeroth,Finset.sum_apply]

lemma upper (j : Fin n) (s : SymSlot n) :
    A.bundle (.inl j) s = ∑ i, X i * C (A.scale * unitRows (Pol n q) (Sym2.mk i j) s) := by
  simp only [bundle,symbolMatrix,Matrix.of_apply,c,d,Stack.matrix,gradientMatrix,flux,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    map_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,A.dual,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

def B (ξ : Fin n → K) := A.bundle.map (eval₂Hom p ξ)
def B' (ξ : Fin n → K) (j : Fin n) := A.bundle.map (fun v => eval₂Hom p ξ (pderiv j v))

omit [CharZero K] in
lemma single_weight (s : SymSlot n) (z : Sym n K) :
    ∑ t, p (unitRows (Pol n q) s t) * z t = z s := by
  simp [unitRows,Pi.single_apply,apply_ite p,ite_mul]

lemma left (ξ : Fin n → K) (z : Sym n K) (j : Fin n) :
    (A.B ξ *ᵥ z) (.inl j) = p A.scale * contract ξ z j := by
  simp only [mulVec,dotProduct,B,Matrix.map_apply,upper,map_sum,map_mul,eval₂Hom_X',
    eval₂Hom_C,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc,← Finset.mul_sum,single_weight]
  simp only [Finset.mul_sum,mul_left_comm (p A.scale)]

lemma right (ξ : Fin n → K) (z : Sym n K) (l : ν) :
    (A.B ξ *ᵥ z) (.inr l) = (A.mat *ᵥ z) l := by
  simp only [mulVec,dotProduct,B,Matrix.map_apply,lower,eval₂Hom_C,mat,Matrix.of_apply]

lemma left' (ξ : Fin n → K) (i : Fin n) (z : Sym n K) (j : Fin n) :
    (A.B' ξ i *ᵥ z) (.inl j) = p A.scale * z (Sym2.mk i j) := by
  simp only [mulVec,dotProduct,B',Matrix.map_apply,upper,map_sum,pderiv_mul,pderiv_X,
    pderiv_C,mul_zero,add_zero]
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,apply_ite (eval₂Hom p ξ),map_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,eval₂Hom_C,map_mul,mul_assoc,← Finset.mul_sum,single_weight]

lemma right' (ξ : Fin n → K) (i : Fin n) (z : Sym n K) (l : ν) :
    (A.B' ξ i *ᵥ z) (.inr l) = 0 := by
  simp [mulVec,dotProduct,B',lower]

lemma onto (h : ξ ≠ 0) : UpperOnto (A.B ξ) := by
  intro y
  obtain ⟨z,hz⟩ := contract_onto h ((p A.scale)⁻¹ • y)
  refine ⟨z,fun j => ?_⟩
  rw [left,hz,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ A.unit,one_mul]

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
