module

public import gromov.curved.pencil.rank

@[expose] public section

/-! Read the changes of a finite collection of symbols from changes of their coefficients, at a fixed covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

def atSymbol (ξ : Vec n K) (F : RingS n q) : (Pol n q → K) →ₗ[K] K where
  toFun := fun v => ∑ a ∈ F.support, v (F.coeff a) * ∏ i, ξ i ^ a i
  map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_assoc,Finset.mul_sum]

omit [CharZero K] in
lemma atSymbol_push (v : Derivation ℚ (Pol n q) (Pol n q)) (F : RingS n q) :
    atSymbol ξ F (p ∘ v) = eval₂Hom p ξ (dx v F) := by
  classical
  rw [coe_eval₂Hom,eval₂_eq']
  have hs : (dx v F).support ⊆ F.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff,dx_coeff] at ha
    apply MvPolynomial.mem_support_iff.mpr
    intro h
    exact ha (by rw [h,map_zero])
  rw [Finset.sum_subset hs (by
    intro a _ ha
    rw [notMem_support_iff.mp ha,map_zero,zero_mul])]
  simp only [atSymbol,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,dx_coeff]

def samples (F : Quadratic.I → Quadratic.I → RingS n q) : Finset (Pol n q) := by
  classical
  exact Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    (F i j).support.image (F i j).coeff

lemma atSymbol_field {F : Quadratic.I → Quadratic.I → RingS n q} (δ : Derivation ℚ K K)
    (hd : ∀ i, δ (ξ i) = 0) {v : Pol n q → K} (hv : ∀ f ∈ samples F, δ (p f) = v f)
    (i j : Quadratic.I) : δ (eval₂Hom p ξ (F i j)) = atSymbol ξ (F i j) v := by
  classical
  rw [coe_eval₂Hom,eval₂_eq',map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he (S : Finset (Fin n)) : δ (∏ k ∈ S, ξ k ^ a k) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih => rw [Finset.prod_insert hk,Derivation.leibniz,ih]; simp [hd]
  have hm : (F i j).coeff a ∈ samples F := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    exact Finset.mem_image_of_mem _ ha
  rw [Derivation.leibniz,he,smul_zero,zero_add,hv _ hm,smul_eq_mul,mul_comm]

def brackets (i j : Quadratic.I) := poisson (horizontal q) (B.six i) (B.six j)

def reads : (Pol n q → K) →ₗ[K] Form K :=
  LinearMap.pi fun i => LinearMap.pi fun j => atSymbol ξ (brackets B i j)

end Gromov.Curved.Conormal.Pencil
end
