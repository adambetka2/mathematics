module

public import Gromov.TheoryResult.Generic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open Matrix LinearMap Module
variable {R J L T K : Type} [Field K] [CharZero K] [Fintype R] [Fintype J] [Fintype L]
    {M : Matrix R J K} {P : (L → K) →ₗ[K] (R → K)}
    {δ : (R → K) →ₗ[K] Diff K} {y : R → K} {z : J → K} {w : L → K}

def Constant (P : (L → K) →ₗ[K] (R → K)) :=
  ∀ (e : Diff K) v, e ∘ P v = P (e ∘ v)

open Classical in
def Movable (M : Matrix R J K) :=
  ∀ j, ∃ δ : (R → K) →ₗ[K] Diff K, ∀ v r t, δ v (M r t) = if t = j then v r else 0

def response (δ : (R → K) →ₗ[K] Diff K) (y : R → K) : Module.End K (R → K) where
  toFun := fun v => (δ v) ∘ y
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [CharZero K] in
lemma too_few (h : Fintype.card J + Fintype.card L < Fintype.card R)
    (M : Matrix R J K) (P : (L → K) →ₗ[K] (R → K)) :
    ¬Function.Surjective (M.mulVecLin.coprod P) := by
  intro hi
  have he := finrank_le_finrank_of_surjective hi
  rw [finrank_prod,finrank_pi,finrank_pi,finrank_pi] at he
  omega

omit [Fintype L] [Fintype R] in
lemma differentiate {j : J} [DecidableEq J]
    (hd : ∀ v r t, δ v (M r t) = if t = j then v r else 0)
    (hp : Constant P) (h : y = M *ᵥ z + P w) (v : R → K) :
    (response δ y - z j • (1 : Module.End K (R → K))) v =
      (M.mulVecLin.coprod P) (δ v ∘ z,δ v ∘ w) := by
  funext r
  rw [coprod_apply,mulVecLin_apply,Pi.add_apply,← hp (δ v) w]
  change δ v (y r) - z j * v r = _ + δ v (P w r)
  rw [h,Pi.add_apply,map_add]
  simp only [mulVec,dotProduct,map_sum,Derivation.leibniz,hd,smul_eq_mul,
    Finset.sum_add_distrib,Function.comp_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

lemma unique_zero (hd : Fintype.card J + Fintype.card L < Fintype.card R)
    (hm : Movable M) (hp : Constant P) (h : 0 = M *ᵥ z + P w) : z = 0 := by
  classical
  ext j
  by_contra hn
  change z j ≠ 0 at hn
  obtain ⟨δ,hδ⟩ := hm j
  apply too_few hd M P
  intro v
  let u := -(z j)⁻¹ • v
  refine ⟨_,(differentiate hδ hp h u).symm.trans ?_⟩
  ext r
  simp [u,response]
  field_simp

lemma eigen {j : J} [DecidableEq J]
    (hs : Fintype.card J + Fintype.card L < Fintype.card R)
    (hd : ∀ v r t, δ v (M r t) = if t = j then v r else 0)
    (hp : Constant P) (h : y = M *ᵥ z + P w) :
    (response δ y).HasEigenvalue (z j) := by
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def]
  intro hz
  apply too_few hs M P
  intro v
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective (ker_eq_bot.mp hz) v
  exact ⟨_,(differentiate hd hp h u).symm.trans hu⟩

theorem finite_coefficients (hs : Fintype.card J + Fintype.card L < Fintype.card R)
    (hm : Movable M) (A : T → (L → K) →ₗ[K] (R → K)) (hp : ∀ t, Constant (A t))
    (u : T → J → K) (v : T → L → K) (h : ∀ t, y = M *ᵥ u t + A t (v t)) :
    (Set.range u).Finite := by
  classical
  choose D hD using hm
  refine (Set.Finite.pi (fun j => (response (D j) y).finite_hasEigenvalue)).subset ?_
  rintro _ ⟨t,rfl⟩ j _
  exact eigen hs (hD j) (hp t) (h t)

end Gromov.Theory
end
