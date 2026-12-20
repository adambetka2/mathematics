module

public import higher_order_pde.higher_isometric.axis.variation

@[expose] public section

/-! A family of coordinate subspaces with separated supports. A dependence
among the putative kernel vectors forces a whole block of extra equations. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {L J I R B D : Type} [Field L] [Algebra ℝ L]
  [Fintype I] [Fintype J] [Fintype R] [Fintype B] [Fintype D]
  [DecidableEq J]

def pivots (L : Type) [Field L] (p : I → J) : (I → J → L) →ₗ[L] (I → L) where
  toFun w i := w i (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem independent_cost {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L} (move : Varies Z E)
    {S : I → Finset J} (hs : ∀ i, (S i).card ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (hv : Within S v) : Fintype.card I ≤ Fintype.card B := by
  classical
  choose p hp using fun i => Function.ne_iff.mp (hi.ne_zero i)
  change ∀ i, v i (p i) ≠ 0 at hp
  apply count_tests move hs hi hz (pivots L p)
  · intro d
    refine ⟨fun i => (d i / v i (p i)) • v i,fun i j h => ?_,funext fun i => ?_⟩
    · simp [hv i j h]
    · exact div_mul_cancel₀ _ (hp i)
  · intro δ
    let a := fun i => δ (v i (p i)) / v i (p i)
    refine ⟨fun i => (fun j => δ (v i j)) - a i • v i,
      fun i j h => ?_,funext fun i => ?_,fun i => ?_⟩
    · simp [hv i j h]
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hp i)).symm
    · rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hz,smul_zero,sub_zero]

def relation (c : I → L) (T : Finset J) : (I → J → L) →ₗ[L] (↥T → L) where
  toFun w j := ∑ i, c i * w i j
  map_add' _ _ := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum,mul_left_comm]

theorem relation_cost {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L} (move : Varies Z E)
    {S : I → Finset J} (hs : ∀ i, (S i).card ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (hv : Within S v) {c : I → L} {i₀ : I} (hc : c i₀ ≠ 0)
    {T : Finset J} (ht : T ⊆ S i₀) (hr : ∀ j ∈ T, (∑ i, c i * v i j) = 0) :
    T.card ≤ Fintype.card B := by
  classical
  rw [← Fintype.card_coe]
  apply count_tests move hs hi hz (relation c T)
  · intro d
    let w : I → J → L := fun i j => if i = i₀ then
      if h : j ∈ T then d ⟨j,h⟩ / c i₀ else 0 else 0
    refine ⟨w,fun i j h => ?_,funext fun j => ?_⟩
    · by_cases h' : i = i₀
      · subst i
        simp [w, mt (@ht j) h]
      · simp [w,h']
    · change ∑ i, c i * w i j = d j
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · simp [w,j.property,mul_div_cancel₀ _ hc]
      · intro i _ h
        simp [w,h]
  · intro δ
    let a := fun i => δ (c i) / c i
    refine ⟨fun i => (fun j => δ (v i j)) + a i • v i,
      fun i j h => ?_,funext fun j => ?_,fun i => ?_⟩
    · simp [hv i j h]
    · change ∑ i, c i * (δ (v i j) + a i * v i j) = 0
      rw [← map_zero δ,← hr j j.property,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      by_cases h : c i = 0
      · simp [h]
      · rw [mul_add,← mul_assoc,show c i * a i = δ (c i) from mul_div_cancel₀ _ h,
            mul_comm (δ (c i))]
    · rw [Matrix.mulVec_add,Matrix.mulVec_smul,hz,smul_zero,add_zero]

end HigherOrderPDE.HigherIsometric.Axis
