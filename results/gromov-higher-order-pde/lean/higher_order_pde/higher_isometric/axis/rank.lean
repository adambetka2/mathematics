module

public import higher_order_pde.higher_isometric.axis.dependence

@[expose] public section

/-! A rank alternative for overlapping coordinate submatrices. -/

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

/-- A matrix which can vary freely up to b infinitesimal errors must
be injective on some member of any family of more than b coordinate
subspaces with pairwise directed differences of size greater than b.
Each member has dimension bounded by the row count. -/
theorem rank_alternative {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L} (move : Varies Z E)
    {S : I → Finset J} (hs : ∀ i, (S i).card ≤ Fintype.card R)
    (hb : Fintype.card B < Fintype.card I)
    (hsep : ∀ i j, i ≠ j → Fintype.card B < (S i \ S j).card) :
    ∃ i, ∀ v : J → L, (∀ j, j ∉ S i → v j = 0) → Z.mulVec v = 0 → v = 0 := by
  classical
  by_contra! h
  choose v hv hz hn using h
  obtain ⟨K,a,ha,hspan,hi⟩ := exists_linearIndependent' L v
  let : Fintype K := Fintype.ofInjective a ha
  have hc := independent_cost (S := S ∘ a) move (fun i => hs (a i)) hi
    (fun i => hz (a i)) (fun i => hv (a i))
  have hns : ¬ Function.Surjective a := fun e => by
    have := Fintype.card_le_of_surjective a e
    omega
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨j,hj⟩ := hns
  have hmem : v j ∈ Submodule.span L (Set.range (v ∘ a)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
  obtain ⟨i,hi'⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h0
    exact hn j (by rw [← hc']; simp [h0])
  apply (hsep (a i) j (hj i)).not_ge
  apply relation_cost (S := S ∘ a) move (fun k => hs (a k)) hi
    (fun k => hz (a k)) (fun k => hv (a k)) hi' Finset.sdiff_subset
  intro l hl
  have e := congrFun hc' l
  rw [hv j l (Finset.mem_sdiff.mp hl).2] at e
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

end HigherOrderPDE.HigherIsometric.Axis
