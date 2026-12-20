module

public import higher_order_pde.higher_isometric.axis.columns

@[expose] public section

/-! Choose the movable target row to absorb one of the at most n exceptions.
Every other row stays fixed when moving the covector. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]

abbrev Others (r : Fin q) := {u : Fin q // u ≠ r}

def letters (r : Fin q) (z : Others r × Col n) : Index n q := (z.1.val,letter z.2)

lemma letters_inj (r : Fin q) : Function.Injective (letters (n := n) r) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (letter_inj (congrArg Prod.snd h))

def flat (p : Point n q L) (r : Fin q) : Matrix (Others r) (Col n) L :=
  Matrix.of fun u j => p (X (letters r (u,j)))

def rest (r : Fin q) (B : Finset (Index n q)) := B.filter fun t => t.1 ≠ r

def errors (L : Type) [Field L] (r : Fin q) (B : Finset (Index n q)) :
    (↥(rest r B) → L) →ₗ[L] Matrix (Others r) (Col n) L where
  toFun e := Matrix.of fun u j =>
    if h : letters r (u,j) ∈ rest r B then e ⟨letters r (u,j),h⟩ else 0
  map_add' e f := by ext u j; simp only [Matrix.of_apply,Matrix.add_apply]; split <;> simp
  map_smul' c e := by
    ext u j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

lemma vary_flat {p : Point n q L} {B : Finset (Index n q)} (ho : Omit p B) (r : Fin q) :
    Varies (flat p r) (errors L r B) := by
  intro Y
  let g : Others r × Col n → L := fun z => Y z.1 z.2
  let y := Function.extend (letters r) g (0 : Index n q → L)
  let S := indices n q 4 \ B
  obtain ⟨δ,hδ⟩ := prescribe p (ho S Finset.sdiff_disjoint) y
  let e : ↥(rest r B) → L := fun t => y t - δ (p (X t.val))
  refine ⟨δ,e,fun u j => ?_⟩
  let t := letters r (u,j)
  have he : y t = Y u j := (letters_inj r).extend_apply g _ (u,j)
  change Y u j = δ (p (X t)) + (if h : t ∈ rest r B then e ⟨t,h⟩ else 0)
  split
  · rw [← he]
    exact (add_sub_cancel _ _).symm
  · rename_i h
    have ht : t ∈ S := Finset.mem_sdiff.mpr ⟨included.mpr (letter_deg j),
      fun ht => h (Finset.mem_filter.mpr ⟨ht,u.property⟩)⟩
    rw [add_zero,hδ t ht,he]

lemma omit_row (hn : 0 < n) (hq : qThreshold n < q)
    {B : Finset (Index n q)} (hb : B.card ≤ n) : ∃ r : Fin q, (rest r B).card < n := by
  by_cases h : B.Nonempty
  · obtain ⟨t,ht⟩ := h
    refine ⟨t.1,lt_of_lt_of_le (Finset.card_lt_card ?_) hb⟩
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨t,ht,fun h => (Finset.mem_filter.mp h).2 rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨⟨0,by omega⟩,by simpa [rest] using hn⟩

theorem frozen_axis (hn : 0 < n) (hq : qThreshold n < q)
    {p : Point n q L} {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ (r : Fin q) (i : Fin n), ∀ v : Col n → L, (∀ j, j ∉ keep i → v j = 0) →
      (flat p r).mulVec v = 0 → v = 0 := by
  obtain ⟨r,hr⟩ := omit_row hn hq hb
  refine ⟨r,rank_alternative (S := keep) (vary_flat ho r) (fun i => ?_) ?_ ?_⟩
  · rw [keep_card,show Fintype.card (Others r) = q - 1 by
      change Fintype.card {u : Fin q // ¬ u = r} = _
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]]
    omega
  · simpa only [Fintype.card_fin,Fintype.card_coe] using hr
  · intro i j h
    rw [Fintype.card_coe]
    exact hr.trans_le (separation h)

end HigherOrderPDE.HigherIsometric.Axis
