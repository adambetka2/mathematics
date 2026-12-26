module

public import Conway99.LooseCells

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

abbrev Dart := Node × Node × Bool

noncomputable def singles : Finset Dart :=
  univ.filter fun p => r.single p.1 p.2.1 p.2.2

lemma in_singles : (i,j,s) ∈ r.singles ↔ r.single i j s := by simp [singles]

lemma singles_size : 2 * r.singles.card ≤ (loose G x).card := by
  let S := (univ : Finset Bool) ×ˢ r.singles
  let f (p : Bool × Dart) := r.point p.2.1 p.2.2.1 (!p.2.2.2) p.1
  have E : 2 * r.singles.card = S.card := by simp [S]
  rw [E]
  apply card_le_card_of_injOn f
  · rintro ⟨t,i,j,s⟩ h
    exact r.single_loose (r.in_singles.mp (mem_product.mp h).2) t
  · rintro ⟨t,i,j,s⟩ h ⟨u,k,l,v⟩ m e
    have d := r.in_singles.mp (mem_product.mp h).2
    have p := r.in_singles.mp (mem_product.mp m).2
    change r.point i j (!s) t = r.point k l (!v) u at e
    have a := r.belongs i j (!s) t
    rw [e] at a
    rcases r.cell_eq_or d.1 p.1 a (r.belongs k l (!v) u) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [r.single_unique d p,(r.point_inj d.1 e).2]
    · exact (r.single_ne d p).elim

noncomputable def source (p : Dart) := r.pt p.1 p.2.2

noncomputable def outgoing (a : V) := r.singles.filter fun p => r.source p = a

noncomputable def incoming (j : Node) := r.singles.filter fun p => p.2.1 = j

lemma in_outgoing : (i,j,s) ∈ r.outgoing a ↔ r.single i j s ∧ r.pt i s = a := by
  rw [outgoing,mem_filter,in_singles]; rfl

lemma in_incoming : (i,j,s) ∈ r.incoming k ↔ r.single i j s ∧ j = k := by
  simp only [incoming,mem_filter,in_singles]

lemma outgoing_le (a : V) : (r.outgoing a).card ≤ r.singles.card :=
  card_le_card (filter_subset _ _)

lemma incoming_le (i : Node) : (r.incoming i).card ≤ r.singles.card :=
  card_le_card (filter_subset _ _)

lemma outgoing_sum : ∑ a, (r.outgoing a).card = r.singles.card := by
  simpa only [outgoing,mem_univ,filter_true] using
    sum_card_fiberwise_eq_card_filter r.singles univ r.source

lemma incoming_sum : ∑ i, (r.incoming i).card = r.singles.card := by
  simpa only [incoming,mem_univ,filter_true] using
    sum_card_fiberwise_eq_card_filter r.singles univ (fun p => p.2.1)

lemma incoming_two (p : r.single i j s) (q : r.single k j t) (u : i ≠ k) :
    2 ≤ (r.incoming j).card := by
  have n : (i,j,s) ≠ (k,j,t) := fun e => u (congrArg Prod.fst e)
  rw [← card_pair n]
  exact card_le_card (insert_subset (r.in_incoming.mpr ⟨p,rfl⟩)
    (singleton_subset_iff.mpr (r.in_incoming.mpr ⟨q,rfl⟩)))

lemma outgoing_two (p : r.single i j s) (q : r.single i k s) (u : j ≠ k) :
    2 ≤ (r.outgoing (r.pt i s)).card := by
  have n : (i,j,s) ≠ (i,k,s) := fun e => u (congrArg (fun p : Dart => p.2.1) e)
  rw [← card_pair n]
  exact card_le_card (insert_subset (r.in_outgoing.mpr ⟨p,rfl⟩)
    (singleton_subset_iff.mpr (r.in_outgoing.mpr ⟨q,rfl⟩)))

end Root

end Conway99.Cells
