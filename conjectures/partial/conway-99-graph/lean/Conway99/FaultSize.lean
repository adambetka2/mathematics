module

public import Conway99.SquareDefects

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma break_inner (m : y ∈ r.breaks a) : r.inner y ∈ r.breaks a := by
  obtain ⟨⟨p,h⟩,e⟩ := r.mem_breaks.mp m
  exact r.mem_breaks.mpr ⟨⟨(r.inner_data p).1,r.fault_inner p h⟩,(r.inner_parent p).trans e⟩

lemma break_size (m : y ∈ r.breaks a) : 4 ≤ (r.breaks a).card := by
  obtain ⟨z,h,b,d⟩ := r.another_break m
  have p := (r.mem_breaks.mp m).1.1
  have q := (r.mem_breaks.mp h).1.1
  have n : Disjoint ({y,r.inner y} : Finset V) {z,r.inner z} := by
    refine disjoint_left.mpr ?_
    intro u v w
    simp only [mem_insert,mem_singleton] at v w
    have e : y ≠ r.inner z := fun e => d (e ▸ (r.inner_inner q).symm)
    have l : r.inner y ≠ r.inner z := fun t => b
      ((r.inner_inner q).symm.trans ((congrArg r.inner t.symm).trans (r.inner_inner p)))
    rcases v with rfl|rfl <;> rcases w with t|t
    · exact b t.symm
    · exact e t
    · exact d t.symm
    · exact l t
  have K := card_le_card (union_subset
    (insert_subset m (singleton_subset_iff.mpr (r.break_inner m)))
    (insert_subset h (singleton_subset_iff.mpr (r.break_inner h))))
  rw [card_union_of_disjoint n,card_pair (r.inner_adj p).ne,card_pair (r.inner_adj q).ne] at K
  exact K

lemma loss_size : r.loss = 0 ∨ 8 ≤ r.loss := by
  unfold loss errors
  rw [sum_boole]
  let S := (active G x).filter r.Fault
  rcases S.eq_empty_or_nonempty with e|⟨y,h⟩
  · exact Or.inl (by change (S.card : ℤ) = 0; rw [e];simp)
  obtain ⟨m,p⟩ := mem_filter.mp h
  have t := (r.parent_triangle m).2.2.1.ne
  have d : Disjoint (r.breaks (r.parent y)) (r.breaks (r.parent (r.shift y))) :=
    disjoint_left.mpr fun _ u v => t ((r.mem_breaks.mp u).2.symm.trans (r.mem_breaks.mp v).2)
  have K := card_le_card (show r.breaks (r.parent y) ∪ r.breaks (r.parent (r.shift y)) ⊆ S
    from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint d] at K
  have := r.break_size (r.mem_breaks.mpr ⟨⟨m,p⟩,rfl⟩)
  have := r.break_size (r.mem_breaks.mpr ⟨⟨(r.shift_data m).1,r.fault_shift m p⟩,rfl⟩)
  change _ ∨ 8 ≤ (S.card : ℤ)
  omega

end Root

end Conway99.Cells
