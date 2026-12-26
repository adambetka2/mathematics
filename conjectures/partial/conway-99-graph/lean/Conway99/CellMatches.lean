module

public import Conway99.CellVectors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma active_xy (m : y ∈ active G x) : y ∈ across G x := (mem_filter.mp m).1

lemma active_uses (m : y ∈ active G x) : r.uses i y ↔ i = r.tail y ∨ i = r.head y :=
  r.cell_uses (r.label_spec m).1.1 (r.label_spec m).2

lemma tail_ne (m : y ∈ active G x) : r.tail y ≠ r.head y := (r.label_spec m).1.1

lemma inner_adj (m : y ∈ active G x) : G.Adj y (r.inner y) :=
  (r.follows (active_xy m) ((r.active_uses m).mpr (Or.inl rfl)) false).2.1

lemma shift_adj (m : y ∈ active G x) : G.Adj y (r.shift y) :=
  (r.follows (active_xy m) ((r.active_uses m).mpr (Or.inl rfl)) true).2.1

lemma mate_adj (m : y ∈ active G x) : G.Adj y (r.mate y) :=
  (r.follows (active_xy m) ((r.active_uses m).mpr (Or.inr rfl)) false).2.1

lemma either_contact (xy : y ∈ across G x) (xz : z ∈ across G x) (yz : G.Adj y z)
    (a : r.uses i y) (b : r.uses i z) :
    z = r.alongAxis i false y ∨ z = r.alongAxis i true y := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  by_cases e : s = t
  · subst t
    exact Or.inl (r.follows_eq xy (show r.contact i false y z from ⟨xz,yz,s,u,v⟩)).symm
  · rw [complement e] at v
    exact Or.inr (r.follows_eq xy (show r.contact i true y z from ⟨xz,yz,s,u,v⟩)).symm

lemma same_head (m : y ∈ active G x) (xz : z ∈ across G x) (yz : G.Adj y z)
    (a : r.uses (r.head y) z) : z = r.inner y ∨ z = r.mate y := by
  obtain ⟨d,h⟩ := r.label_spec m
  have K := r.either_contact (active_xy m) xz yz ((r.active_uses m).mpr (Or.inr rfl)) a
  rw [(r.fold_cell d h).2] at K
  exact K.symm

lemma same_tail (m : y ∈ active G x) (xz : z ∈ across G x) (yz : G.Adj y z)
    (a : r.uses (r.tail y) z) : z = r.inner y ∨ z = r.shift y :=
  r.either_contact (active_xy m) xz yz ((r.active_uses m).mpr (Or.inl rfl)) a

lemma inner_ne_mate (m : y ∈ active G x) : r.inner y ≠ r.mate y :=
  fun e => (r.mate_data m).2.2.2 (e ▸ (r.inner_data m).2.1)

lemma inner_ne_shift (m : y ∈ active G x) : r.inner y ≠ r.shift y :=
  fun e => (r.shift_data m).2.2.2 (e ▸ (r.inner_data m).2.2)

lemma forbid (m : y ∈ active G x) (n : z ∈ active G x) (yz : G.Adj y z) :
    r.head y ≠ r.tail z ∧ r.tail y ≠ r.head z := by
  constructor
  · intro l
    have H := r.same_head m (active_xy n) yz ((r.active_uses n).mpr (Or.inl l))
    have p : r.head z = r.head y := by
      rcases H with rfl | rfl
      · exact (r.inner_data m).2.2
      · exact (r.mate_data m).2.2.1
    exact r.tail_ne n (p.trans l).symm
  · intro l
    have H := r.same_tail m (active_xy n) yz ((r.active_uses n).mpr (Or.inr l))
    have p : r.tail z = r.tail y := by
      rcases H with rfl | rfl
      · exact (r.inner_data m).2.1
      · exact (r.shift_data m).2.2.1
    exact r.tail_ne n (p.trans l)

lemma inner_cell_hit (d : r.arc i j) (hy : y ∈ r.cell i j) :
    hit G (r.cell i j) y = 1 := by
  have m := r.single_mem d hy
  obtain ⟨te,he⟩ := r.labels d hy
  have E : r.cell i j ∩ G.neighborFinset y = {r.inner y} := by
    ext z
    rw [mem_inter,SimpleGraph.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨n,yz⟩
      have l := r.same_head m (r.cell_across d.1 n) yz ((r.cell_uses d.1 n).mpr (Or.inr he))
      refine l.resolve_right (fun k => (r.mate_data m).2.2.2 ?_)
      rw [← k,(r.labels d n).1,te]
    · rintro rfl
      refine ⟨?_,r.inner_adj m⟩
      have f := (r.label_spec (r.inner_data m).1).2
      rwa [(r.inner_data m).2.1,(r.inner_data m).2.2,te,he] at f
  rw [hit_eq,E,card_singleton]
  rfl

lemma vec_self (d : r.arc i j) (hy : y ∈ r.cell i j) : r.vec i j y = -1 := by
  rw [r.vec_inside d.1 hy,r.inner_cell_hit d hy]
  norm_num

lemma vec_norm (d : r.arc i j) :
    ∑ y, r.vec i j y * r.vec i j y = 28 := by
  rw [r.gram d.1 d.1, sum_congr rfl fun _ hy => r.vec_self d hy, sum_const,r.cell_size d.1]
  norm_num

end Root

end Conway99.Cells
