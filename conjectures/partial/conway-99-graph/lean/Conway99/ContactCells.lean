module

public import Conway99.AxisContacts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma complement {s t : Bool} (k : s ≠ t) : t = !s := by
  cases s <;> cases t <;> simp_all

lemma contact_at (q : r.contact i e y z) (xy : y ∈ across G x) (ys : G.Adj y (r.pt i s)) :
    G.Adj z (r.pt i (if e then !s else s)) := by
  obtain ⟨u,l,m⟩ := q.2.2
  rwa [r.sign_unique xy ys l]

lemma same_out (d : r.arc i j) (hy : y ∈ r.cell i j) (c : r.contact j false y z) :
    z ∉ r.cell i j := by
  intro hz
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  obtain ⟨e,f,rfl⟩ := r.mem_cell.mp hz
  have E : t = f := r.sign_unique c.1
    (r.contact_at c (r.coords d.1 s t).1 (r.sides d.1 s t).2.2) (r.sides d.1 e f).2.2
  subst f
  have ne : s ≠ e := fun k => c.2.1.ne (by rw [k])
  exact (r.arc_iff d.1 s t).mp d (complement ne ▸ c.2.1)

lemma change_out (d : r.arc i j) (hy : y ∈ r.cell i j) (c : r.contact i true y z) :
    z ∉ r.cell i j := by
  intro hz
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  obtain ⟨e,f,rfl⟩ := r.mem_cell.mp hz
  have xy := (r.coords d.1 s t).1
  have E : (!s) = e := r.sign_unique c.1
    (r.contact_at c xy (r.sides d.1 s t).2.1) (r.sides d.1 e f).2.1
  subst e
  by_cases q : t = f
  · subst f
    exact (r.arc_iff d.1 s t).mp d c.2.1
  have k := r.follows_eq xy (show r.contact j true (r.point i j s t) (r.point i j (!s) f) from
    ⟨c.1,c.2.1,t,(r.sides d.1 s t).2.2, by rw [complement q]; exact (r.sides d.1 _ _).2.2⟩)
  rw [r.fold_head d] at k
  exact (Bool.not_eq_self s).mp (r.point_inj d.1 k.symm).1

lemma same_forces (ij : i ≠ j) (hy : y ∈ r.cell i j) (c : r.contact j false y z)
    (out : z ∉ r.cell i j) : r.arc i j := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  apply r.of_missing (t := t) ij
  intro b
  have p := (r.bond_iff j i t s).mp b
  rw [r.point_swap j i t s,r.point_swap j i t (!s)] at p
  have k : r.contact j false (r.point i j s t) (r.point i j (!s) t) :=
    ⟨(r.coords ij _ _).1,p,t,(r.sides ij _ _).2.2,(r.sides ij _ _).2.2⟩
  have eq := r.contact_unique (r.coords ij _ _).1 c k
  exact out (eq.symm ▸ r.belongs i j (!s) t)

lemma change_forces (ij : i ≠ j) (hy : y ∈ r.cell i j) (c : r.contact i true y z)
    (out : z ∉ r.cell i j) : r.arc i j := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  apply r.of_missing (t := t) ij
  intro b
  have p := (r.bond_iff j i t s).mp b
  rw [r.point_swap j i t s,r.point_swap j i t (!s)] at p
  have k : r.contact i true (r.point i j s t) (r.point i j (!s) t) :=
    ⟨(r.coords ij _ _).1,p,s,(r.sides ij _ _).2.1,(r.sides ij _ _).2.1⟩
  have eq := r.contact_unique (r.coords ij _ _).1 c k
  exact out (eq.symm ▸ r.belongs i j (!s) t)

lemma same_cell (d : r.arc i j) (hy : y ∈ r.cell i j) :
    ∃ k, r.arc k j ∧ k ≠ i ∧ r.alongAxis j false y ∈ r.cell k j := by
  have xy := r.cell_across d.1 hy
  have m := r.follows xy ((r.cell_uses d.1 hy).mpr (Or.inr rfl)) false
  obtain ⟨s,_,p⟩ := m.2.2
  obtain ⟨k,jk,v⟩ := r.uses_cell m.1 (show r.uses j _ from ⟨s,p⟩)
  rw [r.swap_cell] at v
  have ki : k ≠ i := fun e => r.same_out d hy m (e ▸ v)
  have no : y ∉ r.cell k j := fun h =>
    ki (((r.cell_uses d.1 hy).mp ((r.cell_uses jk.symm h).mpr (Or.inl rfl))).resolve_right jk.symm)
  exact ⟨k,r.same_forces jk.symm v (r.contact_symm xy m) no,ki,v⟩

lemma change_cell (d : r.arc i j) (hy : y ∈ r.cell i j) :
    ∃ l, r.arc i l ∧ l ≠ j ∧ r.alongAxis i true y ∈ r.cell i l := by
  have xy := r.cell_across d.1 hy
  have m := r.follows xy ((r.cell_uses d.1 hy).mpr (Or.inl rfl)) true
  obtain ⟨s,_,p⟩ := m.2.2
  obtain ⟨l,il,v⟩ := r.uses_cell m.1 (show r.uses i _ from ⟨!s,p⟩)
  have lj : l ≠ j := fun e => r.change_out d hy m (e ▸ v)
  have no : y ∉ r.cell i l := fun h =>
    lj (((r.cell_uses d.1 hy).mp ((r.cell_uses il h).mpr (Or.inr rfl))).resolve_left il.symm)
  exact ⟨l,r.change_forces il v (r.contact_symm xy m) no,lj,v⟩

end Root

end Conway99.Cells
