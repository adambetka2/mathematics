module

public import Conway99.ContactCells

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

include r in
lemma carry {a' b' y' z' : V}
    (xa : G.Adj x a) (xa' : G.Adj x a') (aa' : G.Adj a a')
    (xb : G.Adj x b) (xb' : G.Adj x b') (bb' : G.Adj b b') (ab : b ∈ across G a)
    (yn : y ≠ x) (zn : z ≠ x) (ya : G.Adj y a) (za : G.Adj z a)
    (yb : G.Adj y b) (zb' : G.Adj z b') (yz : G.Adj y z)
    (yn' : y' ≠ x) (zn' : z' ≠ x) (ya' : G.Adj y' a') (za' : G.Adj z' a')
    (y'b : G.Adj y' b) (z'b' : G.Adj z' b') : G.Adj y' z' := by
  obtain ⟨i,s,rfl⟩ := r.onto _ xa
  obtain ⟨j,t,rfl⟩ := r.onto _ xb
  have E := unique r.h xa xa' aa' (r.touch i (!s)) (r.flip i s)
  have F := unique r.h xb xb' bb' (r.touch j (!t)) (r.flip j t)
  subst a' b'
  have ij : i ≠ j := by
    rintro rfl
    by_cases q : s = t
    · exact (mem_across.mp ab).1 (by rw [q])
    · exact (mem_across.mp ab).2 (by rw [complement q]; exact r.flip _ _)
  have bond : r.bond i j s := (r.bond_iff i j s t).mpr (by
    rwa [r.point_eq ij yn ya yb,r.point_eq ij zn za zb'])
  have l := (r.bond_iff i j (!s) t).mp (r.other_bond ij bond)
  rwa [r.point_eq ij yn' ya' y'b,r.point_eq ij zn' za' z'b'] at l

lemma shifts_adjacent (cv : Covered G) (d : r.arc i j) (s t : Bool) :
    G.Adj (r.alongAxis i true (r.point i j s t))
      (r.alongAxis i true (r.point i j s (!t))) := by
  have ys := r.sides d.1 s t
  have zs := r.sides d.1 s (!t)
  have xy := (r.coords d.1 s t).1
  have xz := (r.coords d.1 s (!t)).1
  have cy := r.follows xy ⟨s,ys.2.1⟩ true
  have cz := r.follows xz ⟨s,zs.2.1⟩ true
  have n (v : V) (xv : v ∈ across G x) : v ≠ r.pt i s :=
    fun e => (mem_across.mp xv).2 (e.symm ▸ r.touch _ _)
  obtain ⟨p⟩ := root_exists r.h cv (r.pt i s)
  exact p.carry (r.touch i s).symm (r.flip i s) (r.touch _ _)
    ys.2.1.symm zs.2.1.symm ((r.bond_iff i j s t).mp (r.along d s)) xy
    (mem_across.mp (r.separate d.1 s t)).1.symm
    (mem_across.mp (r.separate d.1 s (!t))).1.symm
    (r.touch _ _).symm (r.touch _ _).symm ys.2.2.symm zs.2.2.symm (r.flip _ _)
    (n _ cy.1) (n _ cz.1) (r.contact_at cy xy ys.2.1) (r.contact_at cz xz zs.2.1)
    cy.2.1.symm cz.2.1.symm

lemma fold_shift (d : r.arc i j) (hy : y ∈ r.cell i j)
    (ad : G.Adj (r.alongAxis i true y) (r.alongAxis i true (r.alongAxis i false y))) :
    r.alongAxis i true (r.alongAxis i false y) =
      r.alongAxis i false (r.alongAxis i true y) := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  rw [r.fold_tail d] at ad ⊢
  have cy := r.follows (r.coords d.1 s t).1 ⟨s,(r.sides d.1 s t).2.1⟩ true
  have cz := r.follows (r.coords d.1 s (!t)).1 ⟨s,(r.sides d.1 s (!t)).2.1⟩ true
  exact (r.follows_eq cy.1 (show r.contact i false _ _ from
    ⟨cz.1, ad,!s,r.follows_sign (r.coords d.1 s t).1
      (r.sides d.1 s t).2.1 true,r.follows_sign (r.coords d.1 s (!t)).1
      (r.sides d.1 s (!t)).2.1 true⟩)).symm

lemma fold_cell (d : r.arc i j) (hy : y ∈ r.cell i j) :
    r.alongAxis i false y ∈ r.cell i j ∧
    r.alongAxis j true y = r.alongAxis i false y := by
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  rw [r.fold_tail d, r.fold_head d]
  exact ⟨r.belongs _ _ _ _,rfl⟩

lemma shift_cell (cv : Covered G) (d : r.arc i j) (hy : y ∈ r.cell i j)
    (b : r.arc i l) (q : r.alongAxis i true y ∈ r.cell i l) :
    r.alongAxis i true (r.alongAxis i false y) ∈ r.cell i l := by
  rw [r.fold_shift d hy]
  · exact (r.fold_cell b q).1
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp hy
  rw [r.fold_tail d]
  exact r.shifts_adjacent cv d s t

end Root

end Conway99.Cells
