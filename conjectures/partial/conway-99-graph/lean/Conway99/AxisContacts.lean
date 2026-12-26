module

public import Conway99.RootCells

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma sign_unique (xy : y ∈ across G x) (a : G.Adj y (r.pt i s))
    (b : G.Adj y (r.pt i t)) : s = t := by
  by_contra ne
  exact r.different xy a b (fun e => ne (r.inj e).2) rfl

def contact (i : Node) (e : Bool) (y z : V) :=
  z ∈ across G x ∧ G.Adj y z ∧ ∃ s,
    G.Adj y (r.pt i s) ∧ G.Adj z (r.pt i (if e then !s else s))

lemma contact_symm (xy : y ∈ across G x) (p : r.contact i e y z) : r.contact i e z y := by
  obtain ⟨_,yz,s,a,b⟩ := p
  refine ⟨xy,yz.symm,_,b,?_⟩
  cases e <;> simpa using a

lemma contact_unique (xy : y ∈ across G x) (p : r.contact i e y z)
    (q : r.contact i e y v) : z = v := by
  obtain ⟨xz,yz,s,ys,zs⟩ := p
  obtain ⟨xv,yv,t,yt,vt⟩ := q
  have st := r.sign_unique xy ys yt
  subst t
  cases e
  · exact unique r.h ys yz zs.symm yv vt.symm
  · have ne : y ≠ r.pt i (!s) := fun h =>
      (mem_across.mp xy).2 (h.symm ▸ r.touch _ _)
    have nz : z ≠ r.pt i s := fun h => (mem_across.mp xz).2 (h.symm ▸ r.touch _ _)
    have nv : v ≠ r.pt i s := fun h => (mem_across.mp xv).2 (h.symm ▸ r.touch _ _)
    exact fourth_unique r.h ne ys.symm (r.flip _ _) nz yz.symm zs nv yv.symm vt

lemma contact_exists (xy : y ∈ across G x) (a : r.uses i y) (e : Bool) :
    ∃ z, r.contact i e y z := by
  obtain ⟨s,ys⟩ := a
  cases e
  · obtain ⟨z,yz,sz⟩ := triangle r.h ys
    have q : z ∈ tips G y x := mem_tips.mpr ⟨yz,_,mem_common.mpr ⟨ys,r.touch i s⟩,sz.symm⟩
    exact ⟨z,tip_across r.h xy q,yz,s,ys,sz.symm⟩
  · have q : r.pt i (!s) ∈ across G y := by
      have n := (mem_across.mp xy).2
      refine mem_across.mpr ⟨fun h => n (h.symm ▸ r.touch _ _),fun b => ?_⟩
      exact (Bool.not_eq_self s).mp (r.sign_unique xy b ys)
    obtain ⟨z,n,yz,zs⟩ := fourth_exists r.h ys.symm (r.flip i s) q
    have l : z ∈ across G x := by
      refine mem_across.mpr ⟨fun e => (mem_across.mp xy).2 (e.symm ▸ yz),fun xz => ?_⟩
      exact n (unique r.h (r.touch i (!s)) xz zs.symm (r.touch _ _) (r.flip _ _).symm)
    exact ⟨z,l,yz.symm,s,ys,zs⟩

noncomputable def alongAxis (i : Node) (e : Bool) (y : V) : V := by
  classical
  exact if p : ∃ z, r.contact i e y z then p.choose else x

lemma follows (xy : y ∈ across G x) (a : r.uses i y) (e : Bool) :
    r.contact i e y (r.alongAxis i e y) := by
  have l := r.contact_exists xy a e
  rw [alongAxis,dite_eq_left l]
  exact l.choose_spec

lemma follows_eq (xy : y ∈ across G x) (c : r.contact i e y z) :
    r.alongAxis i e y = z := by
  obtain ⟨s,a,_⟩ := c.2.2
  exact r.contact_unique xy (r.follows xy ⟨s,a⟩ e) c

lemma returns (xy : y ∈ across G x) (a : r.uses i y) (e : Bool) :
    r.alongAxis i e (r.alongAxis i e y) = y := by
  have m := r.follows xy a e
  exact r.follows_eq m.1 (r.contact_symm xy m)

lemma follows_sign (xy : y ∈ across G x) (a : G.Adj y (r.pt i s)) (e : Bool) :
    G.Adj (r.alongAxis i e y) (r.pt i (if e then !s else s)) := by
  obtain ⟨_,_,u,b,c⟩ := r.follows xy ⟨s,a⟩ e
  rwa [r.sign_unique xy a b]

lemma fold_tail (d : r.arc i j) (s t : Bool) :
    r.alongAxis i false (r.point i j s t) = r.point i j s (!t) :=
  r.follows_eq (r.coords d.1 s t).1 ⟨(r.coords d.1 s (!t)).1,
    (r.bond_iff i j s t).mp (r.along d s),s,(r.sides d.1 s t).2.1,(r.sides d.1 s (!t)).2.1⟩

lemma fold_head (d : r.arc i j) (s t : Bool) :
    r.alongAxis j true (r.point i j s t) = r.point i j s (!t) :=
  r.follows_eq (r.coords d.1 s t).1 ⟨(r.coords d.1 s (!t)).1,
    (r.bond_iff i j s t).mp (r.along d s),t,(r.sides d.1 s t).2.2,(r.sides d.1 s (!t)).2.2⟩

end Root

end Conway99.Cells
