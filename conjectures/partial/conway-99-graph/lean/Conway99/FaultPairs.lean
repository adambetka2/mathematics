module

public import Conway99.CornerTransfer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def parent (y : V) :=
  if G.Adj y (r.pt (r.tail y) true) then r.pt (r.tail y) true else r.pt (r.tail y) false

noncomputable def breaks (a : V) :=
  ((active G x).filter r.Fault).filter fun y => r.parent y = a

lemma mem_breaks : y ∈ r.breaks a ↔ (y ∈ active G x ∧ r.Fault y) ∧ r.parent y = a := by
  rw [breaks,mem_filter,mem_filter]

lemma parent_at (m : y ∈ active G x) (q : G.Adj y (r.pt (r.tail y) s)) :
    r.parent y = r.pt (r.tail y) s := by
  unfold parent
  split
  · rename_i h
    exact congrArg (r.pt (r.tail y)) (r.sign_unique (active_xy m) h q)
  · rename_i h
    cases s
    · rfl
    · exact (h q).elim

lemma parent_exists (m : y ∈ active G x) : ∃ s, G.Adj y (r.pt (r.tail y) s) :=
  (r.active_uses m).mpr (Or.inl rfl)

lemma inner_parent (m : y ∈ active G x) : r.parent (r.inner y) = r.parent y := by
  obtain ⟨s,h⟩ := r.parent_exists m
  have E := r.inner_data m
  have K : G.Adj (r.inner y) (r.pt (r.tail (r.inner y)) s) := by
    rw [E.2.1]
    exact r.follows_sign (active_xy m) h false
  rw [r.parent_at E.1 K,E.2.1,r.parent_at m h]

lemma parent_triangle (m : y ∈ active G x) :
    G.Adj x (r.parent y) ∧ G.Adj x (r.parent (r.shift y)) ∧
    G.Adj (r.parent y) (r.parent (r.shift y)) ∧ G.Adj (r.shift y) (r.parent (r.shift y)) := by
  obtain ⟨s,h⟩ := r.parent_exists m
  have E := r.shift_data m
  have K : G.Adj (r.shift y) (r.pt (r.tail (r.shift y)) (!s)) := by
    rw [E.2.2.1]
    exact r.follows_sign (active_xy m) h true
  rw [r.parent_at E.1 K,r.parent_at m h,E.2.2.1]
  rw [E.2.2.1] at K
  exact ⟨r.touch _ _,r.touch _ _,r.flip _ _,K⟩

lemma shift_parent_eq (m : y ∈ active G x) (n : z ∈ active G x) (u : r.parent y = r.parent z) :
    r.parent (r.shift y) = r.parent (r.shift z) := by
  have p := r.parent_triangle m
  have q := r.parent_triangle n
  rw [u] at p
  exact unique r.h q.1 p.2.1 p.2.2.1 q.2.1 q.2.2.1

lemma pair_link (m : y ∈ active G x) : ∃ b c, common G x y = {r.parent y,b} ∧
    common G x (r.inner y) = {r.parent y,c} ∧ G.Adj b c := by
  obtain ⟨d,q⟩ := r.label_spec m
  obtain ⟨s,t,u⟩ := r.mem_cell.mp q
  have a := r.coords d.1 s t
  have b := r.coords d.1 s (!t)
  have f := (r.sides d.1 s t).2.1
  have v := r.fold_tail d s t
  rw [u] at a v f
  rw [r.parent_at m f,inner,v]
  exact ⟨_,_,a.2,b.2,r.flip _ _⟩

lemma fault_shift (m : y ∈ active G x) (p : r.Fault y) : r.Fault (r.shift y) := by
  intro e
  apply p
  have u := congrArg r.shift e
  rw [(r.shift_data (r.inner_data (r.shift_data m).1).1).2.1,(r.shift_data m).2.1] at u
  exact u.symm

lemma fault_inner (m : y ∈ active G x) (p : r.Fault y) : r.Fault (r.inner y) := by
  intro e
  apply p
  have u := congrArg r.inner e
  rw [r.inner_inner m,r.inner_inner (r.shift_data (r.inner_data m).1).1] at u
  exact u.symm

lemma another_break (u : y ∈ r.breaks a) :
    ∃ z ∈ r.breaks a, z ≠ y ∧ z ≠ r.inner y := by
  obtain ⟨⟨m,p⟩,v⟩ := r.mem_breaks.mp u
  have n := (r.shift_data m).1
  have b := (r.inner_data n).1
  have k := r.fault_shift b (r.fault_inner n (r.fault_shift m p))
  have w := r.shift_parent_eq b n (r.inner_parent n)
  rw [(r.shift_data m).2.1,v] at w
  refine ⟨_,r.mem_breaks.mpr ⟨⟨(r.shift_data b).1,k⟩,w⟩,?_,?_⟩
  · intro l
    have H := congrArg r.shift l
    rw [(r.shift_data b).2.1] at H
    exact (r.inner_adj n).ne H.symm
  · intro l
    have H := congrArg r.shift l
    rw [(r.shift_data b).2.1] at H
    exact p H.symm

end Root

end Conway99.Cells
