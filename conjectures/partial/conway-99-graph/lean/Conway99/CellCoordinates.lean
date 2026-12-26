module

public import Conway99.RootAxes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

lemma separate (ij : i ≠ j) (s t : Bool) : r.pt j t ∈ across G (r.pt i s) := by
  refine mem_across.mpr ⟨fun h => ij (r.inj h).1,fun p => ?_⟩
  have E := unique r.h (r.touch i s) (r.touch i (!s)) (r.flip i s) (r.touch j t) p
  exact ij (r.inj E).1

lemma fourth_exists (h : G.IsSRGWith 99 14 1 2) (xa : G.Adj x a) (xb : G.Adj x b)
    (ab : b ∈ across G a) : ∃ y, y ≠ x ∧ G.Adj y a ∧ G.Adj y b := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((common G a b).erase x).card by
    rw [card_erase_of_mem (mem_common.mpr ⟨xa.symm,xb.symm⟩),two h ab]; decide)
  obtain ⟨yx,p⟩ := mem_erase.mp hy
  exact ⟨y,yx,(mem_common.mp p).1.symm,(mem_common.mp p).2.symm⟩

lemma fourth_unique (h : G.IsSRGWith 99 14 1 2) (ab : a ≠ b) (xa : G.Adj x a)
    (xb : G.Adj x b) (yx : y ≠ x) (ya : G.Adj y a) (yb : G.Adj y b)
    (zx : z ≠ x) (za : G.Adj z a) (zb : G.Adj z b) : y = z := by
  have q : z ∈ common G a b := mem_common.mpr ⟨za.symm,zb.symm⟩
  rw [two_eq h ab yx ya.symm yb.symm xa.symm xb.symm, mem_insert,mem_singleton] at q
  exact (q.resolve_right zx).symm

noncomputable def point (i j : Node) (s t : Bool) : V :=
  if p : i ≠ j then
    (fourth_exists r.h (r.touch i s) (r.touch j t) (r.separate p s t)).choose
  else x

lemma sides (ij : i ≠ j) (s t : Bool) :
    r.point i j s t ≠ x ∧ G.Adj (r.point i j s t) (r.pt i s) ∧
    G.Adj (r.point i j s t) (r.pt j t) := by
  rw [point,dite_eq_left ij]
  exact (fourth_exists r.h (r.touch i s) (r.touch j t) (r.separate ij s t)).choose_spec

lemma coords (ij : i ≠ j) (s t : Bool) :
    r.point i j s t ∈ across G x ∧
    common G x (r.point i j s t) = {r.pt i s,r.pt j t} := by
  have d := (mem_across.mp (r.separate ij s t)).1
  obtain ⟨n,u,v⟩ := r.sides ij s t
  exact ⟨mem_across.mpr ⟨n.symm,fun e =>
      d (unique r.h e (r.touch i s) u (r.touch j t) v)⟩,
    two_eq r.h n.symm d (r.touch i s) u (r.touch j t) v⟩

lemma point_eq (ij : i ≠ j) (yx : y ≠ x) (ya : G.Adj y (r.pt i s))
    (yb : G.Adj y (r.pt j t)) : r.point i j s t = y := by
  obtain ⟨n,u,v⟩ := r.sides ij s t
  exact fourth_unique r.h (mem_across.mp (r.separate ij s t)).1 (r.touch i s)
    (r.touch j t) n u v yx ya yb

lemma point_swap (i j : Node) (s t : Bool) : r.point i j s t = r.point j i t s := by
  by_cases ij : i = j
  · simp [point,ij]
  obtain ⟨n,u,v⟩ := r.sides (Ne.symm ij) t s
  exact r.point_eq ij n v u

lemma point_adj (ij : i ≠ j) : G.Adj (r.point i j s t) (r.pt k e) ↔
    (k = i ∧ e = s) ∨ (k = j ∧ e = t) := by
  have K : G.Adj (r.point i j s t) (r.pt k e) ↔ r.pt k e ∈ common G x (r.point i j s t) := by
    simp only [mem_common,r.touch k e,true_and]
  rw [K,(r.coords ij s t).2]
  simp only [mem_insert,mem_singleton]
  constructor
  · exact Or.imp r.inj r.inj
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma point_inj (ij : i ≠ j) (p : r.point i j s t = r.point i j e f) :
    s = e ∧ t = f := by
  obtain ⟨_,u,v⟩ := r.sides ij s t
  rw [p,r.point_adj ij] at u v
  exact ⟨(u.resolve_right (fun k => ij k.1)).2, (v.resolve_left (fun k => ij k.1.symm)).2⟩

lemma different (xy : y ∈ across G x) (ya : G.Adj y (r.pt i s))
    (yb : G.Adj y (r.pt j t)) (ne : r.pt i s ≠ r.pt j t) : i ≠ j := by
  rintro rfl
  have ts : t = !s := by
    have d : s ≠ t := fun k => ne (by rw [k])
    cases s <;> cases t <;> simp_all only [Bool.not_false, Bool.not_true]
  exact independent r.h xy (mem_common.mpr ⟨r.touch i s,ya⟩) (mem_common.mpr ⟨r.touch i t,yb⟩)
    (by rw [ts]; exact r.flip i s)

lemma represent (xy : y ∈ across G x) :
    ∃ i j s t, i ≠ j ∧ r.point i j s t = y := by
  obtain ⟨a,b,ab,k⟩ := card_eq_two.mp (two r.h xy)
  have pa := mem_common.mp (show a ∈ common G x y by rw [k]; simp)
  have pb := mem_common.mp (show b ∈ common G x y by rw [k]; simp)
  obtain ⟨i,s,rfl⟩ := r.onto _ pa.1
  obtain ⟨j,t,rfl⟩ := r.onto _ pb.1
  have d := r.different xy pa.2 pb.2 ab
  exact ⟨i,j,s,t,d,r.point_eq d (mem_across.mp xy).1.symm pa.2 pb.2⟩

end Root

end Conway99.Cells
