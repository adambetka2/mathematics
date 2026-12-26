module

public import Conway99.LooseCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

def single (i j : Node) (s : Bool) :=
  i ≠ j ∧ r.bond i j s ∧ ¬ r.bond i j (!s) ∧ ∀ t, ¬ r.bond j i t

noncomputable instance (i j : Node) (s : Bool) : Decidable (r.single i j s) :=
  inferInstanceAs (Decidable (i ≠ j ∧ r.bond i j s ∧ ¬ r.bond i j (!s) ∧ ∀ t, ¬ r.bond j i t))

lemma point_opposite (ij : i ≠ j) (s t : Bool) :
    common G x (r.point i j (!s) (!t)) = tips G x (r.point i j s t) := by
  rw [(r.coords ij _ _).2,r.point_tips ij]

lemma point_pos (ij : i ≠ j) (s t : Bool) :
    r.point i j s t ∈ exceptional G x ↔ ¬ r.bond i j s ∧ ¬ r.bond j i t := by
  have E := (r.coords ij s t).1
  simp only [exceptional,mem_filter,E,true_and,sign_one r.h E,r.point_dirs ij]
  split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,and_self,and_true,
    and_false,add_zero,zero_add] <;> decide

lemma point_neg (ij : i ≠ j) (s t : Bool) :
    r.point i j s t ∈ excess G x ↔
      r.bond i j s ∧ r.bond j i t ∧ ¬r.bond i j (!s) ∧ ¬r.bond j i (!t) := by
  have E := (r.coords ij s t).1
  simp only [excess,mem_filter,E,true_and,
    sign_minus r.h E (r.coords ij (!s) (!t)).1 (r.point_opposite ij s t),r.point_dirs ij]
  split_ifs <;> first | omega | grind

lemma point_loose (ij : i ≠ j) (s t : Bool) :
    r.point i j s t ∈ loose G x ↔
      ¬r.bond i j s ∧ ¬r.bond j i t ∧ (¬r.bond i j (!s) ∨ ¬r.bond j i (!t)) := by
  rw [loose_iff r.h (r.coords ij s t).1 (r.coords ij (!s) (!t)).1 (r.point_opposite ij s t),
    r.point_dirs ij,r.point_dirs ij]
  split_ifs <;> first | omega | grind

lemma single_loose (d : r.single i j s) (t : Bool) : r.point i j (!s) t ∈ loose G x :=
  (r.point_loose d.1 _ _).mpr ⟨d.2.2.1,d.2.2.2 t,Or.inr (d.2.2.2 _)⟩

lemma single_unique (d : r.single i j s) (p : r.single i j t) : s = t := by
  by_contra q
  exact d.2.2.1 (by rw [← complement q]; exact p.2.1)

lemma single_ne (d : r.single i j s) (p : r.single j i t) : False := d.2.2.2 t p.2.1

lemma loose_pair (ij : i ≠ j) (p : r.point i j s t ∈ loose G x) :
    r.point i j (!s) t ∈ loose G x ∨ r.point i j s (!t) ∈ loose G x := by
  obtain ⟨u,v,w|w⟩ := (r.point_loose ij _ _).mp p
  · exact Or.inl ((r.point_loose ij _ _).mpr ⟨w,v,Or.inl (by simpa)⟩)
  · exact Or.inr ((r.point_loose ij _ _).mpr ⟨u,w,Or.inr (by simpa)⟩)

include r in
lemma loose_not_one : (loose G x).card ≠ 1 := by
  intro h
  obtain ⟨y,e⟩ := card_eq_one.mp h
  have hy : y ∈ loose G x := by rw [e]; simp
  obtain ⟨i,j,s,t,d,rfl⟩ := r.represent (mem_filter.mp (loose_sub _ _ hy)).1
  rcases r.loose_pair d hy with q | q
  · rw [e,mem_singleton] at q
    exact (Bool.not_eq_self _).mp (r.point_inj d q).1
  · rw [e,mem_singleton] at q
    exact (Bool.not_eq_self _).mp (r.point_inj d q).2

lemma single_at (ij : i ≠ j) (p : r.point i j s t ∈ loose G x)
    (n : r.point i j s (!t) ∉ exceptional G x) : r.single j i (!t) := by
  obtain ⟨u,v,w⟩ := (r.point_loose ij _ _).mp p
  have h : r.bond j i (!t) := by
    by_contra k
    exact n ((r.point_pos ij _ _).mpr ⟨u,k⟩)
  refine ⟨ij.symm,h,by simpa,fun a => ?_⟩
  by_cases q : a = s
  · rwa [q]
  rw [complement (Ne.symm q)]
  exact w.resolve_right (not_not.mpr h)

lemma single_other (ij : i ≠ j) (p : r.point i j s t ∈ loose G x)
    (n : r.point i j (!s) t ∉ exceptional G x) : r.single i j (!s) := by
  rw [r.point_swap] at p n
  exact r.single_at ij.symm p n

lemma small_single (n : (exceptional G x).card = 2)
    (ij : i ≠ j) (p : r.point i j s t ∈ loose G x) :
    r.single i j (!s) ∨ r.single j i (!t) := by
  by_cases q : r.point i j (!s) t ∈ exceptional G x
  · refine Or.inr (r.single_at ij p ?_)
    intro u
    have e : r.point i j s t ≠ r.point i j (!s) t := fun k =>
      (Bool.not_eq_self _).mp (r.point_inj ij k).1.symm
    have l := eq_of_subset_of_card_le
      (insert_subset (loose_sub _ _ p) (singleton_subset_iff.mpr q)) (by rw [n,card_pair e])
    rw [← l,mem_insert,mem_singleton] at u
    exact (Bool.not_eq_self t).mp (u.elim (fun e => (r.point_inj ij e).2)
      (fun e => (r.point_inj ij e).2))
  · exact Or.inl (r.single_other ij p q)

end Root

end Conway99.Cells
