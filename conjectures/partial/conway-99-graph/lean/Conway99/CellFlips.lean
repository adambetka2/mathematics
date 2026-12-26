module

public import Conway99.CellCoordinates

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

section

variable {full : Bool} (r : Root G x full)

def bond (i j : Node) (s : Bool) :=
  G.Adj (r.point i j s true) (r.point i j s false)

def arc (i j : Node) := i ≠ j ∧ ∀ t, ¬ r.bond j i t

noncomputable instance (i j : Node) (s : Bool) : Decidable (r.bond i j s) :=
  inferInstanceAs (Decidable (G.Adj _ _))

noncomputable instance (i j : Node) : Decidable (r.arc i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ ∀ t, ¬ r.bond j i t))

lemma bond_iff (i j : Node) (s t : Bool) :
    r.bond i j s ↔ G.Adj (r.point i j s t) (r.point i j s (!t)) := by
  cases t
  · exact ⟨fun h => h.symm,fun h => h.symm⟩
  · exact Iff.rfl

lemma point_tips (ij : i ≠ j) (s t : Bool) :
    tips G x (r.point i j s t) = {r.pt i (!s),r.pt j (!t)} := by
  have K := (r.coords ij s t)
  have f : r.pt i (!s) ∈ tips G x (r.point i j s t) := mem_tips.mpr
    ⟨r.touch _ _,_,mem_common.mpr ⟨r.touch _ _,(r.sides ij s t).2.1⟩,(r.flip _ _).symm⟩
  have g : r.pt j (!t) ∈ tips G x (r.point i j s t) := mem_tips.mpr
    ⟨r.touch _ _,_,mem_common.mpr ⟨r.touch _ _,(r.sides ij s t).2.2⟩,(r.flip _ _).symm⟩
  exact (eq_of_subset_of_card_le (insert_subset f (singleton_subset_iff.mpr g))
    (by rw [tips_card r.h K.1, card_pair (mem_across.mp (r.separate ij (!s) (!t))).1])).symm

lemma link (ij : i ≠ j) (s t : Bool) :
    hit G (tips G (r.point i j s t) x) (r.pt j (!t)) = if r.bond i j s then 1 else 0 := by
  have xy := (r.coords ij s t).1
  have u : r.pt j (!t) ∈ tips G x (r.point i j s t) := by
    rw [r.point_tips ij]
    simp
  have m := tip_capacity r.h xy u
  have z := hit_nonneg (G := G) (tips G (r.point i j s t) x) (r.pt j (!t))
  have p : 0 < hit G (tips G (r.point i j s t) x) (r.pt j (!t)) ↔ r.bond i j s := by
    rw [hit_pos, r.bond_iff i j s t]
    constructor
    · rintro ⟨v,hv,av⟩
      have nv := (mem_across.mp (tip_across r.h xy hv)).1.symm
      obtain ⟨yv,b,hb,vb⟩ := mem_tips.mp hv
      rw [common_symm,(r.coords ij s t).2,mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl
      · rwa [r.point_eq ij nv vb av.symm]
      · exact (nv (unique r.h (r.flip j t) vb.symm av
          (r.touch j t).symm (r.touch j (!t)).symm)).elim
    · intro yz
      have y := r.sides ij s t
      have v := r.sides ij s (!t)
      exact ⟨_,mem_tips.mpr ⟨yz,_,mem_common.mpr ⟨y.2.1,r.touch _ _⟩,v.2.1⟩,v.2.2.symm⟩
  by_cases b : r.bond i j s
  · rw [ite_eq_left b]
    have := p.mpr b
    omega
  · rw [ite_eq_right b]
    have := mt p.mp b
    omega

lemma point_dirs (ij : i ≠ j) (s t : Bool) :
    directions G x (r.point i j s t) =
      (if r.bond j i t then 1 else 0) + (if r.bond i j s then 1 else 0) := by
  have a := r.link ij.symm t s
  rw [r.point_swap j i t s] at a
  rw [directions, mass,r.point_tips ij,
    sum_pair (mem_across.mp (r.separate ij (!s) (!t))).1,a,r.link ij]

end

variable (r : Root G x)

lemma bond_or (ij : i ≠ j) (s t : Bool) : r.bond i j s ∨ r.bond j i t := by
  have n := r.cover rfl _ (r.coords ij s t).1
  rw [r.point_dirs ij] at n
  split_ifs at n <;> simp_all only [or_true,true_or,lt_self_iff_false,add_zero]

lemma dual_full (ij : i ≠ j) (a : r.bond i j s) (b : r.bond j i t) :
    r.bond i j (!s) ∧ r.bond j i (!t) := by
  have xy := (r.coords ij s t).1
  obtain ⟨xz,c⟩ := r.coords ij (!s) (!t)
  rw [← r.point_tips ij s t] at c
  have p : directions G x (r.point i j s t) = 2 := by rw [r.point_dirs ij]; simp [a,b]
  have z := corner_far r.h xy xz c (by omega)
  have u := (full_turn r.h xy xz).mpr c
  have v := frame_closes r.h xy xz c p (r.cover rfl _ xz)
  have w := (last_turn r.h xy z u v).trans p
  rw [turn_symm r.h x] at u
  have m := last_turn r.h xz (far_rotate xy z) u w
  rw [r.point_dirs ij,v] at m
  split_ifs at m <;> first | omega | exact ⟨by assumption,by assumption⟩

lemma other_bond (ij : i ≠ j) (p : r.bond i j s) : r.bond i j (!s) := by
  rcases r.bond_or ij (!s) true with q | q
  · exact q
  · exact (r.dual_full ij p q).1

lemma of_missing (ij : i ≠ j) (b : ¬ r.bond j i t) : r.arc i j := by
  refine ⟨ij,fun u m => b ?_⟩
  by_cases d : t = u
  · rwa [d]
  have k : t = !u := by cases t <;> cases u <;> simp_all
  rw [k]
  exact r.other_bond ij.symm m

lemma along (p : r.arc i j) (s : Bool) : r.bond i j s :=
  (r.bond_or p.1 s true).resolve_right (p.2 _)

lemma oriented (p : r.arc i j) : ¬ r.arc j i := fun q => p.2 true (r.along q true)

lemma arc_iff (ij : i ≠ j) (s t : Bool) :
    r.arc i j ↔ ¬ G.Adj (r.point i j s t) (r.point i j (!s) t) := by
  rw [r.point_swap i j s t,r.point_swap i j (!s) t,← r.bond_iff j i t s]
  exact ⟨fun p => p.2 t, fun n => r.of_missing ij n⟩

lemma one_direction (p : r.arc i j) (s t : Bool) :
    directions G x (r.point i j s t) = 1 := by
  rw [r.point_dirs p.1]
  simp [r.along p,p.2]

lemma single_iff (ij : i ≠ j) (s t : Bool) :
    directions G x (r.point i j s t) = 1 ↔ r.arc i j ∨ r.arc j i := by
  constructor
  · intro l
    by_cases q : r.bond i j s
    · exact Or.inl (r.of_missing (t := t) ij (by
        intro w
        rw [r.point_dirs ij] at l
        simp [q,w] at l))
    · exact Or.inr (r.of_missing ij.symm q)
  · rintro (p | p)
    · exact r.one_direction p _ _
    · rw [r.point_swap]
      exact r.one_direction p _ _

end Root

end Conway99.Cells
