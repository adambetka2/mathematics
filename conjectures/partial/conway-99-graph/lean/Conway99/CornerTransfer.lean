module

public import Conway99.CornerCharges

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

lemma further_gap (ij : i ≠ j) (m : r.point i j s t ∈ excess G x) :
    ∃ v w, v ∈ exceptional G (r.pt i (!s)) ∧
      common G (r.pt i (!s)) v = {r.pt i s,w} ∧ r.point i j (!s) (!t) ≠ w := by
  obtain ⟨p,q,u,k⟩ := (r.point_neg ij s t).mp m
  have E := r.coords ij s t
  obtain ⟨ac,h,d⟩ := dual_corners r.h E.1
    (by rw [E.2]; simp : r.pt i s ∈ common G x (r.point i j s t))
    (by rw [E.2]; simp : r.pt j t ∈ common G x (r.point i j s t))
    (mem_across.mp (r.separate ij s t)).1
  obtain ⟨w,aw,c⟩ := other_corner r.h ac
  have n := (sign_square r.h E.1 ac d).symm.trans (mem_filter.mp m).2
  have W : w ∈ exceptional G (r.pt i s) := mem_filter.mpr
    ⟨aw,(sign_one r.h aw).mpr ((sign_minus r.h ac aw c).mp n).2⟩
  have a : r.pt i (!s) ∈ common G (r.pt i s) w := by
    rw [c]
    exact mem_tips.mpr ⟨r.flip _ _,x,by rw [h]; simp,(r.touch _ _).symm⟩
  have b : r.point i j s (!t) ∈ common G (r.pt i s) w := by
    rw [c]
    exact mem_tips.mpr ⟨(r.sides ij s (!t)).2.1.symm,r.point i j s t,
      by rw [h]; simp,((r.bond_iff _ _ _ _).mp p).symm⟩
  have ne : r.pt i (!s) ≠ r.point i j s (!t) :=
    fun e => (mem_across.mp (r.coords ij _ _).1).2 (e ▸ r.touch _ _)
  have f : common G (r.pt i s) w = {r.pt i (!s),r.point i j s (!t)} :=
    (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
      (by rw [two r.h aw,card_pair ne])).symm
  obtain ⟨l,g⟩ := rotate_gap r.h W f
  refine ⟨_,w,l,g,fun e => k ((r.bond_iff j i (!t) s).mpr ?_)⟩
  rw [r.point_swap j i (!t) s,r.point_swap j i (!t) (!s),e]
  exact (mem_common.mp b).2.symm

lemma further_charge (ij : i ≠ j) (m : r.point i j s t ∈ excess G x)
    (u : (exceptional G x).card = 1) (p : Root G (r.pt i (!s)) false) :
    2 ≤ p.cornerCharge x := by
  obtain ⟨_,_,a,b⟩ := (r.point_neg ij s t).mp m
  have q := (r.point_pos ij (!s) (!t)).mpr ⟨a,b⟩
  have e : exceptional G x = {r.point i j (!s) (!t)} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr q) (by rw [card_singleton,u])).symm
  obtain ⟨v,w,h,c,n⟩ := r.further_gap ij m
  obtain ⟨d,f⟩ := rotate_gap r.h q (r.coords ij _ _).2
  exact p.unique_charge e (r.touch _ _).symm (r.flip _ _).symm (r.touch _ _) d f h c n

lemma single_charge (d : r.single i j s) (e : (exceptional G x).card = 2)
    (p : Root G (r.pt i (!s)) false) : 2 ≤ p.cornerCharge x := by
  have Y := loose_sub _ _ (r.single_loose d true)
  have Z := loose_sub _ _ (r.single_loose d false)
  have ne : r.point i j (!s) true ≠ r.point i j (!s) false :=
    fun k => Ne.symm Bool.false_ne_true (r.point_inj d.1 k).2
  have u := (eq_of_subset_of_card_le (insert_subset Y (singleton_subset_iff.mpr Z))
    (by rw [e,card_pair ne])).symm
  obtain ⟨m,n⟩ := rotate_gap r.h Y (r.coords d.1 _ _).2
  obtain ⟨k,l⟩ := rotate_gap r.h Z (r.coords d.1 _ _).2
  exact p.double_charge u m n k l (mem_across.mpr ⟨ne,d.2.2.1⟩)

include r in
lemma relief_le (P : ∀ a, Root G a false) :
    relief G x ≤ ∑ a, (P a).cornerCharge x := by
  let f (a : V) := (P a).cornerCharge x
  have K (a : V) (q : 2 ≤ f a) : 2 ≤ ∑ a, f a :=
    q.trans (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ a))
  change relief G x ≤ ∑ a, f a
  unfold relief
  split
  · rename_i h
    obtain ⟨z,m⟩ := card_pos.mp (show 0 < (excess G x).card by rw [h.2]; decide)
    obtain ⟨i,j,s,t,d,rfl⟩ := r.represent (mem_filter.mp m).1
    have I : 2 ≤ f (r.pt i (!s)) := r.further_charge d m h.1 (P _)
    rw [r.point_swap] at m
    have J : 2 ≤ f (r.pt j (!t)) := r.further_charge d.symm m h.1 (P _)
    have H := sum_le_sum_of_subset_of_nonneg (f := f)
      (subset_univ {r.pt i (!s),r.pt j (!t)}) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair (mem_across.mp (r.separate d (!s) (!t))).1] at H
    omega
  · split
    · rename_i h
      have := loose_size r.h x
      obtain ⟨y,m⟩ := card_pos.mp (show 0 < (loose G x).card by omega)
      obtain ⟨i,j,s,t,d,rfl⟩ := r.represent (mem_filter.mp (loose_sub _ _ m)).1
      rcases r.small_single h.1 d m with q | q
      · exact K _ (r.single_charge q h.1 (P _))
      · exact K _ (r.single_charge q h.1 (P _))
    · exact Nat.zero_le _

end Root

end Conway99.Cells
