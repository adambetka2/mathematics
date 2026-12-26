module

public import Conway99.PrismLimit

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

def excess (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (across G x).filter (fun y => sign G x y = -1)

def loose (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (exceptional G x).filter fun y =>
    ∀ z ∈ across G x, common G x z = tips G x y → directions G x z ≠ 2

lemma closed_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0 ≤ coveredTriples G x y := by
  apply sum_nonneg
  intro z _
  unfold closed
  split <;> decide

lemma sign_bounds (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    -1 ≤ sign G x y ∧ sign G x y ≤ 1 := by
  have K := closed_le h xy
  have := closed_nonneg G x y
  have := direction_bounds h xy
  unfold sign
  unfold double at K
  split at K <;> omega

lemma no_grid_opposite (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y)
    (n : directions G x z ≠ 2) : coveredTriples G x y = 0 := by
  refine sum_eq_zero fun w m => ?_
  unfold closed
  split
  · rename_i r
    have wz := (full_turn h xy (mem_far.mp m).1).mp r.1
    have E := corner_unique h (mem_far.mp m).1 xz (wz.trans q.symm)
    have l := r.1
    rw [turn_symm h] at l
    exact (n (by rw [← E,← last_turn h (mem_far.mp m).1 (far_rotate xy m) l r.2.2]
                 exact r.2.1)).elim
  · rfl

lemma sign_minus (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    sign G x y = -1 ↔ directions G x y = 2 ∧ directions G x z = 0 := by
  unfold sign
  constructor
  · intro p
    have := closed_nonneg G x y
    have := direction_bounds h xy
    have := direction_bounds h xz
    have d : directions G x y = 2 := by omega
    exact ⟨d,by by_contra e; have := closes_triple h xy xz q d (by omega); omega⟩
  · rintro ⟨u,v⟩
    rw [no_grid_opposite h xy xz q (by omega),u]
    rfl

lemma loose_iff (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    y ∈ loose G x ↔ directions G x y = 0 ∧ directions G x z ≠ 2 := by
  simp only [loose,mem_filter,exceptional,xy,true_and,sign_one h xy]
  exact ⟨fun p => ⟨p.1,p.2 z xz q⟩,fun p => ⟨p.1,fun v xv e => by
    rw [corner_unique h xv xz (e.trans q.symm)]; exact p.2⟩⟩

lemma loose_sub (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    loose G x ⊆ exceptional G x := filter_subset _ _

lemma loose_size (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (loose G x).card + (excess G x).card = (exceptional G x).card := by
  have E : ∀ y, ∃ z, y ∈ across G x →
      z ∈ across G x ∧ common G x z = tips G x y := by
    intro y
    by_cases xy : y ∈ across G x
    · obtain ⟨z,xz,e⟩ := other_corner h xy
      exact ⟨z,fun _ => ⟨xz,e⟩⟩
    exact ⟨x,fun a => (xy a).elim⟩
  choose f H using E
  have K (y : V) (m : y ∈ across G x) :
      (if y ∈ loose G x then 1 else (0 : ℤ)) + (if sign G x (f y) = -1 then 1 else 0)
      = if sign G x y = 1 then 1 else 0 := by
    obtain ⟨n,q⟩ := H y m
    simp only [loose_iff h m n q,sign_minus h n m (switch_tips h m n q).symm,sign_one h m]
    split_ifs <;> first | rfl | grind
  have p := sum_congr rfl K
  have u := sum_opposite h x f H fun z => if sign G x z = -1 then 1 else 0
  have b : loose G x ⊆ across G x := (loose_sub G x).trans (filter_subset _ _)
  rw [sum_add_distrib,u,sum_boole,sum_boole,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr b] at p
  exact_mod_cast p

lemma loose_count (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ((loose G x).card : ℤ) = ∑ y ∈ across G x, sign G x y := by
  have K (y : V) (m : y ∈ across G x) :
      sign G x y = (if sign G x y = 1 then 1 else 0) -
        (if sign G x y = -1 then 1 else 0) := by
    have := sign_bounds h m
    split_ifs <;> omega
  rw [sum_congr rfl K,sum_sub_distrib,sum_boole,sum_boole]
  change _ = ((exceptional G x).card : ℤ) - (excess G x).card
  have := loose_size h x
  omega

lemma negative_switch (h : G.IsSRGWith 99 14 1 2)
    (n : occurrence G x a (-1)) (xb : G.Adj x b) (ab : G.Adj a b) :
    occurrence G x b 1 := by
  obtain ⟨y,xy,m,e⟩ := n
  obtain ⟨z,xz,q⟩ := other_corner h xy
  exact ⟨z,xz,by rw [q]; exact mem_tips.mpr ⟨xb,a,m,ab.symm⟩,
    (sign_one h xz).mpr ((sign_minus h xy xz q).mp e).2⟩

lemma good_empty (h : G.IsSRGWith 99 14 1 2) : Good G x ↔ exceptional G x = ∅ := by
  constructor
  · intro q
    exact eq_empty_iff_forall_notMem.mpr fun y m =>
      (q y (mem_filter.mp m).1).ne' ((sign_one h (mem_filter.mp m).1).mp (mem_filter.mp m).2)
  · intro q y m
    have l := direction_bounds h m
    by_contra v
    have w : y ∈ exceptional G x := mem_filter.mpr ⟨m,(sign_one h m).mpr (by omega)⟩
    rw [q] at w
    exact notMem_empty _ w

lemma vacant (h : G.IsSRGWith 99 14 1 2) (q : Good G x) :
    ¬ occurrence G x a 1 := by
  rintro ⟨y,m,_,p⟩
  exact (q y m).ne' ((sign_one h m).mp p)

end Conway99.Cells
