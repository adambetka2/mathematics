module

public import Conway99.CellCharges

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

lemma pair_different (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (e : common G x y = {a,b}) : a ≠ b := by
  rintro rfl
  have := two h m
  simp [e] at this

lemma rotate_gap (h : G.IsSRGWith 99 14 1 2) (m : y ∈ exceptional G x)
    (e : common G x y = {a,b}) : b ∈ exceptional G a ∧ common G a b = {x,y} := by
  obtain ⟨xy,hp⟩ := mem_filter.mp m
  obtain ⟨u,v,w⟩ := dual_corners h xy (by rw [e]; simp : a ∈ common G x y)
    (by rw [e]; simp : b ∈ common G x y) (pair_different h xy e)
  exact ⟨mem_filter.mpr ⟨u,(sign_square h xy u w).symm.trans hp⟩,v⟩

lemma no_mate (h : G.IsSRGWith 99 14 1 2)
    (p : ∀ y ∈ exceptional G x, a ∈ common G x y) (xa : G.Adj x a) (ab : G.Adj a b) :
    ¬ occurrence G x b 1 := by
  rintro ⟨y,xy,m,q⟩
  have yb := (mem_common.mp m).2
  have ya := (mem_common.mp (p y (mem_filter.mpr ⟨xy,q⟩))).2
  exact (mem_across.mp xy).1
    (unique h ab xa.symm (mem_common.mp m).1.symm ya.symm yb.symm)

lemma side_loose (h : G.IsSRGWith 99 14 1 2) (p : ¬ occurrence G a b 1)
    (xa : G.Adj x a) (xb : G.Adj x b) (ab : G.Adj a b)
    (m : y ∈ exceptional G x) (q : a ∈ common G x y) : y ∈ loose G x := by
  obtain ⟨xy,e⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨m,fun z xz u v => p (reverse_occurrence h ?_)⟩
  have k : occurrence G x b (-1) :=
    ⟨z,xz,by rw [u]; exact mem_tips.mpr ⟨xb,a,q,ab.symm⟩,
      (sign_minus h xz xy (switch_tips h xy xz u).symm).mpr ⟨v,(sign_one h xy).mp e⟩⟩
  exact negative_switch h (reverse_occurrence h k) ab.symm xa

namespace Root

variable {full : Bool} (r : Root G x full)

lemma labels_at (m : y ∈ across G x)
    (q : common G x y = {r.pt i s,b}) :
    ∃ j t, i ≠ j ∧ r.pt j t = b ∧ r.point i j s t = y := by
  have ya := (mem_common.mp (show r.pt i s ∈ common G x y by rw [q]; simp)).2
  obtain ⟨u,v⟩ := mem_common.mp (show b ∈ common G x y by rw [q]; simp)
  obtain ⟨j,t,rfl⟩ := r.onto _ u
  have d := r.different m ya v (pair_different r.h m q)
  exact ⟨j,t,d,rfl,r.point_eq d (mem_across.mp m).1.symm ya v⟩

lemma point_rotate (ij : i ≠ j) (p : r.point i j s t ∈ exceptional G x) :
    r.pt j t ∈ exceptional G (r.pt i s) :=
  (rotate_gap r.h p (r.coords ij _ _).2).1

lemma port_unique (ij : i ≠ j) (p : r.point i j s t ∈ loose G x)
    (e : exceptional G (r.pt i s) = {r.pt j t}) : r.single j i (!t) := by
  apply r.single_at ij p
  intro m
  have K := r.point_rotate ij m
  rw [e,mem_singleton] at K
  exact (Bool.not_eq_self _).mp (r.inj K).2

lemma port_unique_side (u : exceptional G (r.pt i s) = {y}) (l : Node) :
    ¬r.single i l (!s) := by
  intro d
  have E (t : Bool) : r.pt l t = y := by
    have q := r.single_loose d t
    rw [Bool.not_not] at q
    have K := r.point_rotate d.1 (loose_sub _ _ q)
    rwa [u,mem_singleton] at K
  exact Bool.false_ne_true (r.inj ((E false).trans (E true).symm)).2

lemma unique_charge (e : exceptional G a = {y}) (xa : G.Adj x a) (xb : G.Adj x b)
    (ab : G.Adj a b) (p : u ∈ exceptional G x) (q : common G x u = {a,y})
    (m : v ∈ exceptional G x) (n : common G x v = {b,z}) (d : y ≠ z) :
    2 ≤ r.cornerCharge a := by
  have K : ¬ occurrence G a b 1 := by
    refine no_mate r.h ?_ xa.symm xb
    intro w hw
    rw [e,mem_singleton] at hw
    rw [hw,(rotate_gap r.h p q).2]
    simp
  have lp := side_loose r.h K xa xb ab p (by rw [q]; simp)
  have lm := side_loose r.h (fun l => K (reverse_occurrence r.h l)) xb xa ab.symm m
    (by rw [n]; simp)
  obtain ⟨i,s,rfl⟩ := r.onto _ xa
  have B := unique r.h (r.touch i s) xb ab (r.touch i (!s)) (r.flip i s)
  subst b
  obtain ⟨j,t,ij,rfl,rfl⟩ := r.labels_at (mem_filter.mp p).1 q
  obtain ⟨k,w,ik,rfl,rfl⟩ := r.labels_at (mem_filter.mp m).1 n
  have J := r.port_unique ij lp e
  have T : r.single i k s := by
    have H := r.single_other ik lm
    rw [Bool.not_not] at H
    apply H
    intro L
    have Z := r.point_rotate ik L
    rw [e,mem_singleton] at Z
    exact d Z.symm
  exact r.port_path J T (r.port_unique_side e)

lemma split_port (ij : i ≠ j) (p : r.point i j s t ∈ loose G x)
    (e : exceptional G (r.pt i s) = {r.pt j t,z}) (n : ¬G.Adj (r.pt j t) z) :
    r.single j i (!t) := by
  apply r.single_at ij p
  intro m
  have K := r.point_rotate ij m
  rw [e,mem_insert,mem_singleton] at K
  rcases K with k | k
  · exact (Bool.not_eq_self _).mp (r.inj k).2
  · exact n (by rw [← k]; exact r.flip j t)

lemma double_charge (e : exceptional G a = {y,z}) (p : u ∈ exceptional G x)
    (q : common G x u = {a,y}) (m : v ∈ exceptional G x) (n : common G x v = {a,z})
    (d : z ∈ across G y) : 2 ≤ r.cornerCharge a := by
  have xa := (mem_common.mp (show a ∈ common G x u by rw [q]; simp)).1
  obtain ⟨i,s,rfl⟩ := r.onto _ xa
  have K : ¬ occurrence G (r.pt i s) (r.pt i (!s)) 1 := by
    refine no_mate r.h ?_ xa.symm (r.touch _ _)
    intro w hw
    rw [e,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [(rotate_gap r.h p q).2]; simp
    · rw [(rotate_gap r.h m n).2]; simp
  have lp := side_loose r.h K xa (r.touch _ _) (r.flip _ _) p (by rw [q]; simp)
  have lm := side_loose r.h K xa (r.touch _ _) (r.flip _ _) m (by rw [n]; simp)
  obtain ⟨j,t,ij,rfl,rfl⟩ := r.labels_at (mem_filter.mp p).1 q
  obtain ⟨k,w,ik,rfl,rfl⟩ := r.labels_at (mem_filter.mp m).1 n
  have J := r.split_port ij lp e (mem_across.mp d).2
  rw [pair_comm] at e
  have T := r.split_port ik lm e (mem_across.mp (reverse d)).2
  apply r.port_pair J T _ s
  rintro rfl
  by_cases h : t = w
  · exact (mem_across.mp d).1 (by rw [h])
  exact (mem_across.mp d).2 (by rw [complement h]; exact r.flip _ _)

end Root

end Conway99.Cells
