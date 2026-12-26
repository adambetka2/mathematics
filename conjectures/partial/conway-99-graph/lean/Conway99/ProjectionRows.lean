module

public import Conway99.FanContacts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node}

namespace Root

variable (r : Root G x)

open Spots

variable {p q : Spot}

structure Remaining (l i j k : Node) : Prop where
  li : Ends l i
  lj : Ends l j
  lk : Ends l k
  ij : Ends i j
  ik : Ends i k
  jk : Ends j k

lemma Remaining.swap (d : Remaining l i j k) : Remaining k i j l :=
  ⟨d.ik.symm,d.jk.symm,d.lk.symm,d.ij,d.li.symm,d.lj.symm⟩

lemma Remaining.cycle (d : Remaining l i j k) : Remaining l j k i :=
  ⟨d.lj,d.lk,d.li,d.jk,d.ij.symm,d.ik.symm⟩

lemma Remaining.exchange (d : Remaining l i j k) : Remaining l i k j :=
  ⟨d.li,d.lk,d.lj,d.ik,d.ij,d.jk.symm⟩

lemma Remaining.cases (d : Remaining l i j k) (t : Node) (u : Ends l t) :
    t = i ∨ t = j ∨ t = k := by
  obtain ⟨⟨a,b,c⟩,⟨_,e,g⟩,⟨_,h,n⟩,⟨_,_,p⟩,⟨_,_,q⟩,⟨_,_,v⟩⟩ := d
  obtain ⟨_,r,w⟩ := u
  simp only [Ne,Fin.ext_iff] at *
  omega

lemma remain_of_ne (d : Ends l k) : ∃ i j, Remaining l i j k := by
  have E : ∀ l k : Node, 3 ≤ l.val → 3 ≤ k.val → l ≠ k →
      ∃ i j : Node, 3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j ∧ l ≠ i ∧ l ≠ j ∧ i ≠ k ∧ j ≠ k := by
    decide +kernel
  obtain ⟨i,j,a,b,c,u,v,s,t⟩ := E _ _ d.left d.right d.ne
  exact ⟨i,j,⟨d.left,a,u⟩,⟨d.left,b,v⟩,d,⟨a,b,c⟩,⟨a,d.right,s⟩,⟨b,d.right,t⟩⟩

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

lemma others (m : y ∈ r.fan 2) : Ends (r.tail y) (r.tail (r.mate y)) :=
  ⟨f.high m,f.high (r.mate_fan m),(r.mate_data (r.in_fan.mp m).1).2.2.2.symm⟩

lemma rows_at (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k) :
    Row (r.location y) (r.location (r.inner y))
      (r.axisColor i j) (r.axisColor i k) (r.axisColor j k)
      (r.projectedIndex i j y) (r.projectedIndex i k y) (r.projectedIndex j k y) := by
  have p := f.away_pair m d.ij d.li.ne d.lj.ne
  have q := f.away_pair m d.ik d.li.ne d.lk.ne
  have v := f.away_pair m d.jk d.lj.ne d.lk.ne
  have b := f.away m
  have n := f.by_base m (r.inner_fan m) (Or.inl rfl)
  have l := d.ij.ne
  have s := d.ik.ne
  have t := d.jk.ne
  refine ⟨f.allowed d.ij p b,f.allowed d.ik q b,f.allowed d.jk v b,
    f.distinct_shades m d.ij d.ik p q (fun h => h.elim (fun e => t e.2) (fun e => s e.1)),
    f.distinct_shades m d.ik d.jk q v (fun h => h.elim (fun e => l e.1) (fun e => s e.1)),
    f.distinct_shades m d.ij d.jk p v (fun h => h.elim (fun e => l e.1) (fun e => s e.1)),?_⟩
  intro o
  have A (i j : Node) (u : Ends i j) (v : r.Remote i j y) := f.label_avoid m (r.inner_fan m) (r.inner_adj (r.in_fan.mp m).1) n.symm o u v
  exact ⟨A _ _ d.ij p,A _ _ d.ik q,A _ _ d.jk v⟩

lemma row_pair (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) :
    Row (r.location (r.inner y)) (r.location y)
      (r.axisColor i j) (r.axisColor i k) (r.axisColor j k)
      (r.projectedIndex i j (r.inner y)) (step (r.axisColor i k) (r.projectedIndex i k y))
        (step (r.axisColor j k) (r.projectedIndex j k y)) := by
  have p := (r.in_fan.mp m).1
  have t : Remaining (r.tail (r.inner y)) i j k := by rwa [(r.inner_data p).2.1]
  have u := f.rows_at (r.inner_fan m) t
  rw [r.inner_inner p,f.inner_color m d.ik (f.away_pair m d.ik d.li.ne d.lk.ne) (Or.inr a),
    f.inner_color m d.jk (f.away_pair m d.jk d.lj.ne d.lk.ne) (Or.inr a)] at u
  exact u

lemma row_constraints (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) :
    r.projectedIndex i j y ≠ opp (r.location y) ∧
    r.projectedIndex i j (r.inner y) ≠ step (r.axisColor i j) (r.projectedIndex i j y) := by
  have n := f.by_base m (r.inner_fan m) (Or.inl rfl)
  have h := f.away_pair m d.ij d.li.ne d.lj.ne
  have e := f.by_cell m (Or.inl rfl) d.ij h (f.inner_away m d.ij h)
  exact two_rows _ _ n _ _ _ _ _ _ (f.rows_at m d) _ e.symm (f.row_pair m d a)

end FourAxes

end Root

end Conway99.Cells
