module

public import Conway99.ProjectionRows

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

namespace FourAxes

variable {r : Root G x} (f : r.FourAxes)
include f

omit f in
lemma other_side (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) : Remaining (r.tail (r.mate y)) i j (r.tail y) := by
  rw [a]
  exact d.swap

lemma mate_color (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) :
    r.projectedIndex i j (r.mate y) = step (r.axisColor i j) (r.projectedIndex i j y) := by
  have E := f.row_constraints m d a
  have p := f.away_pair m d.ij d.li.ne d.lj.ne
  have H := r.forced_tip f.silent (f.flat d.ij) p (r.in_fan.mp m).1
  have q := other_side d a
  apply f.other_adj d.ij (f.away_pair (r.mate_fan m) d.ij q.li.ne q.lj.ne) p
  apply H.resolve_left
  intro u
  exact E.2 (f.other_adj d.ij (f.inner_away m d.ij p) p u)

lemma aligned (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) : r.projectedIndex i j y = r.location y := by
  have M := (r.in_fan.mp m).1
  have p := f.away_pair m d.ij d.li.ne d.lj.ne
  have E := f.row_constraints m d a
  rcases f.allowed d.ij p (f.away m) with eq|u|v
  · exact eq
  · exact (E.1 u).elim
  have K := f.mate_color m d a
  rw [v,step_inv] at K
  have q := other_side d a
  have n := r.mate_fan m
  have L := f.row_constraints n q (congrArg r.tail (r.mate_data M).2.1)
  have W := f.by_base n m (Or.inr (r.mate_data M).2.1.symm)
  exact (f.label_avoid n m (r.mate_adj M).symm W.symm (fun b => L.1 (K.trans b))
    d.ij (f.away_pair n d.ij q.li.ne q.lj.ne) K).elim

lemma shifted (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) : r.location (r.mate y) = step (r.axisColor i j) (r.location y) := by
  have K := f.mate_color m d a
  rw [f.aligned m d a,f.aligned (r.mate_fan m) (other_side d a)
    (congrArg r.tail (r.mate_data (r.in_fan.mp m).1).2.1)] at K
  exact K

lemma inner_target (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) : r.tail (r.mate (r.inner y)) = k := by
  have M := (r.in_fan.mp m).1
  have n := r.inner_fan m
  have q : Remaining (r.tail (r.inner y)) i j k := by rwa [(r.inner_data M).2.1]
  rcases q.cases _ (f.others n) with t|t
  · have u := f.inner_color n d.ij (f.away_pair n d.ij q.li.ne q.lj.ne) (Or.inl t)
    rw [r.inner_inner M] at u
    exact ((f.row_constraints m d a).2 (by rw [u,step_inv])).elim
  rcases t with t|t
  · have u := f.inner_color n d.ij (f.away_pair n d.ij q.li.ne q.lj.ne) (Or.inr t)
    rw [r.inner_inner M] at u
    exact ((f.row_constraints m d a).2 (by rw [u,step_inv])).elim
  exact t

lemma no_shifted (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) :
    r.projectedIndex i k y ≠ step (r.axisColor i j) (r.location y) ∧
    r.projectedIndex j k y ≠ step (r.axisColor i j) (r.location y) := by
  have t := f.shifted m d a
  rw [← t]
  have h := step_opp (r.axisColor i j) (r.location y)
  rw [← t] at h
  have u := f.by_base m (r.mate_fan m) (Or.inr rfl)
  have L (i j : Node) (e : Ends i j) (n : r.Remote i j y) :=
    f.label_avoid m (r.mate_fan m) (r.mate_adj (r.in_fan.mp m).1) u.symm h e n
  exact ⟨L _ _ d.ik (f.away_pair m d.ik d.li.ne d.lk.ne),
    L _ _ d.jk (f.away_pair m d.jk d.lj.ne d.lk.ne)⟩

lemma colors (m : y ∈ r.fan 2) (d : Remaining (r.tail y) i j k)
    (a : r.tail (r.mate y) = k) :
    r.axisColor i j ≠ r.axisColor i k ∧ r.axisColor i j ≠ r.axisColor j k := by
  have p := (r.in_fan.mp m).1
  have n := r.inner_fan m
  have q : Remaining (r.tail (r.inner y)) i j k := by rwa [(r.inner_data p).2.1]
  have t := f.inner_target m d a
  have W := f.rows_at m d
  rw [f.aligned m d a] at W
  have X := f.row_pair m d a
  rw [f.aligned n q t] at X
  have h := f.no_shifted m d a
  have u := f.no_shifted n q t
  rw [f.inner_color m d.ik (f.away_pair m d.ik d.li.ne d.lk.ne) (Or.inr a),
    f.inner_color m d.jk (f.away_pair m d.jk d.lj.ne d.lk.ne) (Or.inr a)] at u
  exact cross_rows _ _ (f.by_base m n (Or.inl rfl)) _ _ _ _ _ W h.1 h.2 X u.1 u.2

end FourAxes

end Root

end Conway99.Cells
