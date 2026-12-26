module

public import Conway99.CycleFlow

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def exteriorCost (y : V) : ℤ :=
  r.vec 4 0 y * r.vec 4 0 y + r.vec 5 0 y * r.vec 5 0 y + r.vec 6 0 y * r.vec 6 0 y -
    r.amplitude y

variable (c : r.matrix = Axis.cycleMatrix)
include c

lemma exteriorCost_total : ∑ y, r.exteriorCost y = 84 := by
  simp only [exteriorCost,amplitude,sum_sub_distrib,sum_add_distrib,
    r.vec_norm (r.to_zero c (show 4 ≠ 0 by decide)),
    r.vec_norm (r.to_zero c (show 5 ≠ 0 by decide)),
    r.vec_norm (r.to_zero c (show 6 ≠ 0 by decide))]
  unfold vec
  rw [sum_deviation r.h (r.plate_size (show 1 ≠ 0 by decide)),
    sum_deviation r.h (r.plate_size (show 3 ≠ 0 by decide)),
    sum_deviation r.h (r.plate_size (show 2 ≠ 0 by decide))]
  norm_num

lemma exterior_eq (y : V) : r.amplitude y + r.vec 4 0 y + r.vec 5 0 y + r.vec 6 0 y = 0 := by
  have E : r.inputs 0 = ({1,2,3,4,5,6} : Finset Node) := by
    ext i
    rw [r.input_iff,← r.matrix_one,c]
    revert i
    decide +kernel
  have H := r.aggregate_zero 0 y
  rw [aggregate,E] at H
  simp only [sum_insert (by decide : (1 : Node) ∉ ({2,3,4,5,6} : Finset Node)),
    sum_insert (by decide : (2 : Node) ∉ ({3,4,5,6} : Finset Node)),
    sum_insert (by decide : (3 : Node) ∉ ({4,5,6} : Finset Node)),
    sum_insert (by decide : (4 : Node) ∉ ({5,6} : Finset Node)),
    sum_insert (by decide : (5 : Node) ∉ ({6} : Finset Node)),sum_singleton] at H
  unfold amplitude
  omega

lemma exteriorCost_bounds (y : V) : 0 ≤ r.exteriorCost y ∧ -2 * r.amplitude y ≤ r.exteriorCost y := by
  have h := r.exterior_eq c y
  unfold exteriorCost
  constructor
  · nlinarith [int_square (-r.vec 4 0 y),int_square (-r.vec 5 0 y),int_square (-r.vec 6 0 y)]
  · nlinarith [int_square (r.vec 4 0 y),int_square (r.vec 5 0 y),int_square (r.vec 6 0 y)]

lemma exteriorCost_two (a : i = 4 ∨ i = 5 ∨ i = 6) (p : 1 ≤ r.vec i 0 y) :
    2 ≤ r.exteriorCost y := by
  have h := r.exterior_eq c y
  have t : 2 ≤ r.vec i 0 y * r.vec i 0 y + r.vec i 0 y := by nlinarith
  unfold exteriorCost
  rcases a with rfl|rfl|rfl <;>
    nlinarith [int_square (-r.vec 4 0 y),int_square (-r.vec 5 0 y),int_square (-r.vec 6 0 y)]

lemma exteriorCost_shift (m : y ∈ active G x) (t : r.tail y = 4 ∨ r.tail y = 5 ∨ r.tail y = 6)
    (n : r.head (r.shift y) = 0) : 2 ≤ r.exteriorCost y := by
  obtain ⟨q,_,e,v⟩ := r.shift_data m
  rw [n] at v
  obtain ⟨a,p⟩ := r.label_spec q
  rw [e,n] at a p
  have b : y ∉ r.cell (r.tail y) 0 := fun hy => v (r.labels a hy).2.symm
  refine r.exteriorCost_two c t ?_
  rw [r.vec_touch a.1 (active_xy m) (Or.inl ((r.active_uses m).mpr (Or.inl rfl))) b]
  exact hit_pos.mpr ⟨_,p,r.shift_adj m⟩

end Root

end Conway99.Cells
