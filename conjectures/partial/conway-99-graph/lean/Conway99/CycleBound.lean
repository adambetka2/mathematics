module

public import Conway99.CycleWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

variable (c : r.matrix = Axis.cycleMatrix)

lemma aggregate_dot (j : Node) (a : k ≠ l) :
    (∑ y ∈ r.fan j, r.vec k l y) = 0 := by
  have E : -7 * (∑ y ∈ r.fan j, r.vec k l y) = 0 := by
    rw [r.fan_sum,mul_sum]
    have K (i : Node) (hi : i ∈ r.inputs j) :
        -7 * ∑ y ∈ r.cell i j, r.vec k l y = ∑ y, r.vec i j y * r.vec k l y :=
      (r.gram (r.input_iff.mp hi).1 a).symm
    rw [sum_congr rfl K,sum_comm]
    exact sum_eq_zero fun y _ => by rw [← sum_mul,← aggregate,r.aggregate_zero,zero_mul]
  omega

lemma sum_mate {S : Finset V} (s : S ⊆ active G x) (q : ∀ y ∈ S, r.mate y ∈ S)
    (f : V → ℤ) : (∑ y ∈ S, f (r.mate y)) = ∑ y ∈ S, f y := by
  exact sum_nbij' r.mate r.mate q q (fun _ m => (r.mate_data (s m)).2.1)
    (fun _ m => (r.mate_data (s m)).2.1) (fun _ _ => rfl)

lemma fan_mark (d : r.arc i j) : (∑ y ∈ r.fan j, mark (r.cell i j) y) = 4 := by
  have s : r.cell i j ⊆ r.fan j := fun _ hz => r.fan_of d hz
  simp only [mark,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr s,r.cell_size d.1]
  rfl

lemma weight_sum : (∑ j, ∑ y ∈ r.fan j, r.weight y) = ∑ y ∈ active G x, r.weight y := by
  unfold fan
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

include c

lemma trip_bound (u : Trip i j k) : 24 ≤ ∑ y ∈ r.fan j, r.weight y := by
  have K := sum_le_sum fun y hy => r.trip_weight c u (y := y) hy
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    r.sum_mate (r.fan_sub j) (fun _ m => r.mate_fan m) (mark (r.cell i j)),
    r.fan_mark (r.trip_edge c u),r.aggregate_dot j u.rot.rot.nz] at K
  exact K

lemma zero_bound : 24 ≤ ∑ y ∈ r.fan 0, r.weight y := by
  have K := sum_le_sum fun y hy => r.zero_weight c (y := y) hy
  rw [sum_const,nsmul_eq_mul,r.zero_size c,mul_one] at K
  exact K

lemma weight_bound : 96 ≤ ∑ y ∈ active G x, r.weight y := by
  rw [← r.weight_sum]
  let S : Finset Node := {0,1,2,3}
  have E : S.card = 4 := by decide
  have b (j : Node) (p : j ∈ S) : 24 ≤ ∑ y ∈ r.fan j, r.weight y := by
    simp only [S,mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl
    · exact r.zero_bound c
    · exact r.trip_bound c order123.rot.rot
    · exact r.trip_bound c order123.rot
    · exact r.trip_bound c order123
  have K := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,E] at K
  exact K.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => sum_nonneg fun y _ => r.weight_nonneg y)

theorem cycle_bound : 6 ≤ ∑ y ∈ active G x, tally G x y := by
  have L := r.weight_bound c
  unfold weight at L
  rw [sum_add_distrib,← mul_sum,r.sum_mate (Subset.refl _) (fun _ m => (r.mate_data m).1)
    r.crossing] at L
  have N := sum_le_sum_of_subset_of_nonneg (f := fun y => r.amplitude y * r.amplitude y)
    (subset_univ (active G x)) fun _ _ _ => mul_self_nonneg _
  rw [r.amp_norm c] at N
  have := r.crossing_bound
  omega

end Root

end Conway99.Cells
