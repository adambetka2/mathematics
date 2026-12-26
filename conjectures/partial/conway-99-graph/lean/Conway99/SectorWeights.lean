module

public import Conway99.CycleBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

noncomputable def paid (y z : V) : ℤ :=
  (Axis.rate r.matrix (r.head y) (r.head z) : ℤ) * share G x y z

lemma paid_pair (m : y ∈ active G x) (n : z ∈ active G x) :
    r.paid y z + r.paid z y = 8 * share G x y z := by
  rw [paid,paid,share_symm r.h n m,← add_mul,← Nat.cast_add,Axis.rate_sum]
  rfl

lemma paid_bound :
    ∑ y ∈ active G x, ∑ z ∈ active G x, r.paid y z ≤
      4 * ∑ y ∈ active G x, tally G x y := by
  have P : ∑ y ∈ active G x, ∑ z ∈ active G x, (r.paid y z + r.paid z y) ≤
      8 * ∑ y ∈ active G x, tally G x y := by
    rw [mul_sum]
    refine sum_le_sum fun y m => ?_
    rw [sum_congr rfl fun z n => r.paid_pair m n,← mul_sum,← share_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 8)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => share_nonneg _ _ _ _
  simp only [sum_add_distrib] at P
  rw [sum_comm (f := fun y z => r.paid z y)] at P
  omega

lemma fee_le (m : y ∈ active G x) :
    (r.routing.fee y : ℤ) ≤ 5 * r.errors y + ∑ z ∈ active G x, r.paid y z := by
  let d := r.head (r.shift y)
  let S := r.sector (r.tail y) (r.head y) d
  let R : ℤ := Axis.rate r.matrix (r.head y) d
  have H := mul_le_mul_of_nonneg_left (r.sector_bound m)
    (show 0 ≤ R by unfold R; positivity)
  rw [mul_add,mul_sum] at H
  unfold Axis.Routing.fee
  rw [Nat.cast_mul]
  refine H.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (r.errors_nonneg y)) ?_)
  · unfold R
    exact_mod_cast Axis.rate_le (g := r.matrix) (r.head y) d
  have p (z : V) (n : z ∈ S) : z ∈ r.fan d := (r.sector_mem.mp n).1
  have E (z : V) (n : z ∈ S) : R * share G x y z = r.paid y z := by
    rw [paid,(r.in_fan.mp (p z n)).2]
  rw [sum_congr rfl E]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => r.fan_sub d (p z hz))
    fun _ _ _ => mul_nonneg (Int.natCast_nonneg _) (share_nonneg _ _ _ _)

noncomputable def loss := ∑ y ∈ active G x, r.errors y

lemma loss_nonneg : 0 ≤ r.loss := sum_nonneg fun y _ => r.errors_nonneg y

lemma weighted_bound (s : Axis.Sorted r.matrix) :
    6 * (Axis.order r.matrix : ℤ) ≤
      84 + 5 * r.loss + 4 * ∑ y ∈ active G x, tally G x y := by
  have H := sum_le_sum fun y m => r.fee_le (y := y) m
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum] at H
  have K := H.trans (add_le_add le_rfl r.paid_bound)
  let n := 5 * r.loss + 4 * ∑ y ∈ active G x, tally G x y
  change _ ≤ n at K
  have L := Axis.routing_bound r.routing r.matrix_oriented s n.toNat (by omega)
    fun e => by
      have := r.cycle_bound e
      have := r.loss_nonneg
      unfold n
      omega
  unfold n at *
  omega

lemma no_fault (cv : Covered G) (m : y ∈ active G x) : ¬r.Fault y := by
  intro q
  apply r.fault_not_adjacent m q
  obtain ⟨d,h⟩ := r.label_spec m
  rw [shift,shift,(r.inner_data m).2.1]
  obtain ⟨s,t,u⟩ := r.mem_cell.mp h
  have W := r.shifts_adjacent cv d s t
  rw [← r.fold_tail d s t,u] at W
  exact W

lemma loss_zero (cv : Covered G) : r.loss = 0 :=
  sum_eq_zero fun _ m => ite_eq_right (r.no_fault cv m)

end Root

end Conway99.Cells
