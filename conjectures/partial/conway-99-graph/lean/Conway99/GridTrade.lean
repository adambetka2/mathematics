module

public import Conway99.BlockBound
public import Conway99.ChargeBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

lemma budget (s : Axis.Sorted r.matrix) :
    4 * (Axis.order r.matrix : ℤ) ≤ 50 + 3 * total G x + 4 * r.loss := by
  have n := r.loss_nonneg
  have b := total_nonneg G x
  have T : (∑ y ∈ active G x, tally G x y) ≤ total G x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => tally_nonneg _ _ _
  have K := sum_le_sum fun y m => r.fee_le (y := y) m
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum] at K
  have W := K.trans (add_le_add le_rfl r.paid_bound)
  change _ ≤ 5 * r.loss + _ at W
  have h := r.routing.legal r.matrix_oriented
  rcases Axis.diagram_bound r.routing r.matrix_oriented s with c|q|p|p
  · have H := Axis.cycle_eq h c
    have := r.cycle_energy H
    rw [H,Axis.cycle_order]
    have := r.loss_size
    omega
  · have H := Axis.block_eq h q
    have := r.block_bound H
    rw [H,Axis.block_order]
    omega
  · omega
  · have := r.loss_size
    obtain ⟨t,e⟩ := total_twice r.h x
    omega

lemma vertex_grid (s : Axis.Sorted r.matrix) :
    34 ≤ 3 * total G x + (∑ y ∈ across G x, coveredTriples G x y) + 4 * r.loss := by
  have f (y : V) (m : y ∈ across G x) :
      directions G x y + (if directions G x y = 1 then 1 else 0) = 2 := by
    have := r.cover rfl y m
    have := direction_bounds r.h m
    split <;> omega
  have M := sum_congr rfl f
  rw [sum_add_distrib,sum_boole,sum_const,count_across r.h,nsmul_eq_mul] at M
  change _ + ((active G x).card : ℤ) = _ at M
  rw [r.active_size] at M
  have := direction_total r.h x
  have := r.budget s
  omega

end Root

open Root

lemma vertex_trade (P : ∀ a, Root G a false) (x : V) :
    136 ≤ 12 * total G x + 4 * (∑ y ∈ across G x, coveredTriples G x y) +
      136 * (damaged G x : ℤ) + 16 * (↑(∑ a, (P a).faultCharge x) : ℤ) := by
  have h := (P x).h
  by_cases e : (exceptional G x).card = 0
  · have cv := (good_empty h).mpr (card_eq_zero.mp e)
    obtain ⟨r⟩ := chart_exists h x (full := true) (fun _ => cv)
    obtain ⟨q,s⟩ := r.sorted_root
    have := q.vertex_grid s
    have := q.loss_le P
    omega
  · have := total_nonneg G x
    have := sum_nonneg (s := across G x) fun y _ => closed_nonneg G x y
    rw [damaged,ite_eq_right e]
    omega

theorem grid_moment (h : G.IsSRGWith 99 14 1 2) :
    154836 + 468 * ((grids G).card : ℤ) ≤
      12 * bareTriples G + 272 * (uncovered G).card + 204 * (prismPairs G).card := by
  let P (a : V) := (any_chart h a).some
  have L := sum_le_sum (s := univ) fun x _ => vertex_trade P x
  rw [sum_const,card_univ,h.card,nsmul_eq_mul] at L
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at L
  rw [sum_comm (f := fun x a => (P a).faultCharge x)] at L
  change _ ≤ 12 * bareTriples G + 4 * triples G + _ + _ at L
  rw [grid_count h] at L
  have K := charge_total P
  have M := sum_congr (s₁ := univ) rfl fun x _ => loose_size h x
  rw [sum_add_distrib,exceptional_total h] at M
  have := loose_total h
  omega

theorem grid_trade (h : G.IsSRGWith 99 14 1 2) :
    1956 * (prismPairs G).card + 16 * (uncovered G).card ≤
      1641420 + 396 * (grids G).card := by
  have := double_bound h
  have := grid_moment h
  omega

theorem prism_cap (h : G.IsSRGWith 99 14 1 2) : (prismPairs G).card ≤ 849 := by
  have := grid_trade h
  have := prism_grid_bound h
  have := prism_balance h
  omega

end Conway99.Cells
