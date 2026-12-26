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

lemma routed (s : Axis.Sorted r.matrix) :
    8 * (Axis.order r.matrix : ℤ) ≤ 112 + 7 * ∑ y ∈ active G x, tally G x y := by
  let n := ∑ y ∈ active G x, tally G x y
  have K : (↑(∑ y ∈ active G x, r.routing.price y) : ℤ) ≤ n := by
    rw [Nat.cast_sum]
    exact sum_le_sum fun _ m => r.sector_bound m
  have L := Axis.routing_bound r.routing r.matrix_oriented s n.toNat (by omega)
    fun e => by have := r.cycle_bound e; omega
  unfold n at *
  omega

include r in
lemma local_count :
    224 ≤ 7 * (∑ y ∈ across G x, tally G x y) + 2 * ∑ y ∈ across G x, directions G x y := by
  obtain ⟨q,s⟩ := r.sorted_root
  have p := q.routed s
  have v := sum_le_sum_of_subset_of_nonneg (f := tally G x) (show active G x ⊆ across G x from
    filter_subset _ _) fun _ _ _ => tally_nonneg _ _ _
  have f (y : V) (m : y ∈ across G x) :
      directions G x y + (if directions G x y = 1 then 1 else 0) = 2 := by
    have := r.cover x y m
    have := direction_bounds r.h m
    split <;> omega
  have K := sum_congr rfl f
  rw [sum_add_distrib,sum_boole,sum_const,count_across r.h,nsmul_eq_mul] at K
  change _ + ((active G x).card : ℤ) = _ at K
  rw [q.active_size] at K
  omega

end Root

theorem covered_moment (h : G.IsSRGWith 99 14 1 2) (cv : Covered G) :
    22176 ≤ 7 * bareTriples G + 24 * ((prismPairs G).card : ℤ) := by
  have K := sum_le_sum (s := univ) fun x _ => (root_exists h cv x).some.local_count
  rw [sum_const,card_univ,h.card,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at K
  change _ ≤ 7 * bareTriples G + 2 * prisms G at K
  rw [prism_count h] at K
  omega

lemma covered_iff (h : G.IsSRGWith 99 14 1 2) : Covered G ↔ uncovered G = ∅ := by
  have q : ∀ x y, (0 : ℤ) ≤ if directions G x y = 0 then 1 else 0 := by
    intro x y
    split <;> norm_num
  have E : uncovered G = ∅ ↔ squares G = 0 := by
    rw [uncovered_count h,← card_eq_zero]
    omega
  rw [E]
  constructor
  · intro cv
    exact sum_eq_zero fun x _ => sum_eq_zero fun y m => ite_eq_right (cv x y m).ne'
  · intro v x y m
    have K := (sum_eq_zero_iff_of_nonneg
      (fun x _ => sum_nonneg (s := across G x) (fun y _ => q x y))).mp v x (mem_univ _)
    have L := (sum_eq_zero_iff_of_nonneg (fun z _ => q x z)).mp K y m
    have := direction_bounds h m
    split at L <;> omega

theorem covered_limit (h : G.IsSRGWith 99 14 1 2) (u : uncovered G = ∅) :
    (prismPairs G).card ≤ 849 ∧ (grids G).card ≤ 52 := by
  have a := covered_moment h ((covered_iff h).mpr u)
  have b := prism_balance h
  have d := double_bound h
  rw [u,card_empty] at b d
  omega

theorem prism_limit (h : G.IsSRGWith 99 14 1 2) : (prismPairs G).card ≤ 851 := by
  rcases prism_endpoint h with b | ⟨p,_⟩
  · exact b
  · exact (covered_limit h (square_endpoint h p).2.1).1.trans (by decide)

end Conway99.Cells
