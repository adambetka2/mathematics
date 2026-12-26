module

public import Conway99.FaultTransfer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

open Root

lemma loose_total (h : G.IsSRGWith 99 14 1 2) :
    (↑(∑ x, (loose G x).card) : ℤ) + 12 * (prismPairs G).card =
      8316 + 36 * (grids G).card := by
  simp only [Nat.cast_sum,loose_count h,sign,sum_sub_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,count_across h,card_univ,h.card]
  change _ + triples G - prisms G + _ = _
  rw [prism_count h,grid_count h]
  ring

lemma exceptional_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ x, (exceptional G x).card) = 4 * (uncovered G).card := by
  have K := uncovered_count h
  have b (x : V) :
      ∑ y ∈ across G x, (if directions G x y = 0 then 1 else (0 : ℤ)) =
        (exceptional G x).card := by
    rw [sum_boole]
    congr 2
    exact filter_congr fun _ m => (sign_one h m).symm
  simp only [squares,b,← Nat.cast_sum] at K
  exact_mod_cast K

lemma total_charges (P : ∀ a, Root G a false) :
    ∑ x, injury G x + 10 * ∑ a, ∑ x, (P a).faultCharge x ≤
      33 * ∑ x, (loose G x).card + 48 * ∑ x, (excess G x).card := by
  have K := sum_le_sum (s := univ) fun a _ => (P a).charge_bound
  have L := sum_le_sum (s := univ) fun x _ => (P x).relief_le P
  rw [sum_comm (f := fun x a => (P a).cornerCharge x)] at L
  simp only [sum_add_distrib,← mul_sum] at K
  omega

lemma vertex_defect (P : ∀ a, Root G a false) (x : V) :
    84 ≤ 8 * (∑ y ∈ across G x, tally G x y) + 3 * (∑ y ∈ across G x, coveredTriples G x y) +
      (injury G x : ℤ) + 10 * (↑(∑ a, (P a).faultCharge x) : ℤ) := by
  have h := (P x).h
  by_cases e : (exceptional G x).card = 0
  · have cv := (good_empty h).mpr (card_eq_zero.mp e)
    obtain ⟨r⟩ := chart_exists h x (full := true) (fun _ => cv)
    obtain ⟨q,s⟩ := r.sorted_root
    have H := q.weighted_bound s
    have K := q.loss_le P
    have T := sum_le_sum_of_subset_of_nonneg (f := tally G x)
      (show active G x ⊆ across G x from filter_subset _ _)
      fun _ _ _ => tally_nonneg _ _ _
    have f (y : V) (m : y ∈ across G x) :
        directions G x y + (if directions G x y = 1 then 1 else 0) = 2 := by
      have := cv y m
      have := direction_bounds h m
      split <;> omega
    have M := sum_congr rfl f
    rw [sum_add_distrib,sum_boole,sum_const,count_across h,nsmul_eq_mul] at M
    change _ + ((active G x).card : ℤ) = _ at M
    rw [q.active_size] at M
    have := direction_total h x
    omega
  · have := sum_nonneg (s := across G x) fun y _ => tally_nonneg G x y
    have := sum_nonneg (s := across G x) fun y _ => closed_nonneg G x y
    rw [injury,ite_eq_right e]
    omega

theorem defect_moment (h : G.IsSRGWith 99 14 1 2) :
    133056 + 432 * ((grids G).card : ℤ) ≤
      8 * bareTriples G + 192 * (uncovered G).card + 180 * (prismPairs G).card := by
  let P (a : V) := (any_chart h a).some
  have L := sum_le_sum (s := univ) fun x _ => vertex_defect P x
  rw [sum_const,card_univ,h.card,nsmul_eq_mul] at L
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at L
  rw [sum_comm (f := fun x a => (P a).faultCharge x)] at L
  change _ ≤ 8 * bareTriples G + 3 * triples G + _ + _ at L
  rw [grid_count h] at L
  have K := total_charges P
  have M := sum_congr (s₁ := univ) rfl fun x _ => loose_size h x
  rw [sum_add_distrib,exceptional_total h] at M
  have := loose_total h
  omega

theorem defect_trade (h : G.IsSRGWith 99 14 1 2) :
    1260 * (prismPairs G).card ≤ 1064448 + 144 * (grids G).card := by
  have := double_bound h
  have := defect_moment h
  omega

theorem prism_bound (h : G.IsSRGWith 99 14 1 2) : (prismPairs G).card ≤ 850 := by
  have := defect_trade h
  have := prism_grid_bound h
  omega

end Conway99.Cells
