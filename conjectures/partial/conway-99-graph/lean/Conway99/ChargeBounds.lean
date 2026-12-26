module

public import Conway99.FaultSize

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable {full : Bool} (r : Root G x full)

lemma three_charges (h : r.singles.card ≤ 3) :
    ∑ a, r.faultCharge a ≤ 4 ∨ ∑ a, r.cornerCharge a = 0 := by
  by_cases q : ∀ a, (r.outgoing a).card ≤ 2
  · have K (a : V) :
        r.faultCharge a = 4 * (if (r.outgoing a).card = 2 then 1 else 0) := by
      have := q a
      unfold faultCharge
      split_ifs <;> omega
    have H := sum_congr (s₁ := univ) rfl fun a _ => K a
    rw [← mul_sum] at H
    have := r.fault_le
    left
    change (∑ a, r.faultCharge a) = _ at H
    omega
  push Not at q
  obtain ⟨a,p⟩ := q
  have e : r.singles = r.outgoing a :=
    (eq_of_subset_of_card_le (show r.outgoing a ⊆ r.singles from filter_subset _ _)
      (by omega)).symm
  have u (i j : Node) (s : Bool) (d : r.single i j s) : r.pt i s = a := by
    have m := r.in_singles.mpr d
    rw [e] at m
    exact (r.in_outgoing.mp m).2
  exact Or.inr (r.no_ports fun i j k l s t d b =>
    (r.inj ((u _ _ _ d).trans (u _ _ _ b).symm)).1)

def damaged (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  if (exceptional G x).card = 0 then 0 else 1

lemma charge_limit :
    136 * damaged G x + 16 * ∑ a, r.faultCharge a + 17 * ∑ a, r.cornerCharge a ≤
      51 * (loose G x).card + 68 * (Cells.excess G x).card + 17 * relief G x := by
  have := loose_size r.h x
  have := r.loose_not_one
  have := r.singles_size
  have := r.fault_le
  have := r.corner_le
  have := r.charges_exclusive
  have := r.three_charges
  have := r.fault_zero
  have := r.corner_zero
  unfold damaged relief
  split_ifs <;> omega

end Root

open Root

lemma charge_total (P : ∀ a, Root G a false) :
    136 * ∑ x, damaged G x + 16 * ∑ a, ∑ x, (P a).faultCharge x ≤
      51 * ∑ x, (loose G x).card + 68 * ∑ x, (excess G x).card := by
  have K := sum_le_sum (s := univ) fun a _ => (P a).charge_limit
  have L := sum_le_sum (s := univ) fun x _ => (P x).relief_le P
  rw [sum_comm (f := fun x a => (P a).cornerCharge x)] at L
  simp only [sum_add_distrib,← mul_sum] at K
  omega

end Conway99.Cells
