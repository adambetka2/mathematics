module

public import Conway99.TriplePenalty

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def coveredTriples (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ :=
  ∑ z ∈ far G x y, closed (turn G x y z) (turn G y x z) (turn G z x y)

def deficit (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  cost G x y z - turn G x y z * turn G y x z -
    double (turn G x y z) - double (turn G y x z)

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  1 - 3 * turn G x y z + 2 * (turn G x y z * turn G y x z) + double (turn G x y z)
    - 3 * middle G x y z

lemma no_closed (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (e : directions G x y ≠ 2) : coveredTriples G x y = 0 := by
  apply sum_eq_zero
  intro z fz
  unfold closed
  split
  · rename_i r
    exact (e ((last_turn h xy fz r.1 r.2.1).symm.trans r.2.2)).elim
  · rfl

lemma open_bound (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 0) : 1 ≤ 8 + ∑ z ∈ far G x y, deficit G x y z := by
  have K (z : V) (fz : z ∈ far G x y) :
      1 - turn G x y z - turn G y x z - unmarked G x y z ≤ deficit G x y z := by
    have e : middle G x y z = 0 := by
      have m := mass_mono G (show tips G x y ∩ G.neighborFinset z ⊆ tips G x y
        from inter_subset_left) (show tips G y x ∩ G.neighborFinset z ⊆ tips G y x
        from inter_subset_left)
      exact le_antisymm (m.trans (le_of_eq p)) (mass_nonneg _ _)
    have t := (cost_bound h xy fz).2 e
    unfold deficit
    linarith
  have e := sum_le_sum K
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, far_size h xy, turn_sum h xy,
    sum_congr (s₁ := far G x y) (f := fun z => turn G y x z) (far_symm G x y)
      fun _ _ => rfl, turn_sum h (reverse xy), direction_symm G y x] at e
  have m := unmarked_sum h xy
  simp only [p, nsmul_eq_mul] at e m
  omega

lemma diagonal_bound (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    4 * coveredTriples G x y + (if directions G x y = 0 then 1 else 0) ≤
      8 - directions G x y + ∑ z ∈ far G x y, deficit G x y z := by
  split
  · rename_i e
    rw [no_closed h xy (by omega), e]
    simpa using open_bound h xy e
  · have L := sum_le_sum (s := far G x y) fun z fz => (cost_bound h xy fz).1
    rw [← mul_sum] at L
    have M := sum_double h (reverse xy)
    rw [far_symm G y x] at M
    unfold deficit coveredTriples
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
    linarith [sum_double h xy, product_sum h xy]

lemma weight_bound (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, weight G x y z ≤ 4 - 8 * directions G x y := by
  simp only [weight, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    far_size h xy, turn_sum h xy, middle_sum h xy]
  norm_num
  linarith [sum_double h xy, product_sum h xy]

lemma rotate_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → V → ℤ) :
    (∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, f x y z) =
    ∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, f y z x := by
  have P (x y z : V) : y ∈ across G x ∧ z ∈ far G x y ↔
      z ∈ across G y ∧ x ∈ far G y z := by
    constructor
    · rintro ⟨xy,zf⟩
      exact ⟨(mem_far.mp zf).2.1, far_rotate (reverse xy) (by rwa [far_symm])⟩
    · rintro ⟨yz,xf⟩
      refine ⟨reverse (mem_far.mp xf).1, ?_⟩
      rw [far_symm]
      exact far_rotate yz xf
  have e (x : V) (g : V → V → ℤ) :
      (∑ y ∈ across G x, ∑ z ∈ far G x y, g y z) =
      ∑ y, ∑ z, if y ∈ across G x ∧ z ∈ far G x y then g y z else 0 := by
    simp only [ite_and]
    symm
    rw [show (∑ y ∈ across G x, ∑ z ∈ far G x y, g y z) =
      ∑ y, if y ∈ across G x then ∑ z ∈ far G x y, g y z else 0 by simp only [← sum_filter, filter_mem_eq_inter, univ_inter]]
    refine sum_congr rfl fun y _ => ?_
    by_cases q : y ∈ across G x <;>
      simp only [q, ↓reduceIte, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const_zero]
  simp_rw [e]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => if_congr ((P x y z).trans (P y z x)) rfl rfl

lemma triple_sum (h : G.IsSRGWith 99 14 1 2) :
    (∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, deficit G x y z) =
      ∑ x, ∑ y ∈ across G x, ∑ z ∈ far G x y, weight G x y z := by
  let f := fun x y z => deficit G x y z - weight G x y z
  have H (x y z : V) : f x y z + f y z x + f z x y = 0 := by
    unfold f deficit weight cost penalty
    rw [turn_symm h x z y, turn_symm h y z x, turn_symm h z y x,
      middle_symm G y x, middle_symm G z y, middle_symm G z x]
    ring
  have K := sum_congr (s₁ := univ) rfl fun x _ => sum_congr (s₁ := across G x) rfl
    fun y _ => sum_congr (s₁ := far G x y) rfl fun z _ => H x y z
  simp only [sum_add_distrib, sum_const_zero] at K
  rw [← rotate_sum G (fun x y z => f y z x), ← rotate_sum G f] at K
  simp only [f, sum_sub_distrib] at K
  omega

theorem prism_moment (h : G.IsSRGWith 99 14 1 2) :
    9 * prisms G + 4 * triples G + squares G ≤ 99792 := by
  have L := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun _ xy =>
    diagonal_bound h xy
  have M := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := across G x) fun _ xy =>
    weight_bound h xy
  simp only [coveredTriples, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, count_across h, card_univ, h.card] at L M
  rw [triple_sum h] at L
  unfold prisms triples squares
  norm_num at L M ⊢
  linarith

end Conway99.Diagonal
