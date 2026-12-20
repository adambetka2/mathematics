module

public import higher_order_pde.waring.cone.knots

@[expose] public section

/-! In the expanded product every term containing a differential
of the amplitude cancels. The remaining term has the simple fraction
computed in the previous module. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact (node)

variable (K : Knots p)

lemma Knots.weighted (hp : 0 < p) (t : ℝ) (l : ℕ) (hl : l ≤ p) :
    (∑ i, (K.c i ^ p * gap t i ^ (p-1)) * ((gap t i)⁻¹)^l) =
      if l = p then K.rate t else 0 := by
  by_cases h : l = p
  · subst l
    rw [ite_eq_left rfl]
    refine sum_congr rfl ?_
    intro i _
    rw [inv_pow,← div_eq_mul_inv,show gap t i ^ p = gap t i ^ (p-1) * gap t i from
      by rw [← pow_succ,Nat.sub_add_cancel hp]]
    have := (gap_pos t i).ne'
    field_simp
  rw [ite_eq_right h]
  have he := K.cancel t 0 (p-1-l) (by omega)
  simp only [pow_zero,mul_one] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  rw [inv_pow,mul_assoc,← pow_sub₀ _ (gap_pos _ _).ne' (by omega)]

theorem Knots.product (hp : 0 < p) (t : ℝ) (x y : Fin p → ℝ) :
    (∑ j, (K.c j ^ p * gap t j ^ (p-1)) *
      ∏ i : Fin p, (x i + (gap t j)⁻¹ * y i)) = K.rate t * ∏ i, y i := by
  let term (s : Finset (Fin p)) := (∏ i ∈ s, x i) * ∏ i ∈ univ \ s, y i
  calc
    _ = ∑ j : Fin (p+1), ∑ s ∈ (univ : Finset (Fin p)).powerset,
        ((K.c j ^ p * gap t j ^ (p-1)) * ((gap t j)⁻¹) ^ (univ \ s).card) * term s := by
      apply sum_congr rfl
      intro j _
      rw [prod_add x (fun i => (gap t j)⁻¹ * y i),mul_sum]
      apply sum_congr rfl
      intro s _
      rw [prod_mul_distrib,prod_const]
      unfold term
      ring
    _ = ∑ s ∈ (univ : Finset (Fin p)).powerset, if s = ∅ then K.rate t * term s else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      have he : (univ \ s).card = p - s.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      rw [← sum_mul,he,K.weighted hp t _ (by omega)]
      by_cases hs : s = ∅
      · simp [hs]
      · have : 0 < s.card := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
        simp [hs,show p - s.card ≠ p by omega]
    _ = _ := by simp [term]

end HigherOrderPDE.Waring.Cone
