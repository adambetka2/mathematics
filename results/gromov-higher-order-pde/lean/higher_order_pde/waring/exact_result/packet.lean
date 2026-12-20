module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Isolate one differential in a p-fold product with exactly p nodes.
The centred Vandermonde formula kills the p-th moment by reflection.
For odd degree all target coefficients can be made positive. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
variable {p : ℕ}

def node (j : Fin p) : ℝ := 2 * (j.val : ℝ) + 1 - (p : ℝ)

theorem node_injective : Function.Injective (node (p := p)) := by
  intro i j h
  unfold node at h
  have he : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast he)

theorem reflected (j : Fin p) : node j.rev = -node j := by
  unfold node
  rw [Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

def momentMap (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun a k := ∑ j, a j * node j ^ k.val
  map_add' a b := by funext k; simp [add_mul,sum_add_distrib]
  map_smul' c a := by funext k; simp [mul_sum,mul_assoc]

theorem moment_onto (p : ℕ) : Function.Surjective (momentMap p) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero node_injective (congrFun ha)

theorem reflected_sum (a : Fin p → ℝ) (k : ℕ) :
    (∑ j, a j.rev * node j ^ k) = (-1 : ℝ)^k * ∑ j, a j * node j ^ k := by
  rw [← Equiv.sum_comp Fin.revPerm (fun j => a j.rev * node j ^ k), mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, Fin.rev_rev, reflected]
  rw [neg_eq_neg_one_mul (node j), mul_pow]
  ring

theorem moments (hp : 2 ≤ p) :
    ∃ a : Fin p → ℝ, ∀ k : ℕ, k ≤ p →
      (∑ j, a j * node j ^ k) = if k = p-1 then 1 else 0 := by
  obtain ⟨v,hv⟩ := moment_onto p (fun k => if k.val = p-1 then 1 else 0)
  refine ⟨fun j => (v j + (-1 : ℝ)^(p-1)*v j.rev)/2,?_⟩
  intro k hk
  have he :
      (∑ j, (v j + (-1 : ℝ)^(p-1)*v j.rev)/2 * node j ^ k) =
        (1+(-1 : ℝ)^(p-1)*(-1 : ℝ)^k) * (∑ j, v j * node j ^ k) / 2 := by
    calc
      _ = ∑ j, (v j * node j^k + (-1 : ℝ)^(p-1)*(v j.rev * node j^k))/2 := by
        apply sum_congr rfl; intro j _; ring
      _ = _ := by
        simp only [div_eq_mul_inv]
        rw [← sum_mul, sum_add_distrib, ← mul_sum, reflected_sum]
        ring
  rw [he]
  have hs : (-1 : ℝ)^(p-1)*(-1 : ℝ)^(p-1) = 1 := by rw [← mul_pow]; simp
  by_cases hh : k = p
  · subst k
    rw [ite_eq_right (by omega : p ≠ p-1)]
    have he' : (-1 : ℝ)^p = (-1 : ℝ)^(p-1)*(-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he', ← mul_assoc, hs]
    ring
  · have hh' : (∑ j, v j * node j ^ k) = if k = p-1 then 1 else 0 :=
      congrFun hv ⟨k,by omega⟩
    rw [hh']
    split
    · rename_i h; rw [h, hs]; ring
    · ring

structure Packet (p : ℕ) where
  factor : Fin p → ℝ
  sign : Fin p → ℝ
  signs : ∀ j, sign j = 1 ∨ sign j = -1
  positive : Odd p → ∀ j, sign j = 1
  rule : ∀ k : ℕ, k ≤ p →
    (∑ j, sign j * factor j ^ p * node j ^ k) = if k = p-1 then 1 else 0

theorem packet_exists (hp : 2 ≤ p) : Nonempty (Packet p) := by
  obtain ⟨a,ha⟩ := moments hp
  have hroot (j : Fin p) : ∃ c b : ℝ,
      (b = 1 ∨ b = -1) ∧ (Odd p → b = 1) ∧ b * c^p = a j := by
    by_cases h : 0 ≤ a j
    · exact ⟨(a j)^((p : ℝ)⁻¹),1,Or.inl rfl,fun _ => rfl,
        by rw [one_mul,Real.rpow_inv_natCast_pow h (by omega)]⟩
    have hh := Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge h)) (by omega : p ≠ 0)
    by_cases ho : Odd p
    · exact ⟨-((-a j)^((p : ℝ)⁻¹)),1,Or.inl rfl,fun _ => rfl,
        by rw [one_mul,ho.neg_pow,hh,neg_neg]⟩
    · exact ⟨(-a j)^((p : ℝ)⁻¹),-1,Or.inr rfl,fun ho' => (ho ho').elim,
        by rw [hh]; ring⟩
  choose c b hs ho hc using hroot
  exact ⟨⟨c,b,hs,fun h j => ho j h,fun k hk => by simp_rw [hc]; exact ha k hk⟩⟩

/-- This is the full multilinear identity. The different tangent directions
are allowed to vary independently in each slot. -/
theorem Packet.product (P : Packet p) (hp : 2 ≤ p) (x y : Fin p → ℝ) :
    (∑ j : Fin p, P.sign j * ∏ i : Fin p, P.factor j * (x i + node j * y i)) =
      ∑ i : Fin p, x i * ∏ k ∈ univ.erase i, y k := by
  let term (s : Finset (Fin p)) := (∏ i ∈ s, x i) * ∏ i ∈ univ \ s, y i
  calc
    _ = ∑ j : Fin p, ∑ s ∈ (univ : Finset (Fin p)).powerset,
        (P.sign j * P.factor j^p * node j ^ (univ \ s).card) * term s := by
      apply sum_congr rfl
      intro j _
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        prod_add x (fun i => node j * y i),mul_sum,mul_sum]
      apply sum_congr rfl
      intro s _
      rw [prod_mul_distrib,prod_const]
      unfold term
      ring
    _ = ∑ s ∈ (univ : Finset (Fin p)).powerset, if s.card = 1 then term s else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      have he : (univ \ s).card = p - s.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      rw [← sum_mul,he,P.rule _ (by omega)]
      have hs := card_le_univ s
      rw [Fintype.card_fin] at hs
      simp only [show p - s.card = p-1 ↔ s.card = 1 by omega]
      split <;> simp
    _ = _ := by
      rw [← sum_filter,← powersetCard_eq_filter,powersetCard_one,sum_map]
      simp [term, sdiff_singleton_eq_erase]

/-- Fixed linear readout of the second scalar variable from the coordinates
of a packet. In particular it survives changes in the first variable. -/
theorem Packet.read (P : Packet p) (hp : 2 ≤ p) (x y : ℝ) :
    (∑ j, (P.sign j * P.factor j^(p-1) * node j^(p-2)) *
      (P.factor j * (x + node j * y))) = y := by
  calc
    _ = (∑ j, P.sign j * P.factor j^p * node j^(p-2)) * x +
        (∑ j, P.sign j * P.factor j^p * node j^(p-1)) * y := by
      rw [sum_mul,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have he : P.factor j^p = P.factor j^(p-1) * P.factor j := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hn : node j^(p-1) = node j^(p-2) * node j := by
        rw [← pow_succ, show p-2+1 = p-1 by omega]
      rw [he,hn]
      ring
    _ = _ := by
      rw [P.rule _ (by omega),P.rule _ (by omega),ite_eq_right (by omega : p-2 ≠ p-1)]
      simp

end HigherOrderPDE.Waring.Exact
