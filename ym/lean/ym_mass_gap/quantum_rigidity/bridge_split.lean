module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity

/-!
# Nearly equal bridge pieces

The integer choices in ym/notes/wightman/stress-shortening.md §1.
Exactly the remainder many pieces are lengthened by one.
-/
@[expose] public section
set_option autoImplicit false
open Finset
namespace YMMassGap.BridgeSplit

theorem partition (m : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ t : Fin k → ℕ, (∑ i, t i) = m ∧ ∀ i, m/k ≤ t i ∧ t i ≤ m/k+1 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show m % k ≤ (univ : Finset (Fin k)).card by simpa using (Nat.mod_lt m hk).le)
  refine ⟨fun i => (if i ∈ S then 1 else 0) + m/k, ?_, ?_⟩
  · rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    simpa [hs] using Nat.mod_add_div m k
  · intro i
    dsimp only
    split <;> omega

theorem ceil_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hd : 0 < δ) :
    0 < ⌈(k:ℝ)*δ/4⌉₊ := Nat.ceil_pos.mpr (by positivity)

theorem ceil_le {k : ℕ} {δ : ℝ} (hd : δ ≤ 1) :
    ⌈(k:ℝ)*δ/4⌉₊ ≤ k := by
  rw [Nat.ceil_le]
  exact (div_le_self (by positivity : 0 ≤ (k:ℝ)) (by norm_num : (1:ℝ) ≤ 4)).trans'
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd) (by norm_num))

end YMMassGap.BridgeSplit
