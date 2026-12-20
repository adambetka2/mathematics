module

public import gromov.dimensions
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Dimension comparisons used by the proposed upper bound.
These results compare the numbers. They do not assert the geometric
dimension estimates that supply those numbers. -/

set_option autoImplicit false
namespace Gromov

def jets (n t : ℕ) := (n+t).choose n

theorem jets_pos (n t : ℕ) : 0 < jets n t :=
  Nat.choose_pos (Nat.le_add_right n t)

theorem jets_recurrence (n t : ℕ) :
    jets n t * (n + (t+1)) = jets n (t+1) * (t+1) := by
  have h := Nat.choose_mul_succ_eq (n+t) n
  rw [Nat.add_assoc, Nat.add_sub_cancel_left] at h
  exact h

/-- The incidence dimension comparison, with the strict boundary retained. -/
theorem incidence_gap_iff (n t s q : ℕ) :
    s * jets n (t+1) < q * jets n t ↔ s * (n+(t+1)) < q * (t+1) := by
  rw [← Nat.mul_lt_mul_right (Nat.succ_pos t), mul_assoc,
    ← jets_recurrence, mul_assoc q, mul_left_comm s, mul_left_comm q]
  exact Nat.mul_lt_mul_left (jets_pos n t)

/-- For q = s+1 the first strict comparison occurs at t+1 = ns+1. -/
theorem seed_gap (n t s : ℕ) :
    s * jets n (t+1) < (s+1) * jets n t ↔ n*s < t+1 := by
  rw [incidence_gap_iff, mul_add s, add_mul, one_mul, mul_comm n]
  omega

theorem seed_comparison {n q : ℕ} (hq : slots n < q) :
    slots n * jets n (n * slots n + 1) < q * jets n (n * slots n) := by
  exact lt_of_lt_of_le ((seed_gap n (n * slots n) (slots n)).mpr (Nat.lt_succ_self _))
    (Nat.mul_le_mul_right _ hq)

theorem slots_double (n : ℕ) : 2 * slots n = n * (n+1) := by
  have h := Nat.two_mul_choose_two (n+1)
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n+1)] at h
  exact h

/-- At q ≥ s+1 the first derivative rank drop has codimension q-n+1 > n. -/
theorem rank_drop_gap {n q : ℕ} (hq : slots n < q) : n < q - n + 1 := by
  have e := slots_double n
  by_cases hn : n ≤ 1
  · by_cases hp : 0 < n
    · have h := slots_pos hp
      omega
    · omega
  have h : 0 ≤ (n-1 : ℤ)*(n-2) := mul_nonneg (by omega) (by omega)
  zify at e
  have h' : (2 : ℤ)*n ≤ (slots n : ℤ)+1 := by nlinarith
  omega

theorem binomial_gap (u : ℕ) (hu : 2 ≤ u) : u+1 ≤ u.choose 2 + 2 := by
  have e := Nat.two_mul_choose_two u
  have h := Nat.mul_le_mul_right (u-1) hu
  omega

theorem incidence_stratum_gap {r n : ℕ} (hr : r+2 ≤ n) :
    n < (r+1) * ((n-r).choose 2 + 2) := by
  have h := Nat.mul_le_mul_left (r+1) (binomial_gap (n-r) (by omega))
  apply lt_of_lt_of_le _ h
  rw [add_mul, mul_add r, mul_one, one_mul]
  omega

theorem multiplier_order_bound (n : ℕ) (c : ℕ → ℕ)
    (seed : 0 < c (seedOrder n))
    (mono : ∀ i, seedOrder n ≤ i → c i ≤ c (i+1))
    (step : ∀ i, seedOrder n ≤ i → 1 ≤ c i → c i ≤ n → c i < c (i+1)) :
    n < c (cutoff n) :=
  codim_growth c (seedOrder n) n seed mono step

end Gromov
