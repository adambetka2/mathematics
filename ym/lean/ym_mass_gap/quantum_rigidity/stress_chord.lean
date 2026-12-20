module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Discrete trace interpolation, stress-innovation.md §4, equation (5)

For the even subsequence a n = log Z_(2n), the midpoint bound needs
only discrete convexity at positive indices. For odd T the lower
endpoint can be rounded down to the preceding even trace length.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.StressChord

theorem interval (a : ℕ → ℝ)
    (convex : ∀ n : ℕ, 0 < n → 2*a (n+1) ≤ a n + a (n+2))
    {m T s : ℕ} (hm : 0 < m) (hT : m < T) (hs : s ≤ T-m) :
    a (T-s) - a T ≤ ((s:ℝ)/(T-m : ℕ)) * (a m - a T) := by
  let d (n : ℕ) := a (n+1) - a n
  have mono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : d i ≤ d j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans
      unfold d
      linarith only [convex j (by omega)]
  let p := T-s
  have mp : m ≤ p := by unfold p; omega
  have pt : p ≤ T := Nat.sub_le _ _
  have left (i : ℕ) (lo : m ≤ i) (up : i ≤ p) :
      a i - a m ≤ ((i:ℝ)-m) * d p := by
    induction i, lo using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have u : a (i+1) - a i ≤ d p := mono (by omega) (by omega)
      rw [Nat.cast_succ]
      linarith only [ih (by omega),u]
  have right (j : ℕ) (lo : p ≤ j) :
      ((j:ℝ)-p) * d p ≤ a j - a p := by
    induction j, lo using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have u : d p ≤ a (j+1) - a j := mono (by omega) hj
      rw [Nat.cast_succ]
      linarith only [ih,u]
  have l := mul_le_mul_of_nonneg_left (left p mp le_rfl) (Nat.cast_nonneg (α := ℝ) s)
  have r := mul_le_mul_of_nonneg_left (right T pt)
    (sub_nonneg.mpr (Nat.cast_le.mpr mp) : 0 ≤ (p:ℝ)-m)
  have e : (T:ℝ)-p = s := by unfold p; rw [Nat.cast_sub (by omega)]; linarith
  rw [e] at r
  change a p - a T ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hT),
    Nat.cast_sub hT.le]
  have g : (T:ℝ)-m = p-m+s := by linarith only [e]
  rw [g]
  linarith only [l,r]

theorem chord (a : ℕ → ℝ)
    (convex : ∀ n : ℕ, 0 < n → 2*a (n+1) ≤ a n + a (n+2))
    {m s : ℕ} (hm : 0 < m) (hs : s ≤ m) :
    a (2*m-s) - a (2*m) ≤ ((s:ℝ)/m)*(a m - a (2*m)) := by
  simpa only [show 2*m-m=m by omega] using
    interval a convex hm (show m < 2*m by omega) (s := s) (by omega)

/-- Rounded lower endpoint. For odd T the coefficient is s/⌈T/2⌉.
The lower trace is at 2⌊T/2⌋, so no odd-length spectrum is required. -/
theorem floor_chord (a : ℕ → ℝ)
    (convex : ∀ n : ℕ, 0 < n → 2*a (n+1) ≤ a n + a (n+2))
    {T s : ℕ} (ht : 2 ≤ T) (hs : 2*s ≤ T) :
    a (T-s) - a T ≤ ((s:ℝ)/((T+1)/2 : ℕ))*(a (T/2) - a T) := by
  simpa only [show T-T/2=(T+1)/2 by omega] using
    interval a convex (show 0 < T/2 by omega) (show T/2 < T by omega) (s := s) (by omega)

/-- Uniform coefficient for the rounded bound on normalized traces. -/
theorem floor_bound (a : ℕ → ℝ)
    (convex : ∀ n : ℕ, 0 < n → 2*a (n+1) ≤ a n + a (n+2))
    {T s : ℕ} (ht : 2 ≤ T) (hs : 2*s ≤ T) (dec : a T ≤ a (T/2)) :
    a (T-s) - a T ≤ (2*(s:ℝ)/T)*(a (T/2) - a T) := by
  apply (floor_chord a convex ht hs).trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr dec)
  have h : (T:ℝ) ≤ 2 * (((T+1)/2 : ℕ):ℝ) := by exact_mod_cast (show T ≤ 2*((T+1)/2) by omega)
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < (T+1)/2 by omega))
    (by exact_mod_cast (show 0 < T by omega))]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]

/-- If every trace length is available, no rounding is necessary. -/
theorem all_lengths (a : ℕ → ℝ)
    (convex : ∀ n : ℕ, 0 < n → 2*a (n+1) ≤ a n + a (n+2))
    {T s : ℕ} (ht : 0 < T) (hs : 2*s ≤ T) :
    a (2*T-2*s) - a (2*T) ≤ (2*(s:ℝ)/T)*(a T - a (2*T)) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using chord a convex ht hs

end YMMassGap.StressChord
