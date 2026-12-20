module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The moving register control, shift-bits.md §5

An unnormalized walk step has multiplicities (1,2,1) and the omitted
normalization is common to both overlaps. Two Bernoulli steps less one
give the same row. The half-row autocorrelation is the full-period row.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.MovingRegister

variable {N : ℕ} [NeZero N]

def walk : ℕ → ZMod N → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n+1, x => walk n (x-1) + 2 * walk n x + walk n (x+1)

def coin (n : ℕ) (x : ZMod N) :=
  ∑ k ∈ range (n+1), if (k : ZMod N) = x then (n.choose k : ℝ) else 0

omit [NeZero N] in
theorem coin_succ (n : ℕ) (x : ZMod N) :
    coin (n+1) x = coin n x + coin n (x-1) := by
  unfold coin
  rw [sum_range_succ' _ (n+1)]
  conv_rhs => lhs; rw [sum_range_succ' _ n]
  simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, Nat.choose_succ_succ',
    Nat.cast_add, eq_sub_iff_add_eq]
  have h (k : ℕ) : (if (k:ZMod N)+1 = x then
      (n.choose k : ℝ) + n.choose (k+1) else 0) =
      (if (k:ZMod N)+1 = x then (n.choose k:ℝ) else 0) +
      (if (k:ZMod N)+1 = x then (n.choose (k+1):ℝ) else 0) := by split <;> simp
  simp_rw [h, sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, ite_self]
  ring

omit [NeZero N] in
theorem walk_coin (n : ℕ) (x : ZMod N) :
    walk n x = coin (2*n) (x+(n:ZMod N)) := by
  induction n generalizing x with
  | zero => simp [walk,coin,eq_comm]
  | succ n ih =>
    rw [walk, ih, ih, ih, Nat.mul_succ, Nat.cast_succ, coin_succ, coin_succ, coin_succ]
    rw [show x+((n:ZMod N)+1)-1=x+(n:ZMod N) by ring,
      show x+(n:ZMod N)-1=x-1+(n:ZMod N) by ring, show x+((n:ZMod N)+1)=x+1+(n:ZMod N) by ring]
    ring

theorem convolution (a b : ℕ) (y : ZMod N) :
    ∑ x, walk a x * walk b (x-y) = walk (a+b) (-y) := by
  induction a generalizing b with
  | zero => simp [walk, ite_mul]
  | succ a ih =>
    have l := Equiv.sum_comp (Equiv.addRight (1:ZMod N))
      (fun x => walk a (x-1) * walk b (x-y))
    have r := Equiv.sum_comp (Equiv.subRight (1:ZMod N))
      (fun x => walk a (x+1) * walk b (x-y))
    simp only [Equiv.coe_addRight, add_sub_cancel_right,
      show ∀ z : ZMod N, Equiv.subRight 1 z = z-1 from fun _ => rfl, sub_add_cancel] at l r
    rw [Nat.succ_add, ← Nat.add_succ, ← ih (b+1)]
    simp only [walk, add_mul, sum_add_distrib, ← l, ← r, mul_add,
      show ∀ x : ZMod N, x+1-y=x-y+1 by intro x; ring,
      show ∀ x : ZMod N, x-1-y=x-y-1 by intro x; ring,
      mul_assoc, mul_left_comm (walk a _) 2, ← mul_sum]
    ring

/-- Only one representative of j occurs among the possible lifted
endpoints, for either the return or the adjacent shift. -/
theorem unique_lift {R j k : ℕ} (hj : j ≤ R) (lo : R ≤ j+1) (hk : k ≤ 2*R)
    (eq : (k : ZMod (R+2)) = (j : ZMod (R+2))) : k = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : j < R+2)] at eq
  by_cases h : k < R+2
  · rwa [Nat.mod_eq_of_lt h] at eq
  rw [Nat.mod_eq_sub_mod (by omega : R+2 ≤ k), Nat.mod_eq_of_lt (by omega : k-(R+2) < R+2)] at eq
  omega

theorem coefficient {R j : ℕ} (hj : j ≤ R) (lo : R ≤ j+1) :
    coin (2*R) (j : ZMod (R+2)) = (2*R).choose j := by
  unfold coin
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl]
  · intro k hk hkj
    exact ite_eq_right (fun eq => hkj (unique_lift hj lo (Nat.le_of_lt_succ (mem_range.mp hk)) eq))

def untwisted (R : ℕ) := ∑ x : ZMod (R+2), walk (R/2) x ^ 2
def shifted (R : ℕ) := ∑ x : ZMod (R+2), walk (R/2) x * walk (R/2) (x-1)
def defect (R : ℕ) := 2 * (1 - shifted R / untwisted R)

theorem return_count {R : ℕ} (even : Even R) :
    untwisted R = ((2*R).choose R : ℝ) := by
  have e : R/2 + R/2 = R := by obtain ⟨k,h⟩ := even; omega
  have h := convolution (R/2) (R/2) (0 : ZMod (R+2))
  simp only [sub_zero, neg_zero, e, ← sq] at h
  unfold untwisted
  rw [h,walk_coin, zero_add]
  exact coefficient le_rfl (by omega)

theorem shift_count {R : ℕ} (even : Even R) (pos : 0 < R) :
    shifted R = ((2*R).choose (R-1) : ℝ) := by
  have e : R/2 + R/2 = R := by obtain ⟨k,h⟩ := even; omega
  unfold shifted
  rw [convolution, e, walk_coin, show -(1:ZMod (R+2)) + (R:ZMod (R+2)) =
    ((R-1 : ℕ) : ZMod (R+2)) by rw [Nat.cast_sub pos, Nat.cast_one]; ring]
  exact coefficient (by omega) (by omega)

theorem ratio {R : ℕ} (even : Even R) (pos : 0 < R) :
    shifted R / untwisted R = (R:ℝ)/(R+1) := by
  rw [shift_count even pos, return_count even]
  have z : 0 < ((2*R).choose R : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : R ≤ 2*R)
  have e := Nat.choose_succ_right_eq (2*R) (R-1)
  rw [Nat.sub_add_cancel pos, show 2*R-(R-1) = R+1 by omega] at e
  rw [div_eq_div_iff z.ne' (by positivity), mul_comm (R:ℝ)]
  exact_mod_cast e.symm

theorem seam {R : ℕ} (even : Even R) (pos : 0 < R) :
    defect R = 2/((R:ℝ)+1) := by
  rw [defect, ratio even pos]
  field_simp
  ring

/-- Apply the bounds of §1 at error 1/8. A successful test needs at
least (R+1)/4 samples. Two times (R+1) samples suffice for the optimal test. -/
theorem samples {R : ℕ} (even : Even R) (pos : 0 < R) (risk : ℕ → ℝ)
    (lo : ∀ m : ℕ, (1-m*defect R)/4 ≤ risk m)
    (hi : ∀ m : ℕ, risk m ≤ Real.exp (-(m:ℝ)*defect R/2)/2) :
    (∀ m : ℕ, risk m ≤ 1/8 → (R:ℝ)+1 ≤ 4*m) ∧ risk (2*(R+1)) ≤ 1/8 := by
  constructor
  · intro m hm
    have h := (lo m).trans hm
    rw [seam even pos] at h
    field_simp at h
    linarith
  · apply (hi _).trans
    rw [seam even pos, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show -(2*((R:ℝ)+1))*(2/((R:ℝ)+1))/2 = -2 by field_simp,
      Real.exp_neg, inv_eq_one_div]
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    linarith

end YMMassGap.MovingRegister
