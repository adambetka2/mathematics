module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# A noncommuting constant field in rough link noise

A second-order perturbation of every link adds a curl to the bracket in
each face. Its cross terms cancel for an arbitrary translation invariant
quadratic form. No range condition, independence, or positivity is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace YMMassGap.Shift.Running

section Smooth

variable {A : Type*} [Ring A]

/-- First two coefficients of an array with constant term one. -/
def mul (u v : A × A) : A × A :=
  (u.1 + v.1, u.2 + v.2 + u.1*v.1)

def back (u : A × A) : A × A :=
  (-u.1, u.1*u.1 - u.2)

/-- The terms p,q common to parallel edges cancel even without
specifying that they come from the exponential function. -/
theorem square (x y p q a b c d : A) :
    mul (mul (mul (x,p+a) (y,q+b)) (back (x,p+c))) (back (y,q+d)) =
      (0, (a+b-c-d) + (x*y-y*x)) := by
  apply Prod.ext <;> simp only [mul, back]
  · abel
  · noncomm_ring

end Smooth

section Lattice

variable {X H : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup H]

def curl (i j : X) (a b : X → H) (x : X) : H :=
  a x + b (x+i) - a (x+j) - b x

theorem cancels (i j : X) (a b : X → H) :
    ∑ x, curl i j a b x = 0 := by
  simp only [curl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  erw [Equiv.sum_comp (Equiv.addRight i) b, Equiv.sum_comp (Equiv.addRight j) a]
  abel

variable [Module ℝ H]

def move (a : X) (v : X → H) (x : X) := v (x+a)

abbrev Bilinear (X H : Type*) [AddCommGroup H] [Module ℝ H] :=
  (X → H) →ₗ[ℝ] (X → H) →ₗ[ℝ] ℝ

variable (T : Bilinear X H)
  (ht : ∀ a f g, T (move a f) (move a g) = T f g)

omit [Module ℝ H] in
theorem meanZero (f : X → H) (hf : ∑ x, f x = 0) :
    (∑ x, move x f) = 0 := by
  ext x
  simp only [Finset.sum_apply, move, Pi.zero_apply]
  exact (Equiv.sum_comp (Equiv.addLeft x) f).trans hf

include ht in
theorem cross (f : X → H) (hf : ∑ x, f x = 0) (c : H) :
    T (f + fun _ => c) (f + fun _ => c) - T f f =
      T (fun _ => c) (fun _ => c) := by
  let v : X → H := fun _ => c
  have card : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have left : T f v = 0 := by
    apply mul_left_cancel₀ card
    calc
      _ = ∑ _ : X, T f v := by simp
      _ = ∑ x, T (move x f) v :=
        Finset.sum_congr rfl fun x _ => (ht x f v).symm
      _ = T (∑ x, move x f) v := by simp
      _ = _ := by rw [meanZero f hf, map_zero]; simp
  have right : T v f = 0 := by
    apply mul_left_cancel₀ card
    calc
      _ = ∑ _ : X, T v f := by simp
      _ = ∑ x, T v (move x f) :=
        Finset.sum_congr rfl fun x _ => (ht x v f).symm
      _ = T v (∑ x, move x f) := by simp
      _ = _ := by rw [meanZero f hf, map_zero]; simp
  change T (f+v) (f+v) - T f f = T v v
  simp [map_add, left, right]

end Lattice

/-- Error under the three positive squared amplitudes, after
evenization and division by the fourth power of the amplitude. -/
theorem extrapolate (b p q x y z E : ℝ)
    (h₁ : |x - (b + p + q)| ≤ E) (h₂ : |y - (b + 2*p + 4*q)| ≤ E)
    (h₃ : |z - (b + 3*p + 9*q)| ≤ E) : |3*x - 3*y + z - b| ≤ 7*E := by
  rw [abs_le] at *
  constructor <;> linarith

end YMMassGap.Shift.Running

