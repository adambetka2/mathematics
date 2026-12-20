module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Neighbor exchanges on a finite ring, shift-bits.md §5

Uniform weights are kept unnormalized in the balance identity.
Each oriented edge x → x+1 has its own clock, even on a two-site ring.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.SpinRing

variable {N : ℕ}
abbrev Config (N : ℕ) := ZMod N → Bool

def spin (x : ZMod N) (s : Config N) : ℝ := if s x then 1 else -1

def exchange (i : ZMod N) (s : Config N) : Config N := s ∘ Equiv.swap i (i+1)

theorem twice (i : ZMod N) : Function.Involutive (exchange i) := by
  intro s
  funext x
  simp [exchange]

variable [NeZero N]

theorem balance (i : ZMod N) (f g : Config N → ℝ) :
    ∑ s, f s * g (exchange i s) = ∑ s, f (exchange i s) * g s := by
  let e := (twice i).toPerm
  exact Fintype.sum_equiv e _ _ fun s => by
    change f s * g (exchange i s) = f (exchange i (exchange i s)) * g (exchange i s)
    rw [twice i s]

def generator (f : Config N → ℝ) (s : Config N) :=
  ∑ i : ZMod N, (f (exchange i s) - f s)

theorem laplacian (x : ZMod N) (s : Config N) :
    generator (spin x) s = spin (x+1) s + spin (x-1) s - 2*spin x s := by
  have step (i : ZMod N) : spin x (exchange i s) - spin x s =
      (if i = x then spin (x+1) s - spin x s else 0) +
      (if i = x-1 then spin (x-1) s - spin x s else 0) := by
    rw [show spin x (exchange i s) = spin (Equiv.swap i (i+1) x) s by rfl,
      Equiv.swap_apply_def]
    by_cases h : i = x
    · subst i
      by_cases k : x = x-1
      · simp [← k]
      · simp [k]
    by_cases k : i = x-1
    · subst i
      simp [h, Ne.symm h]
    · have a : x ≠ i+1 := fun e => k (eq_sub_iff_add_eq.mpr e.symm)
      simp [h,Ne.symm h,k,a]
  unfold generator
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp
  ring

def flipAt (x : ZMod N) (s : Config N) : Config N :=
  fun i => if i = x then !(s i) else s i

omit [NeZero N] in
private theorem flip_twice (x : ZMod N) : Function.Involutive (flipAt x) := by
  intro s
  funext i
  by_cases h : i = x <;> simp [flipAt,h]

theorem cancel (x : ZMod N) (f : Config N → ℝ) (hf : ∀ s, f (flipAt x s) = f s) :
    ∑ s, spin x s * f s = 0 := by
  have h : ∑ s, spin x s * f s = ∑ s, -(spin x s * f s) := by
    refine Fintype.sum_equiv (flip_twice x).toPerm _ _ fun s => ?_
    change spin x s * f s = -(spin x (flipAt x s) * f (flipAt x s))
    rw [hf]
    cases hs : s x <;> simp [spin,flipAt,hs]
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem centered (x : ZMod N) : ∑ s, spin x s = 0 := by
  simpa using cancel x (fun _ => 1) (fun _ => rfl)

theorem initial (x y : ZMod N) :
    ∑ s, spin x s * spin y s = if x = y then (Fintype.card (Config N) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    have e (s : Config N) : spin x s * spin x s = 1 := by
      cases k : s x <;> simp [spin,k]
    simp [e]
  · rw [ite_eq_right_iff.mpr (fun k => (h k).elim)]
    exact cancel x (spin y) fun s => by simp [spin,flipAt,Ne.symm h]

end YMMassGap.SpinRing
