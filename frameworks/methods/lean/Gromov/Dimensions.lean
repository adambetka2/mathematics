module

public import Std

@[expose] public section

set_option autoImplicit false

namespace Gromov

def slots (n : Nat) := n * (n + 1) / 2

def seedOrder (n : Nat) := n * slots n + 2
def cutoff (n : Nat) := seedOrder n + n

theorem slots_pos {n : Nat} (hn : 0 < n) : 0 < slots n := by
  have h := Nat.mul_le_mul_right (n+1) (show 1 ≤ n by omega)
  unfold slots
  omega

theorem codim_growth (c : Nat → Nat) (k n : Nat)
    (start : 0 < c k) (mono : ∀ i, k ≤ i → c i ≤ c (i+1))
    (increase : ∀ i, k ≤ i → 1 ≤ c i → c i ≤ n → c i < c (i+1)) :
    n < c (k+n) := by
  suffices ∀ j, j ≤ n → j < c (k+j) from this n (Nat.le_refl n)
  intro j
  induction j with
  | zero => intro _; exact start
  | succ j ih =>
    intro bound
    have hj := ih (by omega)
    have h := mono (k+j) (by omega)
    have h' := increase (k+j) (by omega) (by omega)
    change j+1 < c (k+j+1)
    omega

theorem box_bound (k b n : Nat) :
    (k+b)^(n+1) ≤ (k+b) * k^n + n*b*(k+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (k+b)^(n+1)*k + (k+b)^(n+1)*b := by rw [Nat.pow_succ (k+b) (n+1), Nat.mul_add]
      _ ≤ ((k+b)*k^n + n*b*(k+b)^n)*k + (k+b)^(n+1)*b :=
        Nat.add_le_add_right (Nat.mul_le_mul_right k ih) _
      _ ≤ (k+b)*k^n*k + n*b*(k+b)^n*(k+b) + (k+b)^(n+1)*b := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.le_add_right k b)) _) _
      _ = _ := by
        rw [Nat.succ_mul n b, Nat.add_mul (n*b) b, Nat.pow_succ k n,
          Nat.pow_succ (k+b) n]
        ac_rfl

theorem box_gap (q b n k : Nat) (hk : (q+1)*n*b < k) :
    q * (k+b)^n < (q+1) * k^n := by
  have hp : 0 < k+b := by omega
  have hh := Nat.mul_lt_mul_of_pos_right (show (q+1)*n*b < k+b by omega)
    (Nat.pow_pos (n := n) hp)
  have he : (q+1) * (n*b*(k+b)^n) < (k+b)^(n+1) := by
    rw [Nat.pow_succ, Nat.mul_comm ((k+b)^n)]
    simpa only [Nat.mul_assoc] using hh
  have hs := Nat.mul_le_mul_left (q+1) (box_bound k b n)
  rw [Nat.mul_add (q+1), Nat.succ_mul q ((k+b)^(n+1))] at hs
  have h : q*(k+b)^(n+1) < (q+1)*((k+b)*k^n) := by omega
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_left_comm (q+1),
      Nat.mul_comm (k+b) ((q+1)*k^n)] at h
  exact Nat.lt_of_mul_lt_mul_right h

example : cutoff 4 = 46 := by decide
example : slots 4 + 1 = 11 := by decide

end Gromov
