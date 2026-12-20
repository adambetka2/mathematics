module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A second-difference bound for stress-shortening.md §1

Sum a lower bound for the second differences over a q by q square.
The telescoped result is bounded by the initial trace. This argument
needs estimates only at integer lengths and away from index zero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.BridgeSecond

def D (H : ℕ → ℝ) (v n : ℕ) := H n - 2*H (n+v) + H (n+2*v)

private theorem telescope (f : ℕ → ℝ) (q : ℕ) (d : ℝ)
    (step : ∀ i < q, d ≤ f i - f (i+1)) :
    q*d ≤ f 0 - f q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ]
    linarith only [ih (fun i hi => step i (by omega)),step q (by omega)]

theorem square (H : ℕ → ℝ) (a q v : ℕ) (d : ℝ)
    (low : ∀ i < q, ∀ j < q, d ≤ D H v (a+i*v+j*v)) :
    (q:ℝ)^2 * d ≤ H a - 2*H (a+q*v) + H (a+q*v+q*v) := by
  let f (i : ℕ) := H (a+i*v) - H (a+i*v+q*v)
  have step (i : ℕ) (hi : i < q) : q*d ≤ f i - f (i+1) := by
    let g (j : ℕ) := H (a+i*v+j*v) - H (a+i*v+j*v+v)
    have h : q*d ≤ g 0 - g q := by
      apply telescope
      intro j hj
      apply (low i hi j hj).trans_eq
      simp only [D,g,Nat.succ_mul,← Nat.add_assoc,two_mul]
      ring
    apply h.trans_eq
    simp only [f,g,Nat.succ_mul,Nat.zero_mul,Nat.add_zero,← Nat.add_assoc]
    rw [Nat.add_right_comm (a+i*v) v (q*v)]
    ring
  have h := telescope f q (q*d) step
  simp only [f,Nat.zero_mul,Nat.add_zero] at h
  linarith only [h]

theorem bound (H : ℕ → ℝ) {v b t : ℕ} (hv : 1 ≤ v) (hb : 8*v ≤ b) (ht : b ≤ t)
    (hn : ∀ n : ℕ, 1 ≤ n → 0 ≤ H n)
    (hm : ∀ i j : ℕ, 1 ≤ i → i ≤ j → H j ≤ H i)
    (dn : ∀ n : ℕ, 1 ≤ n → 0 ≤ D H v n)
    (dm : ∀ i j : ℕ, 1 ≤ i → i ≤ j → D H v j ≤ D H v i) :
    D H v (t-2*v) ≤ (4*(2*(v:ℝ))/b)^2 * H (b/2) := by
  let q := b/(8*v)+1
  let a := b/2
  have ha : 1 ≤ a := by unfold a; omega
  have span (i : ℕ) (hi : i < q) : 8*(i*v) ≤ b := by
    have e : i ≤ b/(8*v) := Nat.le_of_lt_succ hi
    rw [← Nat.mul_assoc,Nat.mul_comm 8 i,Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ e).trans (Nat.div_mul_le_self _ _)
  have h : (q:ℝ)^2 * D H v (t-2*v) ≤ H a := by
    apply (square H a q v _ ?_).trans
    · have h₁ := hn (a+q*v) (by omega)
      have h₂ := hm (a+q*v) (a+q*v+q*v) (by omega) (by omega)
      linarith only [h₁,h₂]
    · intro i hi j hj
      apply dm _ _ (by omega)
      have h₁ := span i hi
      have h₂ := span j hj
      unfold a
      omega
  have big : (b:ℝ) ≤ 4*(2*(v:ℝ))*q := by
    have e : b ≤ 8*v*q := (Nat.lt_mul_div_succ b (by omega : 0 < 8*v)).le
    rw [show 4*(2*(v:ℝ)) = 8*v by ring]
    exact_mod_cast e
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le big 2)
    (dn (t-2*v) (by omega))).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end YMMassGap.BridgeSecond
