module

public import gromov.quantum.gtg.dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}
open Transfer
variable {T : H →L[ℝ] H} {Ω : H}

/-- Back-propagate sparse contraction measurements by log convexity.
No division by a correlation, which may vanish. -/
theorem recurrent {D : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (pos : ∀ n, 0 ≤ D n)
    (convex : ∀ n, D (n+1)^2 ≤ D n * D (n+2))
    (hits : ∀ m, ∃ n ≥ m, D (n+1) ≤ q * D n) :
    ∀ n, D n ≤ q^n * D 0 := by
  have step (n : ℕ) : D (n+1) ≤ q * D n := by
    obtain ⟨k,hk,h⟩ := hits n
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      apply ih
      by_contra! hlt
      have hp := lt_of_le_of_lt (mul_nonneg hq (pos k)) hlt
      have he := (convex k).trans (mul_le_mul_of_nonneg_left h (pos k))
      nlinarith only [he, mul_lt_mul_of_pos_right hlt hp]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact (step n).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by ring))

/-- The trial dimension, overlap budget and source family may all change with time. -/
theorem orbit (B : Block T Ω) (x : H) {q : ℝ} (hq : 0 ≤ q)
    (hits : ∀ m : ℕ, ∃ n ≥ m, ∃ (r : ℕ) (w : Fin r → K) (j : Fin r → H) (L : ℝ),
      0 < L ∧ Overlap w L ∧ Tests T w j ∧
        L * (1-q) * ‖T^[n] x‖^2 ≤ 2 * power (response j (T^[n] x))) :
    ∀ n, ‖T^[n] x‖^2 ≤ q^n * ‖x‖^2 := by
  apply recurrent (D := fun n => ‖T^[n] x‖^2) hq (fun _ => sq_nonneg _)
  · intro n
    let y := T^[n] x
    have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y (T (T y))) 2
    rw [sq_abs, ← B.symm, real_inner_self_eq_norm_sq, mul_pow] at hc
    rw [Function.iterate_succ_apply' T (n+1), Function.iterate_succ_apply' T n]
    exact hc
  · intro m
    obtain ⟨n,hn,r,w,j,L,hL,hw,ht,hc⟩ := hits m
    refine ⟨n,hn,?_⟩
    rw [Function.iterate_succ_apply' T n]
    apply le_of_mul_le_mul_left _ hL
    linarith only [hc, ht.loss B hw hL (T^[n] x)]

end Gromov.Quantum.GTG
