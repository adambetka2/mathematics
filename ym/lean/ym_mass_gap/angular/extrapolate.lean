module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A real polynomial bounded on d+1 equally spaced samples stays controlled
after doubling the mesh. Iteration costs exponentially in the degree, even
when the number of initial samples increases with the cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Polynomial Function fwdDiff
namespace YMMassGap.Angular

private lemma first_column {f : ℝ → ℝ} {M : ℝ} {d : ℕ}
    (h : ∀ i : ℕ, i ≤ d → |f i| ≤ M) (j i : ℕ) (hij : i + j ≤ d) :
    |(Δ_[(1:ℝ)]^[j] f) i| ≤ 2 ^ j * M := by
  induction j generalizing i with
  | zero => simpa using h i (by omega)
  | succ j ih =>
    rw [iterate_succ_apply', fwdDiff, ← Nat.cast_succ, pow_succ]
    exact (abs_sub _ _).trans (by linarith [ih i (by omega), ih (i+1) (by omega)])

private lemma propagate {p : ℝ[X]} {M : ℝ} {d : ℕ} (hp : p.natDegree ≤ d)
    (h : ∀ i : ℕ, i ≤ d → |p.eval (i:ℝ)| ≤ M) (n j : ℕ) :
    |(Δ_[(1:ℝ)]^[j] p.eval) n| ≤ 2 ^ j * 3 ^ n * M := by
  have hm := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  induction n generalizing j with
  | zero =>
    by_cases hj : j ≤ d
    · simpa using first_column h j 0 (by omega)
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by omega)), Pi.zero_apply,
      abs_zero]
    positivity
  | succ n ih =>
    have step := ih (j+1)
    rw [iterate_succ_apply', fwdDiff, ← Nat.cast_succ, pow_succ] at step
    rw [pow_succ]
    have triangle := abs_add_le ((Δ_[(1:ℝ)]^[j] p.eval) (↑(n+1 : ℕ)) -
      (Δ_[(1:ℝ)]^[j] p.eval) n) ((Δ_[(1:ℝ)]^[j] p.eval) n)
    rw [sub_add_cancel] at triangle
    linarith [ih j]

/-- Extrapolate by a dyadic factor using only values at 0, ... , d. -/
theorem dyadic {p : ℝ[X]} {M : ℝ} {d : ℕ} (hp : p.natDegree ≤ d)
    (h : ∀ i : ℕ, i ≤ d → |p.eval (i:ℝ)| ≤ M) (k i : ℕ) (hi : i ≤ d) :
    |p.eval ((2:ℝ)^k * i)| ≤ 3 ^ (2*d*k) * M := by
  have hm := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  induction k generalizing i with
  | zero => simpa using h i hi
  | succ k ih =>
    let q := p.comp (C ((2:ℝ)^k) * X)
    have hq : q.natDegree ≤ d := by
      unfold q
      rw [natDegree_comp]
      calc
        _ ≤ p.natDegree * (natDegree (C ((2:ℝ)^k)) + natDegree (X : ℝ[X])) :=
          Nat.mul_le_mul_left _ (natDegree_mul_le)
        _ ≤ d := by simpa using hp
    have b : ∀ j : ℕ, j ≤ d → |q.eval (j:ℝ)| ≤ 3 ^ (2*d*k) * M := by
      intro j hj
      simpa [q,eval_comp] using ih j hj
    have e := propagate hq b (2*i) 0
    simp only [iterate_zero_apply,pow_zero,one_mul] at e
    have t : q.eval ((2*i:ℕ):ℝ) = p.eval ((2:ℝ)^(k+1) * i) := by
      simp only [q,eval_comp,eval_mul,eval_C,eval_X,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      congr 1
      ring
    rw [t] at e
    refine e.trans ?_
    rw [Nat.mul_succ, pow_add]
    have a : (3:ℝ)^(2*i) ≤ 3^(2*d) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ 3 ^ (2*d) * (3 ^ (2*d*k) * M) := mul_le_mul_of_nonneg_right a (by positivity)
      _ = _ := by ring

end YMMassGap.Angular
