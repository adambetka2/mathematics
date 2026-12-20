module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Equispaced extrapolation in stress-shortening.md §4, in units of v. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Polynomial
namespace YMMassGap.BridgeGrid

def coeff (p i : ℕ) (x : ℝ) :=
  (Lagrange.basis (range p) (fun j : ℕ => (j:ℝ)) i).eval (-x)

private theorem nodes (p : ℕ) : Set.InjOn (fun j : ℕ => (j:ℝ)) (range p) :=
  fun _ _ _ _ e => Nat.cast_injective e

theorem origin {p : ℕ} (hp : 0 < p) (i : ℕ) :
    coeff p i 0 = if i = 0 then 1 else 0 := by
  unfold coeff
  rw [neg_zero]
  have h := mem_range.mpr hp
  split
  · subst i
    simpa using Lagrange.eval_basis_self (nodes p) h
  · rename_i hi
    simpa using Lagrange.eval_basis_of_ne (v := fun j : ℕ => (j:ℝ)) hi h

theorem exact_poly {p : ℕ} (P : ℝ[X]) (h : P.natDegree < p) (x : ℝ) :
    ∑ i ∈ range p, coeff p i x * P.eval (i:ℝ) = P.eval (-x) := by
  have hd : P.degree < ((range p).card : WithBot ℕ) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)
  have e := congrArg (fun Q : ℝ[X] => Q.eval (-x)) (Lagrange.eq_interpolate (nodes p) hd)
  rw [Lagrange.interpolate_apply] at e
  simpa only [coeff, eval_finsetSum, eval_mul, eval_C, mul_comm] using e.symm

private theorem linear (P : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |P.eval (-x) - P.eval 0| ≤ C * x := by
  have d : X - C (0:ℝ) ∣ P - C (P.eval 0) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨Q,h⟩ := d
  have c : Continuous (fun x : ℝ => Q.eval (-x)) := Q.continuous.comp continuous_neg
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|B|, abs_nonneg _, fun x hx => ?_⟩
  have e := congrArg (fun R : ℝ[X] => R.eval (-x)) h
  simp only [eval_sub,eval_C,eval_mul,eval_X,sub_zero] at e
  rw [e, abs_mul, abs_neg, abs_of_nonneg hx.1, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
    ((hB x hx).trans (le_abs_self B))) hx.1

theorem variation (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      ∑ i ∈ range p, |coeff p i x - coeff p i 0| ≤ C * x := by
  choose B b h using fun i => linear (Lagrange.basis (range p) (fun j : ℕ => (j:ℝ)) i)
  refine ⟨∑ i ∈ range p, B i, sum_nonneg (fun i _ => b i), fun x hx => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i _ => by simpa only [coeff, neg_zero] using h i x hx

theorem good {p : ℕ} (hp : 0 < p) (a : ℕ → ℝ) (x : ℝ)
    (bound : ∀ i ∈ range p, |a i| ≤ 2 * a 0) :
    |(∑ i ∈ range p, coeff p i x * a i) - a 0| ≤
      (∑ i ∈ range p, |coeff p i x - coeff p i 0|) * (2 * a 0) := by
  have e : (∑ i ∈ range p, coeff p i 0 * a i) = a 0 := by
    simp [origin hp, ite_mul, hp]
  have d : (∑ i ∈ range p, coeff p i x * a i) - a 0 =
      ∑ i ∈ range p, (coeff p i x - coeff p i 0) * a i := by
    simp only [sub_mul, sum_sub_distrib, e]
  rw [d, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i hi) (abs_nonneg _)

end YMMassGap.BridgeGrid
