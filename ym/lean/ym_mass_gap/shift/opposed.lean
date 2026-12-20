module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Testing one-slice responses by differences of the two forces

D takes one angular derivative per link of the middle slice.
The inner product lives on the entire path. The estimate uses the
upper bound on the Hessian of the middle action, with no lower bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped InnerProductSpace

namespace YMMassGap.Shift.Opposed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E : Type*} [Fintype E]
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →ₗ[ℝ] H

structure Middle (D A : E → Op H) (M : ℝ) : Prop where
  parts : ∀ i g v, ⟪D i g, v⟫_ℝ = ⟪g, A i v⟫_ℝ
  curvature : ∀ b : E → H,
     (∑ i, ∑ j, ⟪D i (A j (b j)) - A j (D i (b j)), b i⟫_ℝ) ≤
       M * ∑ i, ‖b i‖ ^ 2

variable {D A : E → Op H} {M : ℝ} (m : Middle D A M)

include m in
theorem divergence (b : E → H) (hb : ∀ i j, i ≠ j → D i (b j) = 0) :
    ‖∑ j, A j (b j)‖ ^ 2 ≤ ∑ i, (‖D i (b i)‖^2 + M * ‖b i‖^2) := by
  classical
  have he (i j : E) :
      ⟪A j (D i (b j)), b i⟫_ℝ = if i = j then ‖D i (b i)‖ ^ 2 else 0 := by
    by_cases h : i = j
    · subst j
      rw [real_inner_comm, ← m.parts, real_inner_self_eq_norm_sq, ite_eq_left rfl]
    · simp [hb i j h, h]
  have hc := m.curvature b
  simp only [inner_sub_left, he, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at hc
  rw [← real_inner_self_eq_norm_sq, inner_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← m.parts, map_sum, sum_inner]
  linarith only [hc]

include m in
theorem test (b : E → H) (hb : ∀ i j, i ≠ j → D i (b j) = 0)
    (g u : H) (hu : ∀ i, D i u = 0) (w : E → ℝ) :
    (∑ i, w i * ⟪D i g, b i⟫_ℝ) ^ 2 ≤
      ‖g-u‖^2 * ∑ i, (w i)^2 * (‖D i (b i)‖^2 + M * ‖b i‖^2) := by
  let v (i : E) := w i • b i
  have hv : ∀ i j, i ≠ j → D i (v j) = 0 := by
    intro i j h
    simp [v, hb i j h]
  have he : (∑ i, w i * ⟪D i g, b i⟫_ℝ) = ⟪g-u, ∑ i, A i (v i)⟫_ℝ := by
    simp only [inner_sum, ← m.parts, map_sub, hu, sub_zero, v, real_inner_smul_right]
  rw [he, sq]
  have hi := real_inner_mul_inner_self_le (g-u) (∑ i, A i (v i))
  simp only [real_inner_self_eq_norm_sq] at hi
  refine le_trans hi (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans (divergence m v hv) (Finset.sum_le_sum fun i _ => ?_)
  simp only [v, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact le_of_eq (by ring)

include m in
/-- A bound for the sum of squares of the *energies*. The pairings in
hp follow from conditioning on the middle field and using independent
neighbors. Only a one-link derivative estimate is needed for each b i. -/
theorem simultaneous (b : E → H) (hb : ∀ i j, i ≠ j → D i (b j) = 0)
    (g u : H) (hu : ∀ i, D i u = 0) (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ i, ⟪D i g, b i⟫_ℝ = ‖D i g‖ ^ 2)
    (hk : ∀ i, ‖D i (b i)‖^2 + M * ‖b i‖^2 ≤ K) :
    (∑ i, (‖D i g‖^2)^2) ≤ K * ‖g-u‖^2 := by
  let s := ∑ i, (‖D i g‖^2)^2
  have h := test m b hb g u hu (fun i => ‖D i g‖^2)
  simp only [hp, ← sq] at h
  have hq : s^2 ≤ (K * ‖g-u‖^2) * s := by
    rw [mul_comm K, mul_assoc]
    refine le_trans h (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold s
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hk i) (sq_nonneg _)
  by_cases hs : 0 < s
  · rw [sq] at hq
    exact le_of_mul_le_mul_right hq hs
  · exact (not_lt.mp hs).trans (mul_nonneg hK (sq_nonneg _))

end YMMassGap.Shift.Opposed

