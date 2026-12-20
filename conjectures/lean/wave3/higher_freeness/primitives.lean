module
public import wave3.higher_freeness.statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open scoped ContDiff
variable {M : ℕ}

def trig (a b : Fin M → ℝ) (t : ℝ) :=
  ∑ j : Fin M, (2*a j * Real.cos ((j.val+1:ℝ)*t) - 2*b j * Real.sin ((j.val+1:ℝ)*t))

theorem trig_smooth (a b : Fin M → ℝ) : ContDiff ℝ ∞ (trig a b) := by
  unfold trig
  fun_prop

theorem trig_periodic (a b : Fin M → ℝ) : Function.Periodic (trig a b) (2*Real.pi) := by
  intro t
  unfold trig
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (j.val+1:ℝ)*(t+2*Real.pi) = (j.val+1:ℝ)*t + (↑(j.val+1 : ℕ) : ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem trig_deriv (a b : Fin M → ℝ) :
    deriv (trig a b) = trig (fun j => -(j.val+1:ℝ)*b j) (fun j => (j.val+1:ℝ)*a j) := by
  funext t
  apply HasDerivAt.deriv
  unfold trig
  apply HasDerivAt.fun_sum
  intro j _
  have h := (hasDerivAt_id' t).const_mul (j.val+1:ℝ)
  convert (h.cos.const_mul (2*a j)).sub (h.sin.const_mul (2*b j)) using 1
  ring

theorem trig_even (a b : Fin M → ℝ) (s : ℕ) (t : ℝ) :
    iteratedDeriv (2*s) (trig a b) t = (-1:ℝ)^s *
      ∑ j : Fin M, (j.val+1:ℝ)^(2*s) *
        (2*a j * Real.cos ((j.val+1:ℝ)*t) - 2*b j * Real.sin ((j.val+1:ℝ)*t)) := by
  induction s generalizing a b with
  | zero => simp [trig]
  | succ s ih =>
    rw [Nat.mul_succ,iteratedDeriv_succ',iteratedDeriv_succ',trig_deriv,trig_deriv,ih,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem trig_primitive (a b : Fin M → ℝ) (k : ℕ) :
    ∃ c d : Fin M → ℝ, iteratedDeriv k (trig c d) = trig a b := by
  induction k with
  | zero => exact ⟨a,b,by simp⟩
  | succ k ih =>
    obtain ⟨c,d,h⟩ := ih
    refine ⟨fun j => d j / (j.val+1:ℝ),fun j => -c j / (j.val+1:ℝ),?_⟩
    rw [iteratedDeriv_succ',trig_deriv,← h]
    congr 2
    · funext j
      have hn : (j.val+1:ℝ) ≠ 0 := by positivity
      field_simp
    · funext j
      have hn : (j.val+1:ℝ) ≠ 0 := by positivity
      field_simp

theorem rescale {F G : ℝ → ℝ} {k : ℕ} (h : ContDiff ℝ ∞ F)
    (he : iteratedDeriv k F = G) (N : ℝ) (s : ℕ) (t : ℝ) :
    iteratedDeriv (k+s) (fun y => F (N*y)) t = N^(k+s) * iteratedDeriv s G (N*t) := by
  rw [iteratedDeriv_comp_const_mul (h.of_le (by simp))]
  have hh : iteratedDeriv (k+s) F = iteratedDeriv s G := by
    rw [← he,Nat.add_comm,iteratedDeriv_eq_iterate,Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate,← iteratedDeriv_eq_iterate]
  rw [hh]

theorem trig_matrix {r : ℕ} (a b : Fin r → Fin M → ℝ)
    (h : ∀ t : ℝ, (Matrix.of (fun i s : Fin r => ∑ j : Fin M, ((j.val:ℝ)+1)^(2*s.val) *
      (2*a i j * Real.cos (((j.val:ℝ)+1)*t) - 2*b i j * Real.sin (((j.val:ℝ)+1)*t)))).det ≠ 0)
    (t : ℝ) :
    (Matrix.of fun i s : Fin r => iteratedDeriv (2*s.val) (trig (a i) (b i)) t).det ≠ 0 := by
  let A := Matrix.of (fun i s : Fin r => ∑ j : Fin M, ((j.val:ℝ)+1)^(2*s.val) *
      (2*a i j * Real.cos (((j.val:ℝ)+1)*t) - 2*b i j * Real.sin (((j.val:ℝ)+1)*t)))
  let d := fun s : Fin r => (-1:ℝ)^s.val
  have he : (Matrix.of fun i s : Fin r => iteratedDeriv (2*s.val) (trig (a i) (b i)) t) =
      Matrix.of (fun i s => d s * A i s) := by
    ext i s
    exact trig_even _ _ _ _
  rw [he,Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by norm_num)) (h t)
end Wave3.HigherFreeness
