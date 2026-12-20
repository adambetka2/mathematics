module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution
namespace Vacuum
abbrev Space := Fin 3 → ℝ
structure Mode where
  k : Space
  phase : ℝ

def omega (m : ℝ) (p : Mode) := √(m^2 + ∑ i, p.k i ^ 2)
def profile (p : Mode) (x : Space) := cos (p.phase + ∑ i, p.k i * x i)
def line (m : ℝ) (p : Mode) (t : ℝ) := exp (-omega m p * t) / (2 * omega m p)

variable {m : ℝ} {ι : Type*} [Fintype ι]

theorem dispersion (m : ℝ) (p : Mode) : omega m p ^ 2 = m^2 + ∑ i, p.k i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem threshold (m : ℝ) (p : Mode) : m ≤ omega m p := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- The positive-time Green function and its one-sided normalization. -/
theorem green (m : ℝ) (p : Mode) (hp : 0 < omega m p) (t : ℝ) :
    HasDerivAt (line m p) (-omega m p * line m p t) t ∧
    HasDerivAt (fun s => -omega m p * line m p s)
      ((m^2 + ∑ i, p.k i^2) * line m p t) t ∧
    -2 * (-omega m p * line m p 0) = 1 := by
  have h : HasDerivAt (line m p) (-omega m p * line m p t) t := by
    unfold line
    convert (((hasDerivAt_id' t).const_mul (-omega m p)).exp.div_const (2*omega m p)) using 1
    ring
  refine ⟨h,?_,?_⟩
  · rw [← dispersion]
    convert h.const_mul (-omega m p) using 1
    ring
  · simp only [line, mul_zero, exp_zero]
    field_simp

def covariance (m : ℝ) (modes : ι → Mode) (t : ℝ) (x y : Space) :=
  ∑ i, line m (modes i) t * profile (modes i) x * profile (modes i) y

/-- Reflection through time zero. Finite sums permit arbitrary test points.
Physical insertions have nonnegative times, but the square identity is algebraic. -/
theorem reflection {J : Type*} [Fintype J] (m : ℝ) (modes : ι → Mode)
    (t c : J → ℝ) (x : J → Space) :
    0 ≤ ∑ a, ∑ b, c a*c b*covariance m modes (t a+t b) (x a) (x b) := by
  let f := fun i a => c a * profile (modes i) (x a) * exp (-omega m (modes i) * t a)
  have he (a b : J) :
      c a*c b*covariance m modes (t a+t b) (x a) (x b) =
        ∑ i, f i a * f i b / (2*omega m (modes i)) := by
    rw [covariance, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold line f
    rw [mul_add, exp_add]
    ring
  simp_rw [he]
  rw [show (∑ a, ∑ b, ∑ i, f i a * f i b / (2*omega m (modes i))) =
      ∑ i, (∑ a, f i a)^2 / (2*omega m (modes i)) by
    simp_rw [sq, sum_mul_sum, sum_div]
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]]
  exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- The diagonal correlation of a spatially smeared real linear field. -/
def corr (m : ℝ) (p : ι → Mode) (u : ι → ℝ) (t : ℝ) :=
  ∑ i, u i ^ 2 * line m (p i) t

def energy (m : ℝ) (p : ι → Mode) (u : ι → ℝ) (t : ℝ) :=
  ∑ i, omega m (p i) * (u i ^ 2 * line m (p i) t)

theorem evolution (p : ι → Mode) (u : ι → ℝ) (hp : ∀ i, 0 < omega m (p i)) (t : ℝ) :
    Flow (corr m p u) (energy m p u) 0 t := by
  unfold Flow corr energy
  rw [zero_mul, zero_sub, ← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (green m (p i) (hp i) t).1.const_mul (u i ^ 2) using 1
  ring

theorem massive (p : ι → Mode) (u : ι → ℝ) (hm : 0 < m) {a b : ℝ} (hab : a ≤ b) :
    corr m p u b ≤ exp (-m*(b-a)) * corr m p u a := by
  have hp := fun i => hm.trans_le (threshold m (p i))
  have cov (t : ℝ) : m * corr m p u t ≤ energy m p u t := by
    rw [corr, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (threshold m _) ?_
    unfold line
    have := hp i
    positivity
  obtain ⟨l,hl,step⟩ := Flow.window hab (fun t _ => evolution p u hp t) (fun t _ => cov t)
  unfold Step at step
  rw [zero_sub] at step
  exact (le_add_of_nonneg_right hl).trans_eq step

end Vacuum

end Gromov.Quantum.GTG.Evolution
