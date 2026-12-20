module
public import wave3.free_tori.statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open scoped ContDiff

structure Loop (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  period : Function.Periodic f (2*Real.pi)

def Seed (n : ℕ) : Prop :=
  ∃ U V : Fin n → ℝ → ℝ, (∀ i, Loop (U i)) ∧ (∀ i, Loop (V i)) ∧
    ∀ t : ℝ, (Matrix.of fun i j : Fin n =>
      (if i = j then deriv (U i) t else 0) + deriv (deriv (V i)) t).det ≠ 0
end Wave3.FreeTori
