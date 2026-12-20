module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open scoped ContDiff

def dimension (k : ℕ) := (k+2).choose 2 - 1
abbrev Orders (k : ℕ) := {ij : ℕ × ℕ // 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ k}
abbrev Target (k : ℕ) := Fin (dimension k) → ℝ

def KFree (k : ℕ) (F : ℝ × ℝ → Target k) : Prop :=
  ContDiff ℝ ∞ F ∧
  (∀ x y, F (x+2*Real.pi,y) = F (x,y)) ∧
  (∀ x y, F (x,y+2*Real.pi) = F (x,y)) ∧
  ∀ x y : ℝ, LinearIndependent ℝ (fun a : Orders k =>
    iteratedDeriv a.val.1 (fun u => iteratedDeriv a.val.2 (fun v => F (u,v)) y) x)

def ExistsFree (k : ℕ) : Prop := ∃ F, KFree k F
def DeLeo : Prop := ∀ k : ℕ, 2 ≤ k → ExistsFree k
end Wave3.HigherFreeness
