module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open scoped ContDiff
abbrev Space (I : Type) := I → ℝ
variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

def e (i : I) : Space I := Pi.single i (1:ℝ)
def D (f : Space I → ℝ) (i : I) (x : Space I) := fderiv ℝ f x (e i)
def H (f : Space I → ℝ) (i j : I) (x : Space I) := D (D f j) i x

structure Periodic (f : Space I → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  period : ∀ i x, f (x + (2*Real.pi) • e i) = f x

structure Free (F : J → Space I → ℝ) : Prop where
  regular : ∀ j, Periodic (F j)
  onto : ∀ x : Space I, ∀ g : I → ℝ, ∀ h : I → I → ℝ, (∀ i j, h i j = h j i) →
    ∃ c : J → ℝ, (∀ i, ∑ l, c l * D (F l) i x = g i) ∧
      ∀ i j, ∑ l, c l * H (F l) i j x = h i j

def ExistsFree (n : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype J),
    Fintype.card I = n ∧ Fintype.card J = n*(n+3)/2 ∧ ∃ F : J → Space I → ℝ, Free F

variable [DecidableEq J]
structure Cross (F : L → Space (I ⊕ J) → ℝ) : Prop where
  regular : ∀ l, Periodic (F l)
  onto : ∀ x : Space (I ⊕ J), ∀ h : I → J → ℝ, ∃ c : L → ℝ,
    ∀ i j, ∑ l, c l * H (F l) (.inl i) (.inr j) x = h i j

def ExistsCross (m n : ℕ) : Prop :=
  ∃ (I J L : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype J)
    (_ : DecidableEq J) (_ : Fintype L),
    Fintype.card I = m ∧ Fintype.card J = n ∧ Fintype.card L = m*n ∧
    ∃ F : L → Space (I ⊕ J) → ℝ, Cross F

def Gromov22 : Prop := ∀ n : ℕ, 1 ≤ n → ExistsFree n
end Wave3.FreeTori
