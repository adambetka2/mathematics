module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace Wave3.Burnett
open Function
variable {I : Type} [DecidableEq I]
abbrev Weights (I : Type) := I → ℝ
def Pivot (f : Weights I → ℝ) (i : I) (g : Weights I → ℝ) : Prop :=
  ∀ x t, f (update x i t) - f x = (t - x i) * g x

def Separated (δ : ℝ) (f : Weights I → ℝ) : Prop :=
  ∃ i g, Pivot f i g ∧ ((∀ x, δ ≤ |g x|) ∨ ∃ j h, Pivot g j h ∧ ∀ x, δ ≤ |h x|)

def Selection (I J : Type) [DecidableEq I] [Fintype J] : Prop :=
  ∀ (δ d : ℝ), 0 < δ → 1 ≤ d → 4 < d * δ →
  ∀ F : J → Weights I → ℝ, (∀ j, Separated δ (F j)) →
  ∃ x : Weights I, (∀ i, d ≤ x i ∧ x i ≤ d * (2 * Fintype.card J + 1)) ∧
    ∀ j, 1 < |F j x|
end Wave3.Burnett
