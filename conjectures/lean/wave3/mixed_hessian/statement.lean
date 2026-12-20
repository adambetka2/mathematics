module
public import wave3.free_tori.statement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Wave3.FreeTori
abbrev Block := Fin 4 ⊕ Fin 5
abbrev Domain := Wave3.FreeTori.Space (Fin 3 ⊕ Fin 3)

def mixed (col : Block ≃ Fin 3 × Fin 3) (F : Block → Domain → ℝ) (x : Domain) :=
  Matrix.of fun i j : Block => H (F i) (.inl (col j).1) (.inr (col j).2) x

/-- The order of the nine mixed columns is immaterial. -/
def ThreeByThree : Prop :=
  ∃ (F : Block → Domain → ℝ), (∀ i, Periodic (F i)) ∧
    ∀ (col : Block ≃ Fin 3 × Fin 3) (x : Domain), (mixed col F x).det ≠ 0
end Wave3.MixedHessian
