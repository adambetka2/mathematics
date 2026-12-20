module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.Split
open Module
open scoped RealInnerProductSpace
variable {E G P N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]

def B (p : P) (n : N) (a : P) (b : N) : ℝ := ⟪p,a⟫ - ⟪n,b⟫

/-- Q v evaluates the metric coefficients on the diagonal (v,v). -/
structure Rule (U : Set (E × G)) (Q : E → G →L[ℝ] ℝ)
    (A : E × G → P) (C : E × G → N) : Prop where
  domain : IsOpen U
  pos : ∀ x ∈ U, ∀ v ≠ 0, 0 < Q v x.2
  separates : ∀ u, (∀ v ≠ 0, Q v u = 0) → u = 0
  plus : ∀ x ∈ U, ContDiffAt ℝ 2 A x
  minus : ∀ x ∈ U, ContDiffAt ℝ 2 C x
  metric : ∀ x ∈ U, ∀ v ≠ 0, ∀ u : G,
    B (fderiv ℝ A x (v,u)) (fderiv ℝ C x (v,u))
      (fderiv ℝ A x (v,u)) (fderiv ℝ C x (v,u)) = Q v x.2

def Bound (E G P N : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] : Prop :=
  ∀ (U : Set (E × G)) (Q : E → G →L[ℝ] ℝ) (A : E × G → P) (C : E × G → N),
    U.Nonempty → Rule U Q A C →
      finrank ℝ G ≤ finrank ℝ N ∧ finrank ℝ E + finrank ℝ G ≤ finrank ℝ P
end Wave3.Split
