module
public import gromov.curved.analytic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov.Targets Gromov.Curved
open scoped Manifold ContDiff
variable {q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
local notation "I" => 𝓘(ℝ,R q)

/-- In every source and destination coordinate pair, the map pulls
the target metric back to itself. -/
def Preserves (h : Tensors q N) (f : N → N) : Prop :=
  ∀ c d : Chart q N, ∀ x ∈ domain f c d, induced (h d) (inCharts f c d) x = h c x

/-- A compact set meets every orbit of the analytic isometries. -/
def Cocompact (h : Tensors q N) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∀ y : N,
    ∃ f : N ≃ₘ^ω⟮I,I⟯ N, Preserves h f ∧ f y ∈ K

/-- On an arbitrary supplied atlas only closure under the chosen
isometries is needed. -/
def Covered (h : Tensors q N) : Prop :=
  ∃ K : Set N, IsCompact K ∧ ∀ y : N, ∃ f : N ≃ₜ N, Preserves h f ∧ f y ∈ K ∧
    ∀ d : Chart q N, f.transOpenPartialHomeomorph d.val ∈ atlas (R q) N
end Wave3.AnalyticTargets
