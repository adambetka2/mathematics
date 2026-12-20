module
public import wave3.differential_waring.coefficients
public import Mathlib.Analysis.Convex.PartitionOfUnity
@[expose] public section
noncomputable section
namespace Wave3.Formal
open HigherOrderPDE Gromov.Targets Wave3.Global Wave3.Waring
open scoped Manifold ContDiff
open Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

local notation "I" => 𝓘(ℝ,R n)

/-- Continuous coefficient tensors in local smooth coordinates. -/
def ContinuousTensor (p : ℕ) (g : TM I M → ℝ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ (q : ℕ) (a : Fin q → M → ℝ) (b : Fin q → Fin p → M → ℝ),
      (∀ j, ContinuousOn (a j) U) ∧ (∀ j k, ContMDiffOn I 𝓘(ℝ) ∞ (b j k) U) ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y,
        g ⟨y,v⟩ = ∑ j, a j y * ∏ k, d I (b j k) ⟨y,v⟩

/-- Each row of the formal solution is a continuous scalar multiple of a
globally smooth exact one-form. The same potentials work for all tensors. -/
def ManifoldBound (p : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop :=
  ∃ z : Fin (symDim n p + n) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i)) ∧
    ∀ g : TM I M → ℝ, ContinuousTensor p g →
    ∃ c : Fin (symDim n p + n) → M → ℝ, (∀ i, Continuous (c i)) ∧
      ∀ w, (∑ i, (c i w.1 * d I (z i) w)^p) = g w
end Wave3.Formal
