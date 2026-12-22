module
public import Gromov.Joint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def AmbientOpen (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h → Close w (metric X) h →
    ∃ F : R q ≃ₜ R q, ContDiff ℝ ∞ (F : R q → R q) ∧
      ContDiff ℝ ∞ (F.symm : R q → R q) ∧
      HasCompactSupport (fun y => F y - y) ∧ same (metric (F ∘ X)) h

def RegularCase (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop :=
  ∀ U : Set (M → R q), GoodSet n U → LocallyOpen n U → ∀ X ∈ U,
    Topology.IsEmbedding X → AmbientOpen n X
end Wave3.Ambient
