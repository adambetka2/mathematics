module
public import Gromov.Targets
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def Riemannian (g : Tensors n M) : Prop :=
  SmoothTensor g ∧ ∀ c, ∀ x ∈ c.val.target, ∀ v : R n, v ≠ 0 →
    0 < ∑ i, ∑ j, v i * v j * g c x i j

def Realizes (g : Tensors n M) (X : M → R q) : Prop :=
  ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X ∧
  (∀ p, Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p)) ∧
  Topology.IsEmbedding X ∧ same (metric X) g

def YangWang : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M],
    ∀ g : Tensors n M, Riemannian g → ∃ X : M → R (slots n + 28), Realizes g X
end Wave3.GlobalEmbedding
