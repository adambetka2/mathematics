module
public import Gromov.Freedom.Multiplicity
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.NatEmbedding

@[expose] public section
noncomputable section
namespace Wave3.Multiplicity
open scoped ContDiff Manifold
open Set Gromov Gromov.Targets Gromov.Lifting Gromov.Freedom Gromov.Rigidity
abbrev Box := ℕ → Time

def InfiniteMany (n : ℕ) {q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∀ D : Set M, IsOpen D → D.Nonempty → Dᶜ.Nonempty →
    ∃ (Y : Box → M → R q) (K : Set M), IsCompact K ∧ K ⊆ D ∧ Maps n univ Y ∧
      Y 0 = X ∧ (∀ u, Realizes n X (Y u) univ) ∧ (∀ u, EqOn (Y u) X Kᶜ) ∧
      ∀ u v, Motion (Y u) (Y v) → u = v
end Wave3.Multiplicity
