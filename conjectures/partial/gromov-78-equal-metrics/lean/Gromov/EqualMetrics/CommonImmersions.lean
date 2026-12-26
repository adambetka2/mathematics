module

public import Gromov.EqualMetrics.CommonMaps

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets
open scoped Manifold ContDiff

def ImmersionRange : Prop :=
  ∀ n k q : ℕ, 0 < n → 0 < k → 2 * n ≤ q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
  ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ G : Fin k → M → R q, (∀ a, Immersion n (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a, ∀ x ∈ K, ‖G a x - F a x‖ < ε

def PairImmersionRange : Prop :=
  ∀ n q : ℕ, 0 < n → 2 * n ≤ q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ f g : M → R q, Continuous f → Continuous g → ∀ K : Set M, IsCompact K →
  ∀ ε : ℝ, 0 < ε → C0ApproxEqualMetricImmOn (n := n) K f g ε

end Gromov.EqualMetrics.Folding
end
