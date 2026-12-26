module

public import Gromov.EqualMetrics.CommonImmersions

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets
open scoped Manifold ContDiff

def FineApproximation (n k q : ℕ) (r : ℕ∞ω) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
  ∀ ε : M → ℝ, Continuous ε → (∀ x, 0 < ε x) →
    ∃ G : Fin k → M → R q, (∀ a, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) r (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a x, ‖G a x - F a x‖ < ε x

def FineThreshold : Prop :=
  ∀ n k q : ℕ, 0 < n → 2 ≤ k → 0 < q →
    ∀ r : ℕ∞ω, 1 ≤ r → r ≤ ∞ → (FineApproximation n k q r ↔ n ≤ q)

def FineImmersions : Prop :=
  ∀ n k q : ℕ, 0 < n → 0 < k → 2 * n ≤ q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
  ∀ ε : M → ℝ, Continuous ε → (∀ x, 0 < ε x) →
    ∃ G : Fin k → M → R q, (∀ a, Immersion n (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a x, ‖G a x - F a x‖ < ε x

end Gromov.EqualMetrics.Folding
end
