module

public import Gromov.EqualMetrics.Statement
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets
open scoped Manifold ContDiff

def Approximation (n k q : ℕ) (r : ℕ∞ω) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
  ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ G : Fin k → M → R q, (∀ a, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) r (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a, ∀ x ∈ K, ‖G a x - F a x‖ < ε

def MapThreshold : Prop :=
  ∀ n k q : ℕ, 0 < n → 2 ≤ k → 0 < q →
    ∀ r : ℕ∞ω, 1 ≤ r → r ≤ ∞ → (Approximation n k q r ↔ n ≤ q)

def PairThreshold : Prop :=
  ∀ n q : ℕ, 0 < n → 0 < q →
    ((∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∀ f g : M → R q, Continuous f → Continuous g → ∀ K : Set M, IsCompact K →
      ∀ ε : ℝ, 0 < ε → C0ApproxEqualMetricOn (n := n) K f g ε) ↔ n ≤ q)

end Gromov.EqualMetrics.Folding
end
