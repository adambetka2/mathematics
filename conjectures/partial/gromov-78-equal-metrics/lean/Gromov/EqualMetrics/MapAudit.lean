module

public import Gromov.EqualMetrics.MapThreshold
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets
open scoped Manifold ContDiff

example (hn : 0 < n) (hk : 2 ≤ k) (hq : 0 < q) {r : ℕ∞ω} (hr : 1 ≤ r) (hs : r ≤ ∞) :
    (∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
      ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ G : Fin k → M → R q, (∀ a, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) r (G a)) ∧
          (∀ a b, same (metric (n := n) (G a)) (metric (G b))) ∧
          ∀ a, ∀ x ∈ K, ‖G a x - F a x‖ < ε) ↔ n ≤ q :=
  map_threshold n k q hn hk hq r hr hs

example (hn : 0 < n) (hq : 0 < q) :
    (∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∀ f g : M → R q, Continuous f → Continuous g → ∀ K : Set M, IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∃ u v : M → R q, SmoothMap n u ∧ SmoothMap n v ∧
        EqualMetric (n := n) u v ∧ ∀ x ∈ K, ‖u x - f x‖ < ε ∧ ‖v x - g x‖ < ε) ↔ n ≤ q :=
  pair_threshold n q hn hq

#print axioms map_threshold
#print axioms pair_threshold
#print axioms sufficient
#print axioms obstruction
#print axioms smooth_tiles
#print axioms grid_fold
#print axioms skeleton

end Gromov.EqualMetrics.Folding
end
