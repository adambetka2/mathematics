module

public import Gromov.EqualMetrics.FineThreshold
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all Mathlib.Analysis.Normed.Operator.Basic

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
      ∀ ε : M → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ G : Fin k → M → R q, (∀ a, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) r (G a)) ∧
          (∀ a b, same (metric (n := n) (G a)) (metric (G b))) ∧
          ∀ a x, ‖G a x - F a x‖ < ε x) ↔ n ≤ q :=
  fine_threshold n k q hn hk hq r hr hs

example (hn : 0 < n) (hk : 0 < k) (hq : 2*n ≤ q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (F : Fin k → M → R q) (hF : ∀ a, Continuous (F a))
    (ε : M → ℝ) (hc : Continuous ε) (hε : ∀ x, 0 < ε x) :
    ∃ G : Fin k → M → R q, (∀ a, SmoothMap n (G a) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target, Function.Injective (fderiv ℝ (localMap (G a) c) x)) ∧
      (∀ a b, same (metric (n := n) (G a)) (metric (G b))) ∧
      ∀ a x, ‖G a x - F a x‖ < ε x :=
  fine_immersions n k q hn hk hq M F hF ε hc hε

#print axioms fine_threshold
#print axioms fine_immersions
#print axioms Fine.simultaneous
#print axioms Fine.scheduled_global
#print axioms Fine.Weights.regular_generic
#print axioms Fine.Weights.estimate

end Gromov.EqualMetrics.Folding
end
