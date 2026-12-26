module

public import Gromov.EqualMetrics.ImmersionRange
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets Gromov.Lorentz
open scoped Manifold ContDiff

variable {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

example (hn : 0 < n) (hk : 0 < k) (hq : 2 * n ≤ q) (F : Fin k → M → R q)
    (hF : ∀ a, Continuous (F a)) (K : Set M) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Fin k → M → R q, (∀ a, SmoothMap n (G a) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target, Function.Injective (fderiv ℝ (localMap (G a) c) x)) ∧
      (∀ a b, same (metric (n := n) (G a)) (metric (G b))) ∧
      ∀ a, ∀ x ∈ K, ‖G a x - F a x‖ < ε :=
  immersion_range n k q hn hk hq M F hF K hK ε hε

example (hn : 0 < n) (hq : 2 * n ≤ q) (f g : M → R q) (hf : Continuous f) (hg : Continuous g)
    (K : Set M) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ u v : M → R q, SmoothMap n u ∧ SmoothMap n v ∧ Immersion n (pairMap u v) ∧
      EqualMetric (n := n) u v ∧ ∀ x ∈ K, ‖u x - f x‖ < ε ∧ ‖v x - g x‖ < ε :=
  pair_immersion_range n q hn hq M f g hf hg K hK ε hε

#print axioms immersion_range
#print axioms pair_immersion_range
#print axioms Scheme.avoid
#print axioms Scheme.tests_onto
#print axioms Scheme.immersive
#print axioms Scheme.output_metric
#print axioms radial_window

end Gromov.EqualMetrics.Folding
end
