module
public import gromov.equal_metrics.gromov78_tuples
public import Mathlib.Topology.TietzeExtension

@[expose] public section
noncomputable section
namespace Wave3.Equal
open Gromov Gromov.Targets Gromov.EqualMetrics

def Density (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] (q : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → M → R q) (ε : ℝ), (∀ i, Continuous (f i)) → 0 < ε →
    ∃ g : Fin m → M → R q, (∀ i, Immersion n (g i)) ∧
      (∀ i j, EqualMetric (n := n) (g i) (g j)) ∧
      (∀ i x, ‖g i x - f i x‖ < ε)

def SurfaceTarget : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (R 2) M] [CompactSpace M],
    (∃ e : M → R 3, Function.Injective e ∧ Immersion 2 e) → Density 2 M 7
end Wave3.Equal
