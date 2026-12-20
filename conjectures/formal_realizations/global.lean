module
public import formal_realizations.selection
public import differential_waring.frame
@[expose] public section
noncomputable section
namespace Wave3.Formal
open HigherOrderPDE Gromov.Targets
open scoped Manifold ContDiff
variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]

theorem manifold (hn : 0 < n) (ho : Odd p) : ManifoldBound (n := n) p M := by
  obtain ⟨z,hz,hs⟩ := Waring.spanning (M := M) hn p
  exact formal_of_spans ho hz hs
end Wave3.Formal
