module
public import wave3.differential_waring.proof
public import wave3.exact_cubes.statement
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE Gromov.Targets
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]

theorem cubes_compact [CompactSpace M] (hn : 0 < n) :
    CubicBound (n := n) M (5*(symDim n 3+n)) :=
  compact (M := M) (p := 3) hn (by decide) ⟨1,rfl⟩

theorem cubes_general (hn : 0 < n) :
    CubicBound (n := n) M (6*(symDim n 3+n)) :=
  general (M := M) (p := 3) hn (by decide) ⟨1,rfl⟩
end Wave3.Waring
