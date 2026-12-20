module
public import wave3.differential_waring.statement
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE Wave3.Global Gromov.Targets
open scoped Manifold
variable {n : ℕ}
def CubicBound (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] (q : ℕ) : Prop :=
  ∀ g : TM 𝓘(ℝ,R n) M → ℝ, Tensor 𝓘(ℝ,R n) 3 g → Decomposes 3 q g
end Wave3.Waring
