module
public import wave3.differential_waring.assembly
public import wave3.differential_waring.frame
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE Gromov.Targets Wave3.Global
open scoped ContDiff Manifold
variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,R n)

/-- Differential Waring upper bound on a compact smooth manifold. -/
theorem compact [CompactSpace M] (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    CompactBound (n := n) p M := by
  obtain ⟨_,hz,hs⟩ := spanning (M := M) hn p
  exact compact_of_spans hn hp ho hz hs

/-- The noncompact variant uses the unrestricted affine line formula. -/
theorem general (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∀ g : TM I M → ℝ, Tensor I p g → Decomposes p (2*p*(symDim n p + n)) g := by
  obtain ⟨_,hz,hs⟩ := spanning (M := M) hn p
  exact general_of_spans hn hp ho hz hs
end Wave3.Waring
