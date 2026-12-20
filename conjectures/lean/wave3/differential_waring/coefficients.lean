module
public import wave3.differential_waring.atom
public import wave3.differential_waring.glue
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

variable [T2Space M] [SecondCountableTopology M]

/-- Every spanning family works, independently of how it was obtained. -/
theorem coefficients (_hn : 0 < n) (hp : 2 ≤ p) {z : Fin m → M → ℝ}
    (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i)) (hs : Spans (n := n) p z)
    {g : TM I M → ℝ} (hg : Tensor I p g) :
    ∃ c : Fin m → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (c i)) ∧
      ∀ w, (∑ i, c i w.1 * d I (z i) w ^ p) = g w := by
  refine glue_coeff hp (fun f hf => ?_) hg
  exact glue_local (g := fun w => d I f w ^ p) (local_atom hz hs f hf)
end Wave3.Waring
