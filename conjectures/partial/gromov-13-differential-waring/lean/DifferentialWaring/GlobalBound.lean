module

public import DifferentialWaring.Proof
public import MinimumWidth.Powers.Classification

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Waring

open HigherOrderPDE Gromov.Targets Wave3.Global
open scoped ContDiff Manifold

variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
local notation "I" => 𝓘(ℝ,R n)

theorem weighted_power (hp : 3 ≤ p) (ho : Odd p) {z a : M → ℝ}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    Decomposes p (p+2) (fun w : TM I M => a w.1 * d I z w ^ p) := by
  obtain ⟨H,hh,he⟩ := (Width.Powers.analytic_minimal hp ho).smooth
  simpa only [one_pow,one_mul] using transfer (p := p) hz ha 1 H
    (fun _ => hh.contDiffAt) (fun x v => he (z x) (a x) v.1 v.2)

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [SecondCountableTopology M]

theorem global_bound (hn : 0 < n) (hp : 3 ≤ p) (ho : Odd p) :
    CompactBound (n := n) p M := by
  intro g hg
  obtain ⟨z,hz,hs⟩ := spanning (M := M) hn p
  obtain ⟨c,hc,he⟩ := coefficients hn (by omega : 2 ≤ p) hz hs hg
  exact assemble (a := fun i w => c i w.1 * d I (z i) w ^ p)
    (fun i => weighted_power hp ho (hz i) (hc i)) he

end Wave3.Waring
end
