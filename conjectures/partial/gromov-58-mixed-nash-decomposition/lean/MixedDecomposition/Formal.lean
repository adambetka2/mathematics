module

public import MixedDecomposition.Threshold
public import WeightedPullbacks.MetricThreshold

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Frame

theorem used (a b : ℕ) : Used (assign a b) := by
  intro i
  exact ⟨Fin.castAdd b i, by simp [assign]⟩

theorem formal_metrics (hn : 0 < n) :
    (UniversalFormal n (assign a b) ↔ symDim n 2 ≤ 2*a+b) ∧
    (symDim n 2 ≤ 2*a+b → ∀ g : MetricJet n, (atOrigin g).PosDef →
      ∀ (O : Set (Space n)), IsOpen O → ∀ (p x : O) (k : ℕ),
      (fun i => g i.1 (coord i.2)) ∈ Squared (assign a b) p x k) := by
  simpa only [two_mul, add_assoc] using all_orders n a (a+b) hn (assign a b) (used a b)

theorem mixed_interior (hn : 0 < n) {O : Set (Space n)} (hO : IsOpen O)
    (p x : O) (hk : (2*a+b+1)*n*2 < k) :
    ((interior (Squared (assign a b) p x k)).Nonempty ↔ symDim n 2 ≤ 2*a+b) ∧
    ((interior (Signed (assign a b) p x k)).Nonempty ↔ symDim n 2 ≤ 2*a+b) ∧
    ((interior (Set.range (observe (assign a b) n k))).Nonempty ↔ symDim n 2 ≤ 2*a+b) := by
  rw [two_mul, add_assoc a a b] at hk ⊢
  exact (jet_interior n a (a+b) hn (assign a b) (used a b) O hO p x k).2 hk

end Wave3.Mixed.Adjoint
end
