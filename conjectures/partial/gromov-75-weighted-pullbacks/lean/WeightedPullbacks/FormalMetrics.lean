module

public import WeightedPullbacks.Submersion
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev MetricJet (n : ℕ) := SymSlotP n 2 → Scalar n ℝ

def atOrigin (g : MetricJet n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g (slotOf i j) 0

def UniversalFormal (n : ℕ) (c : Assignment a d) : Prop :=
  ∀ g : MetricJet n, (atOrigin g).PosDef →
    ∃ (w : Maps n a) (z : Maps n d), (∀ i, 0 < w i 0) ∧ rows c (squaredJet w) z = g

def FormalThreshold : Prop :=
  ∀ (n a d : ℕ), 0 < n → ∀ c : Assignment a d, Used c →
    (UniversalFormal n c ↔ symDim n 2 ≤ a+d) ∧
    (symDim n 2 ≤ a+d → ∀ g : MetricJet n, (atOrigin g).PosDef →
      ∀ (O : Set (Space n)), IsOpen O → ∀ (p x : O) (k : ℕ),
      (fun i => g i.1 (coord i.2)) ∈ Squared c p x k)

end Wave3.Pullbacks.Frame
end
