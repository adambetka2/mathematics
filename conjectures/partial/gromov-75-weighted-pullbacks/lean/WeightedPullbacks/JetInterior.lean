module

public import WeightedPullbacks.Smooth

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def Used (c : Assignment a d) : Prop := ∀ i, ∃ r, c r = some i

def Squared (c : Assignment a d) {O : Set (Space n)} (p x : O) (k : ℕ) :=
  Set.range (fun u : Fields p a × Fields p d =>
    actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val)

def Signed (c : Assignment a d) {O : Set (Space n)} (p x : O) (k : ℕ) :=
  Set.range (fun u : Fields p a × Fields p d => actual c p x k u.1.val u.2.val)

def JetInterior : Prop :=
  ∀ (n a d : ℕ), 0 < n → ∀ c : Assignment a d, Used c →
  ∀ O : Set (Space n), IsOpen O → ∀ (p x : O) (k : ℕ),
    (symDim n 2 ≤ a + d → (interior (Squared c p x k)).Nonempty) ∧
    ((a+d+1)*n*2 < k →
      ((interior (Squared c p x k)).Nonempty ↔ symDim n 2 ≤ a+d) ∧
      ((interior (Signed c p x k)).Nonempty ↔ symDim n 2 ≤ a+d) ∧
      ((interior (Set.range (observe c n k))).Nonempty ↔ symDim n 2 ≤ a+d))

end Wave3.Pullbacks.Frame
end
