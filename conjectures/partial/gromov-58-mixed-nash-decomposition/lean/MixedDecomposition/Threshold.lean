module

public import MixedDecomposition.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

def Admits (n a b : ℕ) (positive : Prop) : Prop :=
  ∃ (O : Set (Space n)) (_ : IsOpen O) (p : O)
    (w : Fin a → O → ℝ) (z : Fin (a + b) → O → ℝ),
    (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
    (positive → ∀ i x, 0 < w i x) ∧ Inverse p (assign a b) w z

def DifferentialThreshold : Prop :=
  ∀ n a b : ℕ, 0 < n → ∀ positive : Prop,
    Admits n a b positive ↔ symDim n 2 < 2 * a + b

end Wave3.Mixed.Adjoint
end
