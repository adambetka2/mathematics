module

public import RepresentationTopology.Statement
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set

namespace Wave3.Representations

open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
variable {n p q d : ℕ} {I : Type} [Fintype I]

def capacity (n p : ℕ) (reg : Bool) : ℕ := if reg then 2 * symDim n p else symDim n p

def FixedFibres : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → ∀ (σ : Slots n p) (reg : Bool) (d q : ℕ),
    (d+3) * capacity n p reg ≤ q →
    ∀ K : Set (R d), IsCompact K →
    ∀ (f : C(↥K, ↥(Fibre σ (Fin q) reg))) (b : ↥(Fibre σ (Fin q) reg)),
      f.Homotopic (ContinuousMap.const ↥K b)

end Wave3.Representations
end
