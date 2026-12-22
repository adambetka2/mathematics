module

public import Gromov.CurvedNonlinear.Eleven.PersistBlock
public import Gromov.CurvedNonlinear.Eleven.MovingM2

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Wave3.SmoothTargets

open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Ambient Quadratic Eleven

def SmoothTarget : Prop := Curved.Case42 11 67

def Exclusion : Prop := ¬ Coisotropic.Persistent 11 67

structure Saving {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    : Prop extends ResidualPoint5 B where
  saving : Slice.Freedom p ξ (n - 2)

def Rigid {n q : ℕ} {K : Type} [Field K] [CharZero K]
    (p : Pol n q →+* K) (ξ : Fin n → K) : Prop :=
  ∀ δ : Derivation ℚ K K, (∀ f, δ (p f) = 0) → ∀ i, δ (ξ i) = 0

def Rigidity : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → Rigid p ξ

end Wave3.SmoothTargets
end
