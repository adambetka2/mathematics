module

public import gromov.curved_nonlinear.eleven.persist_block
public import gromov.curved_nonlinear.eleven.moving_m2

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Wave3.SmoothTargets

open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Ambient Quadratic Eleven

/-- Smooth pseudo-Riemannian target, with one finite-order infinitesimal inverse rule
on a strong-open dense set for each target metric. -/
def SmoothTarget : Prop := Curved.Case42 11 67

/-- The outstanding sufficient condition in the shortlist. -/
def Exclusion : Prop := ¬ Coisotropic.Persistent 11 67

/-- A saving of one condition in holding the projective characteristic fixed. -/
structure Saving {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    : Prop extends ResidualPoint5 B where
  saving : Slice.Freedom p ξ (n - 2)

/-- A field-valued point stationary along the fibre over the underlying jet point. -/
def Rigid {n q : ℕ} {K : Type} [Field K] [CharZero K]
    (p : Pol n q →+* K) (ξ : Fin n → K) : Prop :=
  ∀ δ : Derivation ℚ K K, (∀ f, δ (p f) = 0) → ∀ i, δ (ξ i) = 0

def Rigidity : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → Rigid p ξ

end Wave3.SmoothTargets
end
