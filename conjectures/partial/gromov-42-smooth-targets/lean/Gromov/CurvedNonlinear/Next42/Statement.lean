module

public import Gromov.CurvedNonlinear.CasesResult
public import Gromov.Curved.Dilation.Criterion
public import Gromov.Curved.Mixed.Action

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear

namespace Gromov.CurvedNonlinear.Next42

def loss4BoundaryN (r : ℕ) : ℕ := 2 * r + 8

def loss4BoundaryQ (r : ℕ) : ℕ := slots (loss4BoundaryN r) + r

def InLoss4Region (n q : ℕ) : Prop :=
  10 ≤ n ∧ slots n < q ∧ n ≤ 2 * (q - slots n) + 8

def InReorder4r4Region (n q : ℕ) : Prop :=
  10 ≤ n ∧ slots n + 2 ≤ q ∧ n ≤ 4 * (q - slots n) + 4 ∧ n < 3 * (q - slots n + 3)

def InReorder4r4Loss6Region (n q : ℕ) : Prop :=
  InReorder4r4Region n q ∧ n ≤ 2 * (q - slots n) + 10

def Remaining42Condition (n q : ℕ) : Prop :=
  11 ≤ n ∧ slots n < q ∧
  ¬(n ≤ 3 * (q - slots n) + 5) ∧
  ¬(n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)) ∧
  ¬InLoss4Region n q ∧
  ¬InReorder4r4Loss6Region n q

def CostKernelDimBound : Prop :=
  ∀ {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Ambient.Pol n q →+* K} {ξ : Fin n → K} {A : Ambient.Adapter p ν},
    slots n < q → n < 3 * (q - slots n + 3) →
    Ambient.Adapter.FixedBudget n A.mat ξ → ξ ≠ 0 →
    Coisotropic.nullity (A.B ξ) ≤ 2

def Hidden4 {R : Type} [CommRing R] (B T : Mixed.Block R) (v : Mixed.State R) : Prop :=
  Mixed.Hidden B T v ∧
  ∀ h k l m : Mixed.H,
    Mixed.see (Mixed.step B T h (Mixed.step B T k (Mixed.step B T l (Mixed.step B T m v)))) = 0

def TargetCase42_12_80 : Prop :=
  Curved.Case42 12 80

def TargetNonlinearCase42_12_80 : Prop :=
  NonlinearCase42 12 80

def TargetLoss4Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r → Curved.Case42 (loss4BoundaryN r) (loss4BoundaryQ r)

def TargetNonlinearLoss4Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r → NonlinearCase42 (loss4BoundaryN r) (loss4BoundaryQ r)

def TargetLoss4Region : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → Curved.Case42 n q

def TargetNonlinearLoss4Region : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → NonlinearCase42 n q

def TargetNoPersistentLoss4 : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → ¬Coisotropic.Persistent n q

def TargetDilationLiftLoss4 : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → Dilation.Lift n q

def TargetNoPersistentReorder4r4 : Prop :=
  ∀ n q : ℕ, InReorder4r4Region n q → ¬Coisotropic.Persistent n q

def TargetDilationLiftReorder4r4 : Prop :=
  ∀ n q : ℕ, InReorder4r4Region n q → Dilation.Lift n q

def TargetCase42_16_139 : Prop :=
  Curved.Case42 16 139

def TargetNonlinearCase42_16_139 : Prop :=
  NonlinearCase42 16 139

def TargetCase42_4r4Loss6 : Prop :=
  ∀ n q : ℕ, InReorder4r4Loss6Region n q → Curved.Case42 n q

def TargetNonlinearCase42_4r4Loss6 : Prop :=
  ∀ n q : ℕ, InReorder4r4Loss6Region n q → NonlinearCase42 n q

def TargetReduced42Next : Prop :=
  Curved.Conjecture42 ↔ ∀ n q : ℕ, Remaining42Condition n q → Curved.Case42 n q

end Gromov.CurvedNonlinear.Next42
end
