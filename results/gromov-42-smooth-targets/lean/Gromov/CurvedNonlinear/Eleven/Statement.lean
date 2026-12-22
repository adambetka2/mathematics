module

public import Gromov.CurvedNonlinear.CasesResult
public import Gromov.CurvedNonlinear.Next42.Statement
public import Gromov.CurvedNonlinear.MovingM2R3
public import Gromov.CurvedNonlinear.Persist1056
public import Gromov.Curved.Dilation.Criterion
public import Gromov.Curved.Torsion.Net

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Gromov.Curved.Conormal.Ambient Gromov.Curved.Conormal.Mixed
  Gromov.Curved.Conormal.Quadratic

namespace Gromov.CurvedNonlinear.Eleven

def loss5BoundaryN (r : ℕ) : ℕ := 2 * r + 9

def loss5BoundaryQ (r : ℕ) : ℕ := slots (loss5BoundaryN r) + r

def InLoss5Region (n q : ℕ) : Prop :=
  11 ≤ n ∧ slots n < q ∧ n ≤ 2 * (q - slots n) + 9

def TargetLoss4Fails11_67 : Prop :=
  ¬ (11 + 2 * slots 11 ≤ 2 * (67 + 2) + 4) ∧
  (11 + 2 * slots 11 = (2 * (67 + 2) + 4) + 1)

def TargetLoss5Holds11_67 : Prop :=
  11 + 2 * slots 11 ≤ 2 * (67 + 2) + 5 ∧
  11 < 3 * (67 - slots 11 + 3)

def TargetNullity11_67 : Prop :=
  ∀ {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol 11 67 →+* K} {ξ : Fin 11 → K} {A : Adapter p ν}
    {b c : Adapter.Sym 11 K} {t : SymSlot 11},
    Adapter.Pairing A.mat ξ b c t → Adapter.contract ξ c = 0 →
    Adapter.FixedBudget 11 A.mat ξ → ξ ≠ 0 →
    Coisotropic.nullity (A.B ξ) = 2

def TargetSplit11_67 : Prop :=
  ¬Curved.Case42 11 67 →
    Coisotropic.Persistent 11 67 ∨
    ∃ P : Ideal (Pol 11 67), P.IsPrime ∧ I 11 67 ≤ P ∧ ¬Ambient.Tests P ∧ ¬Ambient.Invariant P

abbrev At21 := Fin 3 × H × H

abbrev State21 (R : Type) := At21 → R

def step21 {R : Type} [CommRing R] (B T : Block R) (h : H) (v : State21 R) : State21 R
  | (0, i, j) =>
      axial B i * v (0, h, j) + (T i (nxt h) * v (1, j, prv h) - T i (prv h) * v (1, j, nxt h)) +
      axial B j * v (0, i, h) + (T j (nxt h) * v (1, i, prv h) - T j (prv h) * v (1, i, nxt h))
  | (1, i, j) =>
      axial B i * v (1, h, j) + (T i (nxt h) * v (2, prv h, j) - T i (prv h) * v (2, nxt h, j)) +
      (B (nxt h) j * v (1, i, prv h) - B (prv h) j * v (1, i, nxt h))
  | (2, i, j) =>
      (B (nxt h) i * v (2, prv h, j) - B (prv h) i * v (2, nxt h, j)) +
      (B (nxt h) j * v (2, i, prv h) - B (prv h) j * v (2, i, nxt h))

def Lbar21 {R : Type} [CommRing R] (B T : Block R) (v : State21 R) : State21 R
  | (0, i, j) => -(∑ l : H, T i l * v (0, l, j)) - (∑ l : H, T j l * v (0, i, l))
  | (1, i, j) => -(∑ l : H, T i l * v (1, l, j)) - (∑ m : H, B m j * v (0, i, m))
  | (2, i, j) => -(∑ m : H, B m i * v (1, m, j)) - (∑ m : H, B m j * v (1, m, i))

def op21 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (v : State21 R) : State21 R :=
  match op with
  | ⟨0, _⟩ => step21 B T 0 v
  | ⟨1, _⟩ => step21 B T 1 v
  | ⟨2, _⟩ => step21 B T 2 v
  | ⟨3, _⟩ => Lbar21 B T v

def see21 {R : Type} [CommRing R] (v : State21 R) : R :=
  v (1, 0, 0) + v (1, 1, 1) + v (1, 2, 2)

def Hidden21L {R : Type} [CommRing R] (B T : Block R) (v : State21 R) : Prop :=
  (∀ i j : H, v (0, i, j) = v (0, j, i)) ∧
  (∀ i j : H, v (2, i, j) = v (2, j, i)) ∧
  see21 v = 0 ∧
  (∀ a : Fin 4, see21 (op21 B T a v) = 0) ∧
  (∀ a b : Fin 4, see21 (op21 B T a (op21 B T b v)) = 0) ∧
  (∀ a b c : Fin 4, see21 (op21 B T a (op21 B T b (op21 B T c v))) = 0) ∧
  (∀ a b c d : Fin 4, see21 (op21 B T a (op21 B T b (op21 B T c (op21 B T d v)))) = 0)

def TargetNoDisplacementLoss5 : Prop :=
  ∀ {n q : ℕ} {P : Ideal (Pol n q)},
    InLoss5Region n q →
    P.IsPrime → I n q ≤ P → ¬Ambient.Tests P → ¬Ambient.Invariant P → False

def TargetNoDisplacement11_67 : Prop :=
  ∀ {P : Ideal (Pol 11 67)},
    P.IsPrime → I 11 67 ≤ P → ¬Ambient.Tests P → ¬Ambient.Invariant P → False

def TargetPersistentOnly11_67 : Prop :=
  ¬Curved.Case42 11 67 → Coisotropic.Persistent 11 67

def TargetNotDilationLift11_67 : Prop :=
  ¬Curved.Case42 11 67 → ¬Dilation.Lift 11 67

def TargetPersistentOnlyLoss5 : Prop :=
  ∀ n q : ℕ, InLoss5Region n q → ¬Curved.Case42 n q → Coisotropic.Persistent n q

def TargetPersistentOnlyLoss5Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ¬Curved.Case42 (loss5BoundaryN r) (loss5BoundaryQ r) →
    Coisotropic.Persistent (loss5BoundaryN r) (loss5BoundaryQ r)

def TargetCase42OfDilationLift11_67 : Prop :=
  Dilation.Lift 11 67 → Curved.Case42 11 67

def TargetNonlinearOfDilationLift11_67 : Prop :=
  Dilation.Lift 11 67 → NonlinearCase42 11 67

structure ResidualPoint5 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d) : Prop where
  fixed : Stable (horizontal q) (RingHom.ker p)
  free : mobile (RingHom.ker p)
  normalized : ∃ i, ξ i = 1
  test : Ambient.Graded.ann n q ≤ RingHom.ker (MvPolynomial.eval₂Hom p ξ)
  budget : Slice.Freedom p ξ (n - 1)
  room : Many.Room A.mat ξ (B.vec false) (B.vec true) (B.tag false) 5

def TorsionWedgeCompat {K : Type} [CommRing K] (Ω : Form K) (z : SymbolPair.Value K) : Prop :=
  ∃ c e : Quadratic.I → K, ∀ i j : Quadratic.I,
    Ω i j = z (i, false) * c j - z (j, false) * c i + z (i, true) * e j - z (j, true) * e i

def TargetNoRankLe2Residual5 : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → ¬PersistentTenFiftySix.RankLe2 B.omegaForm

def TargetNoScalarSL2Residual5 : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → ¬SymbolPairClass.ScalarSL2Orbit B.omegaForm

def TargetCompatibleJetPlanar4 : Prop :=
  ∃ (Ω : Form ℚ) (z : SymbolPair.Value ℚ),
    Quadratic.skew Ω ∧ SymbolPairClass.Planar4 Ω ∧ Torsion.Degenerate Ω ∧
    BranchPCert.DimKerGe4 Ω ∧ z ≠ 0 ∧ SymbolPair.Hidden Ω z ∧ TorsionWedgeCompat Ω z

def TargetCompatibleJetB4c : Prop :=
  ∃ (Ω : Form ℚ) (z : SymbolPair.Value ℚ),
    Quadratic.skew Ω ∧ SymbolPairClass.IsotropicRoot Ω ∧ Torsion.Degenerate Ω ∧
    BranchPCert.DimKerGe4 Ω ∧ z ≠ 0 ∧ SymbolPair.Hidden Ω z ∧ TorsionWedgeCompat Ω z

def TargetMoving15DimObstructionI3 : Prop :=
  ∃ (B T : Block ℚ) (v : Mixed.State ℚ),
    (∀ i : H, axial B i = 0) ∧ MovingM2R3.det3 B ≠ 0 ∧
    Coupled.traceless T ∧ T ≠ 0 ∧ v ≠ 0 ∧
    Next42.Hidden4 B T v ∧ MovingM2R3.R3Symm B T v

end Gromov.CurvedNonlinear.Eleven
end
