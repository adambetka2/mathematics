module

public import gromov.curved_nonlinear.cases_result
public import gromov.curved_nonlinear.next42.statement
public import gromov.curved_nonlinear.moving_m2_r3
public import gromov.curved_nonlinear.persist_10_56
public import gromov.curved.dilation.criterion
public import gromov.curved.torsion.net

@[expose] public section

/-! # Exact Target Propositions for `Gromov.CurvedNonlinear.Eleven` (`11 → 67`)

Pure definitions and target statements for the geometric obstruction at `11 → 67`
(`n = 11, q = 67, slots 11 = 66, r = q - slots 11 = 1`), keeping the original
`Gromov.Curved.Case42 11 67` and `Gromov.CurvedNonlinear.NonlinearCase42 11 67`
completely unchanged (arbitrary smooth nondegenerate ambient target metric of any
signature, common finite jet order on a strong Whitney-open dense family):

1. **Exact arithmetic & kernel-dimension accounting at `11 → 67`**:
   - The `loss = 4` inequality `n + 2 * slots n ≤ 2 * (q + 2) + 4` fails by exact `1`
     (`143 > 142`);
   - The `loss = 5` inequality `n + 2 * slots n ≤ 2 * (q + 2) + 5` holds (`143 ≤ 143`);
   - `Coisotropic.cost` still forces `Coisotropic.nullity (A.B ξ) = 2` since `11 < 3 * (1 + 3)`.
2. **Exact split into persistence and moving failure** (`TargetSplit11_67`), and
   **unconditional exclusion of the entire moving branch** at `11 → 67` and across the
   full `loss = 5` region `InLoss5Region` (`11 ≤ n, slots n < q, n ≤ 2(q - slots n) + 9`,
   covering `11 → 67` and `13 → 93`):
   - `TargetNoDisplacement11_67` / `TargetNoDisplacementLoss5`;
   - `TargetPersistentOnly11_67 : ¬Case42 11 67 → Coisotropic.Persistent 11 67`;
   - `TargetNotDilationLift11_67 : ¬Case42 11 67 → ¬Dilation.Lift 11 67`;
   - `TargetCase42OfDilationLift11_67` and `TargetNonlinearOfDilationLift11_67`.
3. **New 4-operator 21-dimensional stationary system `Hidden21L`** on
   `(a ⊗ a, a ⊗ g, g ⊗ g)` closed under `{D₀, D₁, D₂, L̄}` (the ratio-killing operator
   `L̄` from `MovingM1`), overcoming the 15-dimensional `Mixed.Hidden + R3Symm` obstruction
   at `I₃` and `B₄ₐ`.
4. **Persistence analysis at `11 → 67` (`ResidualPoint5`, `extra = 4`) & concrete compatible
   algebraic jets defeating specific rank tests**:
   - Exclusions of codimension `≥ 5` strata (`RankLe2`, `ScalarSL2Orbit`) on `ResidualPoint5`;
   - Explicit rational compatible jets `(Ω, z, c, e)` in the codimension-4 strata `Planar4`
     and `Branch P` (`IsotropicRoot ∧ Degenerate ∧ DimKerGe4`) satisfying both
     `SymbolPair.Hidden Ω z` and the exact `Torsion.Square` wedge-rank factorization;
   - Explicit rational counterexample `(I₃, E₀₁, (-E₀₁, I₃))` defeating the 15-dimensional
     `Hidden4 ∧ R3Symm` test at symmetric rank 3.

This file contains only definitions and target propositions; no main theorems are proved here.
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Gromov.Curved.Conormal.Ambient Gromov.Curved.Conormal.Mixed
  Gromov.Curved.Conormal.Quadratic

namespace Gromov.CurvedNonlinear.Eleven

/-! ### 1. Dimension predicates for the loss-5 boundary and `11 → 67` -/

/-- Source dimension `n = 2r + 9` on the loss-five boundary (`r ≥ 1`). -/
def loss5BoundaryN (r : ℕ) : ℕ := 2 * r + 9

/-- Target dimension `q = n(n + 1)/2 + r` on the loss-five boundary (`r ≥ 1`). -/
def loss5BoundaryQ (r : ℕ) : ℕ := slots (loss5BoundaryN r) + r

/-- Full loss-five dimension region: `11 ≤ n`, `slots n < q`, and `n ≤ 2(q - slots n) + 9`.
Contains `11 → 67` (`r = 1`), `13 → 93` (`r = 2`), and the entire boundary `n = 2r + 9`. -/
def InLoss5Region (n q : ℕ) : Prop :=
  11 ≤ n ∧ slots n < q ∧ n ≤ 2 * (q - slots n) + 9

/-! ### 2. Exact failed inequality (`loss = 4`) vs holding inequality (`loss = 5`) and split -/

/-- At `11 → 67` (`r = 1`), the `loss = 4` room inequality misses by exact `1` (`143 > 142`). -/
def TargetLoss4Fails11_67 : Prop :=
  ¬ (11 + 2 * slots 11 ≤ 2 * (67 + 2) + 4) ∧
  (11 + 2 * slots 11 = (2 * (67 + 2) + 4) + 1)

/-- At `11 → 67`, the `loss = 5` room inequality holds with equality (`143 ≤ 143`) and
`Coisotropic.cost` still forbids 3-dimensional kernels (`11 < 3 * (67 - slots 11 + 3)`). -/
def TargetLoss5Holds11_67 : Prop :=
  11 + 2 * slots 11 ≤ 2 * (67 + 2) + 5 ∧
  11 < 3 * (67 - slots 11 + 3)

/-- At `11 → 67`, every multiple-root symbol pairing under `FixedBudget` still has exact
kernel nullity `2`. -/
def TargetNullity11_67 : Prop :=
  ∀ {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol 11 67 →+* K} {ξ : Fin 11 → K} {A : Adapter p ν}
    {b c : Adapter.Sym 11 K} {t : SymSlot 11},
    Adapter.Pairing A.mat ξ b c t → Adapter.contract ξ c = 0 →
    Adapter.FixedBudget 11 A.mat ξ → ξ ≠ 0 →
    Coisotropic.nullity (A.B ξ) = 2

/-- Exact split of any hypothetical failure of `Case42 11 67` into a persistent component or
a non-invariant (moving) prime obstructing `Ambient.Tests`. -/
def TargetSplit11_67 : Prop :=
  ¬Curved.Case42 11 67 →
    Coisotropic.Persistent 11 67 ∨
    ∃ P : Ideal (Pol 11 67), P.IsPrime ∧ I 11 67 ≤ P ∧ ¬Ambient.Tests P ∧ ¬Ambient.Invariant P

/-! ### 3. New 4-operator 21-dimensional stationary system `Hidden21L` -/

/-- Index type for the 21-dimensional symmetric square `(a ⊗ a, a ⊗ g, g ⊗ g)`:
- `(0, i, j)` encodes `a_i * a_j` (symmetric in `i, j`),
- `(1, i, j)` encodes `a_i * g_j`,
- `(2, i, j)` encodes `g_i * g_j` (symmetric in `i, j`). -/
abbrev At21 := Fin 3 × H × H

/-- State vector for the 21-dimensional stationary witness. -/
abbrev State21 (R : Type) := At21 → R

/-- Action of the Hamiltonian derivation `D_h` (`h : H`) on `(a ⊗ a, a ⊗ g, g ⊗ g)`. -/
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

/-- Action of the divided ratio-killing derivation `L̄` (`L_h / φ(g_h)`) on `(a ⊗ a, a ⊗ g, g ⊗ g)`:
`L̄(a_i) = -∑_l T_{il} a_l`, `L̄(g_j) = -∑_m B_{mj} a_m`. -/
def Lbar21 {R : Type} [CommRing R] (B T : Block R) (v : State21 R) : State21 R
  | (0, i, j) => -(∑ l : H, T i l * v (0, l, j)) - (∑ l : H, T j l * v (0, i, l))
  | (1, i, j) => -(∑ l : H, T i l * v (1, l, j)) - (∑ m : H, B m j * v (0, i, m))
  | (2, i, j) => -(∑ m : H, B m i * v (1, m, j)) - (∑ m : H, B m j * v (1, m, i))

/-- Unified 4-operator action (`0, 1, 2 ↦ D_h`, `3 ↦ L̄`) on `State21`. -/
def op21 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (v : State21 R) : State21 R :=
  match op with
  | ⟨0, _⟩ => step21 B T 0 v
  | ⟨1, _⟩ => step21 B T 1 v
  | ⟨2, _⟩ => step21 B T 2 v
  | ⟨3, _⟩ => Lbar21 B T v

/-- Zero-step orthogonality trace observation `a · g = ∑_i v (1, i, i)`. -/
def see21 {R : Type} [CommRing R] (v : State21 R) : R :=
  v (1, 0, 0) + v (1, 1, 1) + v (1, 2, 2)

/-- Depth-4 vanishing of `see21` under all words in `{D₀, D₁, D₂, L̄}` together with symmetry
of the `a ⊗ a` and `g ⊗ g` blocks. -/
def Hidden21L {R : Type} [CommRing R] (B T : Block R) (v : State21 R) : Prop :=
  (∀ i j : H, v (0, i, j) = v (0, j, i)) ∧
  (∀ i j : H, v (2, i, j) = v (2, j, i)) ∧
  see21 v = 0 ∧
  (∀ a : Fin 4, see21 (op21 B T a v) = 0) ∧
  (∀ a b : Fin 4, see21 (op21 B T a (op21 B T b v)) = 0) ∧
  (∀ a b c : Fin 4, see21 (op21 B T a (op21 B T b (op21 B T c v))) = 0) ∧
  (∀ a b c d : Fin 4, see21 (op21 B T a (op21 B T b (op21 B T c (op21 B T d v)))) = 0)

/-! ### 4. Main target propositions: unconditional exclusion of the moving branch at `11 → 67` -/

/-- No non-invariant (moving) prime can obstruct `Case42 n q` anywhere in `InLoss5Region`
(`11 ≤ n, slots n < q, n ≤ 2(q - slots n) + 9`, covering `11 → 67` and `13 → 93`). -/
def TargetNoDisplacementLoss5 : Prop :=
  ∀ {n q : ℕ} {P : Ideal (Pol n q)},
    InLoss5Region n q →
    P.IsPrime → I n q ≤ P → ¬Ambient.Tests P → ¬Ambient.Invariant P → False

/-- Specialization of `TargetNoDisplacementLoss5` to `11 → 67`. -/
def TargetNoDisplacement11_67 : Prop :=
  ∀ {P : Ideal (Pol 11 67)},
    P.IsPrime → I 11 67 ≤ P → ¬Ambient.Tests P → ¬Ambient.Invariant P → False

/-- Any failure of original `Case42 11 67` must be persistent (`Coisotropic.Persistent 11 67`). -/
def TargetPersistentOnly11_67 : Prop :=
  ¬Curved.Case42 11 67 → Coisotropic.Persistent 11 67

/-- Equivalently, any failure of `Case42 11 67` forces every universal curved multiplier to
vanish at flat connections (`¬Dilation.Lift 11 67`). -/
def TargetNotDilationLift11_67 : Prop :=
  ¬Curved.Case42 11 67 → ¬Dilation.Lift 11 67

/-- Any failure of `Case42 n q` across `InLoss5Region` must be persistent. -/
def TargetPersistentOnlyLoss5 : Prop :=
  ∀ n q : ℕ, InLoss5Region n q → ¬Curved.Case42 n q → Coisotropic.Persistent n q

/-- Any failure on the full loss-five boundary `n = 2r + 9, q = slots n + r (r ≥ 1)` must be
persistent. -/
def TargetPersistentOnlyLoss5Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ¬Curved.Case42 (loss5BoundaryN r) (loss5BoundaryQ r) →
    Coisotropic.Persistent (loss5BoundaryN r) (loss5BoundaryQ r)

/-- A single flat-surviving universal multiplier at `11 → 67` implies the original unrestricted
`Case42 11 67` (and `NonlinearCase42 11 67`). -/
def TargetCase42OfDilationLift11_67 : Prop :=
  Dilation.Lift 11 67 → Curved.Case42 11 67

def TargetNonlinearOfDilationLift11_67 : Prop :=
  Dilation.Lift 11 67 → NonlinearCase42 11 67

/-! ### 5. Persistence at `11 → 67` (`ResidualPoint5`) and concrete compatible jets defeating specific rank tests -/

/-- Loss-5 persistent board structure (`extra = 4`, five simultaneous skew/fourth-order
proposals), generalizing `TenFiftySix.ResidualPoint4` from `loss = 4` to `loss = 5`. -/
structure ResidualPoint5 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d) : Prop where
  fixed : Stable (horizontal q) (RingHom.ker p)
  free : mobile (RingHom.ker p)
  normalized : ∃ i, ξ i = 1
  test : Ambient.Graded.ann n q ≤ RingHom.ker (MvPolynomial.eval₂Hom p ξ)
  budget : Slice.Freedom p ξ (n - 1)
  room : Many.Room A.mat ξ (B.vec false) (B.vec true) (B.tag false) 5

/-- Exact rank-4 wedge factorization appearing in `Torsion.Square` (`rank_obstruction`):
`Ω = z_{•,0} ∧ c + z_{•,1} ∧ e`. When satisfied by a nonzero `z` with `SymbolPair.Hidden Ω z`,
the `Torsion.Square` rank obstruction cannot rule out `I² M = 0`. -/
def TorsionWedgeCompat {K : Type} [CommRing K] (Ω : Form K) (z : SymbolPair.Value K) : Prop :=
  ∃ c e : Quadratic.I → K, ∀ i j : Quadratic.I,
    Ω i j = z (i, false) * c j - z (j, false) * c i + z (i, true) * e j - z (j, true) * e i

/-- Codimension-6 `RankLe2` is still unconditionally excluded on every `ResidualPoint5` (`11 ≤ n`). -/
def TargetNoRankLe2Residual5 : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → ¬PersistentTenFiftySix.RankLe2 B.omegaForm

/-- Codimension-5 `ScalarSL2Orbit` is still unconditionally excluded on every `ResidualPoint5` (`11 ≤ n`). -/
def TargetNoScalarSL2Residual5 : Prop :=
  ∀ {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d),
    11 ≤ n → 0 < q → ResidualPoint5 B → ¬SymbolPairClass.ScalarSL2Orbit B.omegaForm

/-- Concrete rational compatible jet in the codimension-4 stratum `Planar4`: satisfies
`skew`, `Planar4`, `Torsion.Degenerate`, `DimKerGe4`, `SymbolPair.Hidden Ω z` (`z ≠ 0`),
and the exact `Torsion.Square` wedge-rank factorization `TorsionWedgeCompat Ω z`.
(Rules out pure third-order `SymbolPair` + `Torsion.Square` recovery at codimension 4;
does NOT disprove `Case42 11 67`.) -/
def TargetCompatibleJetPlanar4 : Prop :=
  ∃ (Ω : Form ℚ) (z : SymbolPair.Value ℚ),
    Quadratic.skew Ω ∧ SymbolPairClass.Planar4 Ω ∧ Torsion.Degenerate Ω ∧
    BranchPCert.DimKerGe4 Ω ∧ z ≠ 0 ∧ SymbolPair.Hidden Ω z ∧ TorsionWedgeCompat Ω z

/-- Concrete rational compatible jet in the codimension-4 `Branch P` stratum (`A = 0, B₄c`):
satisfies `skew`, `IsotropicRoot`, `Torsion.Degenerate`, `DimKerGe4`,
`SymbolPair.Hidden Ω z` (`z ≠ 0`), and `TorsionWedgeCompat Ω z`.
(Rules out pure third-order `SymbolPair` + `Torsion.Square` recovery at codimension 4;
does NOT disprove `Case42 11 67`.) -/
def TargetCompatibleJetB4c : Prop :=
  ∃ (Ω : Form ℚ) (z : SymbolPair.Value ℚ),
    Quadratic.skew Ω ∧ SymbolPairClass.IsotropicRoot Ω ∧ Torsion.Degenerate Ω ∧
    BranchPCert.DimKerGe4 Ω ∧ z ≠ 0 ∧ SymbolPair.Hidden Ω z ∧ TorsionWedgeCompat Ω z

/-- Concrete rational counterexample showing why the 15-dimensional `Hidden4 ∧ R3Symm` test from
`10 → 56` fails at symmetric rank-3 `I₃`: `(I₃, E₀₁, (-E₀₁, I₃))` satisfies both `Hidden4` and
`R3Symm` with nonzero traceless `T` and nonzero state `v`, whereas `Hidden21L` kills `I₃`. -/
def TargetMoving15DimObstructionI3 : Prop :=
  ∃ (B T : Block ℚ) (v : Mixed.State ℚ),
    (∀ i : H, axial B i = 0) ∧ MovingM2R3.det3 B ≠ 0 ∧
    Coupled.traceless T ∧ T ≠ 0 ∧ v ≠ 0 ∧
    Next42.Hidden4 B T v ∧ MovingM2R3.R3Symm B T v

end Gromov.CurvedNonlinear.Eleven
end
