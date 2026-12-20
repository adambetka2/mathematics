module

public import gromov.curved_nonlinear.cases_result
public import gromov.curved.dilation.criterion
public import gromov.curved.mixed.action

@[expose] public section

/-! # Exact Target Propositions for `Gromov.CurvedNonlinear.Next42`

Pure definitions and target statements pushing Gromov Item 42 past the existing
dimension ranges (`Reorder.range42` and `10 → 56`), preserving every quantifier
of `Gromov.Curved.Case42` and `Gromov.CurvedNonlinear.NonlinearCase42`:

1. **Loss-4 boundary & region** (`12 → 80`, the full boundary `n = 2r + 8, q = slots n + r`
   for every `r ≥ 1`, and all `10 ≤ n`, `slots n < q`, `n ≤ 2(q - slots n) + 8`):
   - Recalculation of allowed symbol kernel dimensions (`nullity ≤ 2`, hence `= 2`) from
     `Coisotropic.cost`;
   - Unconditional persistence exclusion (`¬Coisotropic.Persistent n q`) and flat-multiplier
     lifting (`Dilation.Lift n q`);
   - Unconditional `Gromov.Curved.Case42 n q` and `NonlinearCase42 n q` (arbitrary smooth
     nondegenerate ambient metrics of any signature, single finite-order rule on a strong
     Whitney-open dense family of smooth maps).
2. **Beyond the loss-4 boundary (`n ≤ 4r + 4, n < 3(r + 3)`)**:
   - Independent pure third-order `Reorder` exclusion of persistence (`¬Persistent`) and
     `Dilation.Lift` on `n ≤ 4(q - slots n) + 4, n < 3(q - slots n + 3), q ≥ slots n + 2`
     (covering `12 → 80`, `16 → 139`, and `20 → 214`);
   - Depth-4 `Mixed.Hidden` extension (`Hidden4`) and unconditional `Case42` + `NonlinearCase42`
     for `InReorder4r4Loss6Region` (in particular closing `16 → 139`).
3. **Exact remaining frontier** (`Remaining42Condition`), explicitly keeping `11 → 67`
   (where the loss-4 moving estimate misses by one) in the unresolved set.

This file contains only definitions and target propositions; no main theorems are proved here.
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear

namespace Gromov.CurvedNonlinear.Next42

/-! ### 1. Dimension predicates for the loss-4 boundary and beyond -/

/-- Source dimension `n = 2r + 8` on the loss-four boundary (`r ≥ 1`). -/
def loss4BoundaryN (r : ℕ) : ℕ := 2 * r + 8

/-- Target dimension `q = n(n + 1)/2 + r` on the loss-four boundary (`r ≥ 1`). -/
def loss4BoundaryQ (r : ℕ) : ℕ := slots (loss4BoundaryN r) + r

/-- Full loss-four dimension region: `10 ≤ n`, `slots n < q`, and `n ≤ 2(q - slots n) + 8`. -/
def InLoss4Region (n q : ℕ) : Prop :=
  10 ≤ n ∧ slots n < q ∧ n ≤ 2 * (q - slots n) + 8

/-- Nullity-two `Reorder` persistence boundary (`r = q - slots n ≥ 2`, `n ≤ 4r + 4`,
`n < 3(r + 3)`), covering `12 → 80`, `16 → 139`, and `20 → 214`. -/
def InReorder4r4Region (n q : ℕ) : Prop :=
  10 ≤ n ∧ slots n + 2 ≤ q ∧ n ≤ 4 * (q - slots n) + 4 ∧ n < 3 * (q - slots n + 3)

/-- `Reorder` `n ≤ 4r + 4` region with residual obstruction budget `loss = n - 2(r + 2) ≤ 6`
(i.e. `n ≤ 2r + 10`), covering `12 → 80` and `16 → 139`. -/
def InReorder4r4Loss6Region (n q : ℕ) : Prop :=
  InReorder4r4Region n q ∧ n ≤ 2 * (q - slots n) + 10

/-- Exact shrunken open frontier predicate after closing `Reorder.range42`, `InLoss4Region`,
and `InReorder4r4Loss6Region`. Notice `11 → 67` (`r = 1, n = 11`) remains strictly inside
`Remaining42Condition`. -/
def Remaining42Condition (n q : ℕ) : Prop :=
  11 ≤ n ∧ slots n < q ∧
  ¬(n ≤ 3 * (q - slots n) + 5) ∧
  ¬(n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)) ∧
  ¬InLoss4Region n q ∧
  ¬InReorder4r4Loss6Region n q

/-! ### 2. Symbol kernel dimension bound from the cost inequality -/

/-- Whenever `slots n < q` and `n < 3 * (q - slots n + 3)` (which holds across the entire
loss-four region since `2r + 8 < 3(r + 3)`), the coisotropic cost inequality forces the
symbol kernel dimension `nullity (A.B ξ)` to be at most `2` (and hence exactly `2` at any
multiple-root pairing). -/
def CostKernelDimBound : Prop :=
  ∀ {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Ambient.Pol n q →+* K} {ξ : Fin n → K} {A : Ambient.Adapter p ν},
    slots n < q → n < 3 * (q - slots n + 3) →
    Ambient.Adapter.FixedBudget n A.mat ξ → ξ ≠ 0 →
    Coisotropic.nullity (A.B ξ) ≤ 2

/-! ### 3. Depth-4 extension of `Mixed.Hidden` -/

/-- Depth-4 extension of `Mixed.Hidden`: requires `see (step^m v) = 0` for all word lengths
`m ≤ 4` (still satisfied unconditionally by any `Mixed.Witness` via `Mixed.stable`). -/
def Hidden4 {R : Type} [CommRing R] (B T : Mixed.Block R) (v : Mixed.State R) : Prop :=
  Mixed.Hidden B T v ∧
  ∀ h k l m : Mixed.H,
    Mixed.see (Mixed.step B T h (Mixed.step B T k (Mixed.step B T l (Mixed.step B T m v)))) = 0

/-! ### 4. Main target propositions preserving original `Case42` and `NonlinearCase42` quantifiers -/

/-- Target 1a: Gromov 42 at `12 → 80`. -/
def TargetCase42_12_80 : Prop :=
  Curved.Case42 12 80

/-- Target 1b: Curved smooth local openness and parametric lifting at `12 → 80`. -/
def TargetNonlinearCase42_12_80 : Prop :=
  NonlinearCase42 12 80

/-- Target 1c: Full loss-four boundary `n = 2r + 8`, `q = slots n + r`, `r ≥ 1`. -/
def TargetLoss4Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r → Curved.Case42 (loss4BoundaryN r) (loss4BoundaryQ r)

/-- Target 1d: Nonlinear curved openness and lifting across the whole loss-four boundary. -/
def TargetNonlinearLoss4Boundary : Prop :=
  ∀ r : ℕ, 1 ≤ r → NonlinearCase42 (loss4BoundaryN r) (loss4BoundaryQ r)

/-- Target 1e: Full loss-four region `10 ≤ n, slots n < q, n ≤ 2(q - slots n) + 8`. -/
def TargetLoss4Region : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → Curved.Case42 n q

/-- Target 1f: Nonlinear curved openness and lifting on the full loss-four region. -/
def TargetNonlinearLoss4Region : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → NonlinearCase42 n q

/-- Target 1g: Persistence exclusion across the full loss-four region. -/
def TargetNoPersistentLoss4 : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → ¬Coisotropic.Persistent n q

/-- Target 1h: Flat-multiplier lift across the full loss-four region. -/
def TargetDilationLiftLoss4 : Prop :=
  ∀ n q : ℕ, InLoss4Region n q → Dilation.Lift n q

/-- Target 2a: Independent `Reorder` persistence exclusion on `n ≤ 4r + 4, n < 3(r + 3), r ≥ 2`
(covering `12 → 80`, `16 → 139`, and `20 → 214`). -/
def TargetNoPersistentReorder4r4 : Prop :=
  ∀ n q : ℕ, InReorder4r4Region n q → ¬Coisotropic.Persistent n q

/-- Target 2b: Flat-multiplier lift on `n ≤ 4r + 4, n < 3(r + 3), r ≥ 2`. -/
def TargetDilationLiftReorder4r4 : Prop :=
  ∀ n q : ℕ, InReorder4r4Region n q → Dilation.Lift n q

/-- Target 2c: Gromov 42 at `16 → 139` (beyond `Reorder.range42` and beyond the loss-4 boundary). -/
def TargetCase42_16_139 : Prop :=
  Curved.Case42 16 139

/-- Target 2d: Nonlinear curved openness and lifting at `16 → 139`. -/
def TargetNonlinearCase42_16_139 : Prop :=
  NonlinearCase42 16 139

/-- Target 2e: Gromov 42 on `InReorder4r4Loss6Region` (unifying `12 → 80` and `16 → 139`). -/
def TargetCase42_4r4Loss6 : Prop :=
  ∀ n q : ℕ, InReorder4r4Loss6Region n q → Curved.Case42 n q

/-- Target 2f: Nonlinear curved openness and lifting on `InReorder4r4Loss6Region`. -/
def TargetNonlinearCase42_4r4Loss6 : Prop :=
  ∀ n q : ℕ, InReorder4r4Loss6Region n q → NonlinearCase42 n q

/-- Target 3: Updated reduction of `Conjecture42` to `Remaining42Condition`. -/
def TargetReduced42Next : Prop :=
  Curved.Conjecture42 ↔ ∀ n q : ℕ, Remaining42Condition n q → Curved.Case42 n q

end Gromov.CurvedNonlinear.Next42
end
