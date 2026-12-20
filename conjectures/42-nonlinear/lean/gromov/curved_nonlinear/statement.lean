module

public import gromov.curved.statement
public import gromov.curved.variation
public import gromov.curved.syzygy.criterion
public import gromov.curved.coupled.four
public import gromov.curved.coupled.root
public import gromov.curved.coupled.vector
public import gromov.lifting.statement
public import gromov.localized
public import gromov.jet_rule

@[expose] public section

/-! Public definitions for curved-target smooth local openness, curved parametric
short homotopy lifting, sharpened derivative-loss & quantitative denominator-margin
inversion, and the 10 → 56 syzygy / coupled-bracket program. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.CurvedNonlinear

variable {n q : ℕ}

/-! ### 1. Curved pullback metric, remainder, local openness, and parametric lifting -/

/-- The flat Euclidean metric tensor on `R q` (Kronecker delta). -/
def euclMetric (q : ℕ) : R q → Mat q :=
  fun _ a b => if a = b then 1 else 0

/-- Second-order Taylor remainder of the curved induced metric operator `Φ_h(X) = X^* h`:
`Φ_h(X + Y) - Φ_h(X) - L_X^h Y`. -/
def curvedRemainder (h : R q → Mat q) (X Y : R n → R q) (x : R n) : Mat n :=
  Curved.induced h (X + Y) x - Curved.induced h X x - Curved.change h X Y x

/-- Pullback of an ambient symmetric 2-tensor `h` on `N` along `f : M → N`,
expressed as a chart tensor `Tensors n M` via the canonical chart at `f (c⁻¹ x)`. -/
def pullback {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (f : M → N) : Tensors n M :=
  fun c x =>
    let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
    Curved.induced (h d) (Curved.inCharts f c d) x

/-- Nonlinear local openness of `f ↦ pullback h f` on `U ⊆ C^∞(M, N)` in the
strong Whitney topology for an arbitrary-signature ambient tensor `h`. -/
def CurvedLocallyOpen (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set (M → N)) : Prop :=
  ∀ f ∈ U, ∀ v : Curved.Window n q f,
    ∃ u : Targets.Window n M, ∀ g : Tensors n M, SmoothTensor g →
      Targets.Close u (pullback h f) g →
      ∃ f' ∈ U, Curved.Close v f' ∧ same (pullback h f') g

/-- Joint continuity of `(p, x) ↦ X p x` and of every spatial derivative in every
chart pair `(c, d)` over `U ⊆ M`. -/
def CurvedMaps (n q : ℕ) {P M N : Type} [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (U : Set M) (X : P → M → N) : Prop :=
  ContinuousOn (fun z : P × M => X z.1 z.2) (Set.univ ×ˢ U) ∧
  ∀ (c : Chart n M) (d : Chart q N) (p : P) (x : R n),
    x ∈ c.val.target → c.val.symm x ∈ U → X p (c.val.symm x) ∈ d.val.source →
    Lifting.Family (fun a => Curved.inCharts (X a) c d) p x

/-- Exact solution of `pullback h f = g` on an open set `U ⊆ M`. -/
def CurvedSolves {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set M) (g : Tensors n M) (f : M → N) : Prop :=
  ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U → pullback h f c x = g c x

/-- Curved-target parametric short homotopy lifting over compact Hausdorff parameter
spaces `P`, relative to an open regular class `U ⊆ C^∞(M, N)` and an
arbitrary-signature ambient tensor `h`. -/
def CurvedLifts (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set (M → N)) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] [T2Space P],
    ∀ (V K : Set M), IsOpen V → IsCompact K → K ⊆ V →
    ∀ (g : Tensors n M) (X : P → M → N) (H : Lifting.Time × P → M → N),
    CurvedMaps n q Set.univ X →
    (∀ p, X p ∈ U ∧ CurvedSolves h Set.univ g (X p)) →
    CurvedMaps n q V H →
    (∀ a, CurvedSolves h V g (H a)) →
    (∀ p, EqOn (H (0, p)) (X p) V) →
    ∃ (Y : Lifting.Time × P → M → N) (W D : Set M) (ε : Lifting.Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      CurvedMaps n q Set.univ Y ∧
      (∀ a, Y a ∈ U ∧ CurvedSolves h Set.univ g (Y a)) ∧
      (∀ p, Y (0, p) = X p) ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧
      (∀ t ≤ ε, ∀ p, EqOn (Y (t, p)) (H (t, p)) W) ∧
      (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

/-! ### 2. Sharpened Nash-Moser clock parameters and quantitative denominator margin -/

/-- Sharpened decay exponent for the `κ = 4/3` Nash-Moser clock (`t_{i+1}^3 = t_i^4`),
requiring `d ≥ m + 2` (history control) and `d ≥ 3k + 10` (quadratic error absorption
at order `k + 1`). -/
def sharpPower (k m : ℕ) : ℕ := max (m + 2) (3 * k + 10)

/-- Sharpened smoothing depth `s` for error exponent `d` under `t_{i+1}^3 = t_i^4`,
solving `12 + 9 * ((2k + 2 + s) - m) + 16 * (d + 2) ≤ 12 * s`. -/
def sharpDepth (k m d : ℕ) : ℕ :=
  max ((4 * d + 13) / 3) (((18 * k + 16 * d + 62) - 9 * m + 2) / 3)

/-- Initial smoothing depth for the sharpened clock. -/
def sharpStart (k m : ℕ) : ℕ := sharpDepth k m (sharpPower k m)

/-- Sharpened required regularity order on the initial data `(X, g₀)`. -/
def sharpOrder (k m : ℕ) : ℕ := max m (2 * k + 2 + sharpStart k m)

/-- Sharpened derivative-loss bound replacing `Nash.loss m = 29 * m + 89`. -/
def sharpLoss (k m : ℕ) : ℕ := sharpOrder k m + 1

/-- Maximum `.divide` nesting depth in a symbolic right-inverse expression tree. -/
def poleOrder : Universal.Expr n q → ℕ
  | .zero => 0
  | .entry _ _ => 0
  | .add a d => max (poleOrder a) (poleOrder d)
  | .neg a => poleOrder a
  | .scale _ a => poleOrder a
  | .divide a => poleOrder a + 1

/-- Pole order of a compiled universal inverse plan `(A, b)` at a singular
configuration `b(j^L X) → 0`. -/
def systemPole (A : Universal.Plan.System n q) (b : Universal.RingX n q) : ℕ :=
  Finset.univ.sup fun r => Finset.univ.sup fun t =>
    poleOrder (Universal.Expr.compile A b r t)

/-- Pointwise denominator margin `|b(j^k X(x))| ≥ μ > 0` on a compact set `L`. -/
def DenomMargin (b : Universal.RingX n q) (k : ℕ) (L : Set (R n))
    (X : R n → R q) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x ∈ L, μ ≤ |denom b k (jet k X x)|

/-! ### 3. Universal simplex adjoint matrix and loss-4 coupled brackets (10 → 56) -/

/-- Row index of the universal adjoint system on the simplex `deg α ≤ D`. -/
abbrev SimplexRow (n q D : ℕ) :=
  Fin q × { α : Jets.MI n // Jets.deg α ≤ D }

/-- Reduced column index of the universal adjoint system on the simplex `deg α ≤ D`:
all symmetric density derivatives `deg β ≤ D` together with the top-order divergences
at `deg α = D`. -/
abbrev SimplexCol (n D : ℕ) :=
  (Jets.SymSlot n × { β : Jets.MI n // Jets.deg β ≤ D }) ⊕
    (Fin n × { α : Jets.MI n // Jets.deg α = D })

/-- Top-order divergence vector `∑_i cell q (Sym2.mk i j) (α + e_i)` in `Row n q`. -/
def topDiv (q : ℕ) (j : Fin n) (α : Jets.MI n) : Curved.Conormal.Ambient.Row n q :=
  ∑ i : Fin n, Curved.Conormal.Ambient.Graded.cell q (Sym2.mk i j) (α + Jets.unitMI i)

/-- Five simultaneous coupled proposals (loss 4, corresponding to `10 → 56` and
`n ≤ 2(q - s) + 8`), extending `Coupled.Four` (loss 3). -/
def Five {K : Type} [Field K] [CharZero K]
    (U : Curved.Conormal.Mixed.Data K) (T : Curved.Conormal.Mixed.Block K) (r : K) : Prop :=
  ∀ (P₁ P₂ P₃ P₄ P₅ : Curved.Conormal.Mixed.Data K)
    (C₁ C₂ C₃ : Curved.Conormal.Mixed.Block K),
    Curved.Conormal.Coupled.traceless C₁ →
    Curved.Conormal.Coupled.traceless C₂ →
    Curved.Conormal.Coupled.traceless C₃ →
    ∃ (x₁ x₂ x₃ x₄ x₅ : K) (δ : Derivation ℚ K K),
      (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 ∨ x₄ ≠ 0 ∨ x₅ ≠ 0) ∧
      Curved.Conormal.Mixed.Evolves U δ
        (x₁ • P₁ + x₂ • P₂ + x₃ • P₃ + x₄ • P₄ + x₅ • P₅) ∧
      (δ r = 0 → ∀ i j, δ (T i j) = (x₁ • C₁ + x₂ • C₂ + x₃ • C₃) i j)

/-- Five simultaneous uncoupled proposals on `U` alone (loss 4). -/
def Free5 {K : Type} [Field K] [CharZero K] (U : Curved.Conormal.Mixed.Data K) : Prop :=
  ∀ P₁ P₂ P₃ P₄ P₅ : Curved.Conormal.Mixed.Data K,
    ∃ (x₁ x₂ x₃ x₄ x₅ : K) (δ : Derivation ℚ K K),
      (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 ∨ x₄ ≠ 0 ∨ x₅ ≠ 0) ∧
      Curved.Conormal.Mixed.Evolves U δ
        (x₁ • P₁ + x₂ • P₂ + x₃ • P₃ + x₄ • P₄ + x₅ • P₅)

/-- The codimension-4 planar degeneracy stratum of `U`: the entire quadratic curve
`y ↦ quadLine U y` lies in a proper plane `v^⊥` on which the quadratic form `test U.2.1`
vanishes identically. -/
def PlanarDegenerate {K : Type} [Field K] (U : Curved.Conormal.Mixed.Data K) : Prop :=
  ∃ v : Curved.Conormal.Mixed.H → K, v ≠ 0 ∧
    (∀ y, Curved.Conormal.Mixed.pairing v (Curved.Conormal.Mixed.quadLine U y) = 0) ∧
    (∀ w : Curved.Conormal.Mixed.H → K,
      Curved.Conormal.Mixed.pairing v w = 0 → Curved.Conormal.Mixed.test U.2.1 w = 0)

end Gromov.CurvedNonlinear
end
