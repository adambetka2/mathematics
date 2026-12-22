module

public import Gromov.Curved.Statement
public import Gromov.Curved.Variation
public import Gromov.Curved.Syzygy.Criterion
public import Gromov.Curved.Coupled.Four
public import Gromov.Curved.Coupled.Root
public import Gromov.Curved.Coupled.Vector
public import Gromov.Lifting.Statement
public import Gromov.Localized
public import Gromov.JetRule

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.CurvedNonlinear

variable {n q : ℕ}

def euclMetric (q : ℕ) : R q → Mat q :=
  fun _ a b => if a = b then 1 else 0

def curvedRemainder (h : R q → Mat q) (X Y : R n → R q) (x : R n) : Mat n :=
  Curved.induced h (X + Y) x - Curved.induced h X x - Curved.change h X Y x

def pullback {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (f : M → N) : Tensors n M :=
  fun c x =>
    let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
    Curved.induced (h d) (Curved.inCharts f c d) x

def CurvedLocallyOpen (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set (M → N)) : Prop :=
  ∀ f ∈ U, ∀ v : Curved.Window n q f,
    ∃ u : Targets.Window n M, ∀ g : Tensors n M, SmoothTensor g →
      Targets.Close u (pullback h f) g →
      ∃ f' ∈ U, Curved.Close v f' ∧ same (pullback h f') g

def CurvedMaps (n q : ℕ) {P M N : Type} [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (U : Set M) (X : P → M → N) : Prop :=
  ContinuousOn (fun z : P × M => X z.1 z.2) (Set.univ ×ˢ U) ∧
  ∀ (c : Chart n M) (d : Chart q N) (p : P) (x : R n),
    x ∈ c.val.target → c.val.symm x ∈ U → X p (c.val.symm x) ∈ d.val.source →
    Lifting.Family (fun a => Curved.inCharts (X a) c d) p x

def CurvedSolves {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set M) (g : Tensors n M) (f : M → N) : Prop :=
  ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U → pullback h f c x = g c x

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

def sharpPower (k m : ℕ) : ℕ := max (m + 2) (3 * k + 10)

def sharpDepth (k m d : ℕ) : ℕ :=
  max ((4 * d + 13) / 3) (((18 * k + 16 * d + 62) - 9 * m + 2) / 3)

def sharpStart (k m : ℕ) : ℕ := sharpDepth k m (sharpPower k m)

def sharpOrder (k m : ℕ) : ℕ := max m (2 * k + 2 + sharpStart k m)

def sharpLoss (k m : ℕ) : ℕ := sharpOrder k m + 1

def poleOrder : Universal.Expr n q → ℕ
  | .zero => 0
  | .entry _ _ => 0
  | .add a d => max (poleOrder a) (poleOrder d)
  | .neg a => poleOrder a
  | .scale _ a => poleOrder a
  | .divide a => poleOrder a + 1

def systemPole (A : Universal.Plan.System n q) (b : Universal.RingX n q) : ℕ :=
  Finset.univ.sup fun r => Finset.univ.sup fun t =>
    poleOrder (Universal.Expr.compile A b r t)

def DenomMargin (b : Universal.RingX n q) (k : ℕ) (L : Set (R n))
    (X : R n → R q) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x ∈ L, μ ≤ |denom b k (jet k X x)|

abbrev SimplexRow (n q D : ℕ) :=
  Fin q × { α : Jets.MI n // Jets.deg α ≤ D }

abbrev SimplexCol (n D : ℕ) :=
  (Jets.SymSlot n × { β : Jets.MI n // Jets.deg β ≤ D }) ⊕
    (Fin n × { α : Jets.MI n // Jets.deg α = D })

def topDiv (q : ℕ) (j : Fin n) (α : Jets.MI n) : Curved.Conormal.Ambient.Row n q :=
  ∑ i : Fin n, Curved.Conormal.Ambient.Graded.cell q (Sym2.mk i j) (α + Jets.unitMI i)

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

def Free5 {K : Type} [Field K] [CharZero K] (U : Curved.Conormal.Mixed.Data K) : Prop :=
  ∀ P₁ P₂ P₃ P₄ P₅ : Curved.Conormal.Mixed.Data K,
    ∃ (x₁ x₂ x₃ x₄ x₅ : K) (δ : Derivation ℚ K K),
      (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 ∨ x₄ ≠ 0 ∨ x₅ ≠ 0) ∧
      Curved.Conormal.Mixed.Evolves U δ
        (x₁ • P₁ + x₂ • P₂ + x₃ • P₃ + x₄ • P₄ + x₅ • P₅)

def PlanarDegenerate {K : Type} [Field K] (U : Curved.Conormal.Mixed.Data K) : Prop :=
  ∃ v : Curved.Conormal.Mixed.H → K, v ≠ 0 ∧
    (∀ y, Curved.Conormal.Mixed.pairing v (Curved.Conormal.Mixed.quadLine U y) = 0) ∧
    (∀ w : Curved.Conormal.Mixed.H → K,
      Curved.Conormal.Mixed.pairing v w = 0 → Curved.Conormal.Mixed.test U.2.1 w = 0)

end Gromov.CurvedNonlinear
end
