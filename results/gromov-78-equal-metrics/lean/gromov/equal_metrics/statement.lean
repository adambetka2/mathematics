module

public import gromov.lorentz.statement
public import gromov.partial_result
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

/-!
Pure definitions and theorem statements for Objective 3 (`78-equal-metrics`):
1. Upgrade of the regular jet locus in Lifting to a Diff(M)-invariant open jet relation Ω_inv,
   and its parametric microflexibility (`LiftsInv`).
2. Gromov's open-manifold and submersion h-principle for isotropic and submersion metrics
   (Gromov pp. 52–53), derived via Holonomic R-Approximation from microflexibility + Diff-invariance.
3. Complete resolution of Gromov 78 (C^0-approximation by equal-metric smooth pairs) for 2q > s_n
   on open manifolds and compact extensions:
   - Sharp obstruction (DISPROOF) for infinitesimally invertible isotropic immersions at 2q ≤ s_n + n;
   - Sharpness witness at (n, q) = (2, 3) (2q = 6 = s_2 + 2 + 1) with an explicit 1st-order right inverse;
   - Global rigidity disproof for equal-metric immersions at q = n (including (1,1) and (2,2));
   - Non-immersion C^0-density proof at (n, q) = (1, 1) on both open ℝ and compact S¹;
   - High-frequency L_u(v) = 0 C^0-density proof for q > s_n on open ℝ^n and compact T^n;
   - Microextension C^0-density proof on open and compact manifolds via the submersion h-principle;
   - Compact Cartan rigidity obstruction for generic f₁ at q < s_n.

This file contains only definitions and target propositions; no main theorems are proved here.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Matrix Gromov.Targets Gromov.Nash Gromov.Lifting
  Gromov.Lorentz Gromov.Rigidity Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.EqualMetrics

/-! ### 1. Diff(M)-invariant open jet relation Ω_inv -/

/-- Pad a k-jet tower to a formal multilinear series by zero above degree k. -/
def towerToSeries {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : Tower n k F) : FormalMultilinearSeries ℝ (R n) F :=
  fun m => if h : m ≤ k then z ⟨m, Nat.lt_succ_of_le h⟩ else 0

/-- Faà di Bruno composition of k-jets using Mathlib's `FormalMultilinearSeries.taylorComp`. -/
def jetComp {n q k : ℕ} (z : Tower n k (R q)) (ψ : Tower n k (R n)) : Tower n k (R q) :=
  fun i => (towerToSeries z).taylorComp (towerToSeries ψ) i.val

/-- Local DiffJet-invariant open jet relation in Tower n k (R q):
a k-jet z belongs to OmegaInvLoc S iff some smooth local diffeomorphism φ fixing 0
maps z into S.domain under the Faà di Bruno jet action `jetComp`. -/
def OmegaInvLoc {n q k : ℕ} {η : Sig q} (S : MachineSig (n := n) η k) :
    Set (Tower n k (R q)) :=
  {z | ∃ φ : OpenPartialHomeomorph (R n) (R n),
    (0 : R n) ∈ φ.source ∧ φ 0 = 0 ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    jetComp z (jet k φ.symm 0) ∈ S.domain}

/-- Manifold-level Diff(M)-invariant regularity on U: in every chart c over U,
the k-jet of X lies in the open DiffJet-invariant locus `OmegaInvLoc S`.
Equivalently (proved in StatementAudit), at every y ∈ U there exists a smooth chart
in Mathlib's `maximalAtlas` around y in which the k-jet of X lies in `S.domain`. -/
def RegularInv {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k) (U : Set M) (X : M → R q) : Prop :=
  ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    jet k (localMap X c) x ∈ OmegaInvLoc S

/-- Global Diff(M)-invariant regular class. -/
def ClassInv {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k) : Set (M → R q) :=
  {X : M → R q | SmoothMap n X ∧ RegularInv S univ X}

/-- Parameterized family of Ω_inv-regular solutions of Φ_η(X_p) = g on U. -/
def SectionsInv {n q k : ℕ} {P M : Type} [TopologicalSpace P]
    [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k)
    (g : Tensors n M) (U : Set M) (X : P → M → R q) : Prop :=
  Maps n U X ∧ ∀ p, SolvesSig η U g (X p) ∧ RegularInv S U (X p)

/-- Parametric microflexibility (short homotopy lifting) for the Diff(M)-invariant locus Ω_inv. -/
def LiftsInv {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P],
    ∀ (U V K : Set M), IsOpen U → IsOpen V → IsCompact K → K ⊆ V → V ⊆ U →
    ∀ (g : Tensors n M) (X : P → M → R q) (H : Time × P → M → R q),
    SectionsInv S g U X → Maps n V H → (∀ a, SolvesSig η V g (H a)) →
    (∀ p, EqOn (H (0, p)) (X p) V) →
    ∃ (Y : Time × P → M → R q) (W D : Set M) (ε : Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      SectionsInv S g U Y ∧ (∀ p, Y (0, p) = X p) ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ t ≤ ε, ∀ p, EqOn (Y (t, p)) (H (t, p)) W) ∧
      (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

/-- Target 3A: Diff(M)-invariant upgrade of Lifting. -/
def DiffInvariantRegularLocus : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → slots n < qp + qm →
    ∃ (k : ℕ) (S : MachineSig (n := n) (stdSig qp qm) k),
      IsOpen (OmegaInvLoc S) ∧
      S.domain ⊆ OmegaInvLoc S ∧
      ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
        GoodSet n (ClassInv (M := M) S) ∧
        (∀ Φ : Diffeomorph 𝓘(ℝ, R n) 𝓘(ℝ, R n) M M ∞,
          ∀ X : M → R (qp + qm), X ∈ ClassInv S ↔ (X ∘ Φ) ∈ ClassInv S) ∧
        LiftsInv (M := M) S

/-! ### 2. Submersions, isotropic metrics, and Gromov's open-manifold h-principle (pp. 52–53) -/

/-- A smooth map p : M → M₀ is a submersion if its chart differential is everywhere surjective. -/
def IsSubmersion {n n₀ : ℕ} {M M₀ : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M]
    [TopologicalSpace M₀] [ChartedSpace (R n₀) M₀]
    (p : M → M₀) : Prop :=
  ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) ∞ p ∧
  ∀ (c : Chart n M) (d : Chart n₀ M₀) (x : R n),
    x ∈ c.val.target → p (c.val.symm x) ∈ d.val.source →
    Function.Surjective (fderiv ℝ (d.val ∘ p ∘ c.val.symm) x)

/-- Pullback of a symmetric covariant 2-tensor g₀ on M₀ along a smooth map p : M → M₀. -/
def pullbackTensor {n n₀ : ℕ} {M M₀ : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M]
    [TopologicalSpace M₀] [ChartedSpace (R n₀) M₀]
    (p : M → M₀) (g₀ : Tensors n₀ M₀) : Tensors n M :=
  fun c x i j =>
    let d : Chart n₀ M₀ := ⟨chartAt (R n₀) (p (c.val.symm x)), chart_mem_atlas _ _⟩
    let D := fderiv ℝ (d.val ∘ p ∘ c.val.symm) x
    ∑ a, ∑ b, D (basisVector i) a * D (basisVector j) b * g₀ d (d.val (p (c.val.symm x))) a b

/-- The zero (isotropic) metric tensor on M. -/
def zeroTensor (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Tensors n M :=
  0

/-- A smooth map F : M → ℝ^{qp, qm} is isotropic on U if Φ_η(F) = 0 on U. -/
def IsIsotropic {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (U : Set M) (F : M → R q) : Prop :=
  SolvesSig η U (zeroTensor n M) F

/-- A formal local solution family over a compact subset A ⊂ ℝ^n:
a continuous family y ↦ F_y of smooth Ω_inv-regular solutions of Φ_η = g defined on
a common δ-neighborhood of each y ∈ A. -/
structure LocalSolutionFamily {n q k : ℕ} {η : Sig q}
    (S : MachineSig (n := n) η k) (g : Tensors n (R n)) (A : Set (R n)) where
  radius : ℝ
  radius_pos : 0 < radius
  sec : R n → R n → R q
  smooth_family : ∀ y ∈ A, ∀ x ∈ Metric.ball y radius, Family sec y x
  solves : ∀ y ∈ A, SolvesSig η (Metric.ball y radius) g (sec y)
  regular : ∀ y ∈ A, RegularInv S (Metric.ball y radius) (sec y)

/-- Standard k-cube I^k = [0, 1]^k × {0}^{n - k} ⊂ ℝ^n for k < n. -/
def stdCube (n k : ℕ) : Set (R n) :=
  {x : R n | (∀ i : Fin n, i.val < k → x i ∈ Set.Icc (0 : ℝ) 1) ∧
             (∀ i : Fin n, k ≤ i.val → x i = 0)}

/-- Vertical shear diffeomorphism of ℝ^n moving only the last coordinate x_{n-1}. -/
def IsVerticalShift {n : ℕ} (_hn : 0 < n) (h : R n → R n) : Prop :=
  ∃ φ : R n → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ x, h x = fun i => if i.val + 1 = n then x i + φ x else x i) ∧
    Function.Bijective h ∧ ContDiff ℝ ∞ (Function.invFun h)

/-- A metric g on ℝ^n is x_{n-1}-independent (a submersion pullback from ℝ^{n-1} ← ℝ^n). -/
def IsSubmersionMetricRn {n : ℕ} (hn : 0 < n) (g : Tensors n (R n)) : Prop :=
  ∃ g₀ : Tensors (n - 1) (R (n - 1)),
    SmoothTensor g₀ ∧
    same g (pullbackTensor (fun x : R n => fun i : Fin (n - 1) => x ⟨i.val, by omega⟩) g₀)

/-- Open submersion slab `(0, 1)^{n-1} × ℝ ⊂ ℝ^n` over the open base cube `(0, 1)^{n-1}`
with unbounded fibers `ℝ`. -/
def openSlab (n : ℕ) : Set (R n) :=
  {x : R n | ∀ i : Fin n, i.val + 1 < n → x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Holonomic R-Approximation & Local C⁰-Dense h-Principle for Ω_inv-regular solutions of
isotropic / submersion metrics near codimension ≥ 1 cubes I^k ⊂ ℝ^n (Gromov pp. 52–53,
Eliashberg–Mishachev Theorems 13.4.1 & 13.5.1 / 13.5.3). -/
def HolonomicRApproximation : Prop :=
  ∀ (n k qp qm : ℕ) (hn : 0 < n), k < n → slots n < qp + qm →
    ∃ (r : ℕ) (S : MachineSig (n := n) (stdSig qp qm) r),
      ∀ (g : Tensors n (R n)),
        (same g (zeroTensor n (R n)) ∨ IsSubmersionMetricRn hn g) →
        ∀ (F : LocalSolutionFamily S g (stdCube n k)) (ε δ : ℝ), 0 < ε → 0 < δ →
          ∃ (h : R n → R n) (U : Set (R n)) (G : R n → R (qp + qm)),
            IsVerticalShift hn h ∧
            (∀ x, ‖h x - x‖ < δ) ∧
            IsOpen U ∧ h '' stdCube n k ⊆ U ∧
            SmoothMap n G ∧
            SolvesSig (stdSig qp qm) U g G ∧
            RegularInv S U G ∧
            ∀ x ∈ stdCube n k,
              ‖G (h x) - F.sec x (h x)‖ < ε ∧ ‖G (h x) - F.sec x x‖ < ε

/-- Global Open-Manifold / Submersion h-Principle (Gromov pp. 52–53):
1. Isotropic metrics (`g = 0`): any local formal solution family over the codimension-1 core
   `I^{n-1} ⊂ ℝ^n` yields a global Ω_inv-regular isotropic map on all of `ℝ^n`.
2. Submersion metrics (`IsSubmersionMetricRn`): any local formal solution family over the core
   `I^{n-1} ⊂ ℝ^n` yields a global Ω_inv-regular solution on the full open submersion total space
   `openSlab n = (0, 1)^{n-1} × ℝ` with unbounded fibers `ℝ`. -/
def OpenManifoldSubmersionHPrinciple : Prop :=
  ∀ (n qp qm : ℕ) (hn : 0 < n), slots n < qp + qm →
    ∃ (r : ℕ) (S : MachineSig (n := n) (stdSig qp qm) r),
      (∀ (g : Tensors n (R n)),
        same g (zeroTensor n (R n)) →
        ∀ (_F : LocalSolutionFamily S g (stdCube n (n - 1))),
          ∃ G : R n → R (qp + qm),
            SmoothMap n G ∧
            SolvesSig (stdSig qp qm) univ g G ∧
            RegularInv S univ G) ∧
      (∀ (g : Tensors n (R n)),
        IsSubmersionMetricRn hn g →
        ∀ (_F : LocalSolutionFamily S g (stdCube n (n - 1))),
          ∃ G : R n → R (qp + qm),
            SmoothMap n G ∧
            SolvesSig (stdSig qp qm) (openSlab n) g G ∧
            RegularInv S (openSlab n) G)

/-! ### 3. Gromov 78: Equal-metric smooth pairs, sharp thresholds, and compact extensions -/

/-- Two maps f₁, f₂ : M → ℝ^q induce the same Euclidean pullback metric on M. -/
def EqualMetric {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f₁ f₂ : M → R q) : Prop :=
  same (metric (n := n) f₁) (metric (n := n) f₂)

/-- C⁰-approximation on a subset K ⊆ M by smooth equal-metric pairs. -/
def C0ApproxEqualMetricOn {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (K : Set M) (f₁₀ f₂₀ : M → R q) (ε : ℝ) : Prop :=
  ∃ f₁ f₂ : M → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧ EqualMetric (n := n) f₁ f₂ ∧
    ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε

/-- C⁰-approximation on K ⊆ M by smooth equal-metric pairs forming a joint immersion. -/
def C0ApproxEqualMetricImmOn {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (K : Set M) (f₁₀ f₂₀ : M → R q) (ε : ℝ) : Prop :=
  ∃ f₁ f₂ : M → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
    Immersion n (pairMap f₁ f₂) ∧ EqualMetric (n := n) f₁ f₂ ∧
    ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε

/-- Objective 3, Part 1 (Sharp Obstruction / Disproof):
for EVERY n > 0 and qp + qm ≤ s_n + n (in particular 2q ≤ s_n + n, covering the entire
band s_n < 2q ≤ s_n + n such as (1,1), (2,2), (3,4), (4,6), (4,7)), NO smooth isotropic
immersion F : O ⊆ ℝ^n → ℝ^{qp, qm} admits a prolonged differential right inverse. -/
def IsotropicInfinitesimalObstruction : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → qp + qm ≤ slots n + n →
  ∀ (O : Set (Space n)), IsOpen O → ∀ p : O,
  ∀ (F : Space n → R (qp + qm)),
    ContDiffOn ℝ ∞ F O →
    (∀ x ∈ O, Function.Injective (fderiv ℝ F x)) →
    (∀ x ∈ O, phiSig (stdSig qp qm) F x = 0) →
    let XF : O → Jet n (Fin (qp + qm)) ℝ :=
      fun x r a => RealChart.lift p (fun y : O => F y.val r) x a
    ¬∃ (D : Op n O (Fin (qp + qm)) (SymSlot n) ℝ)
       (R : Op n O (SymSlot n) (Fin (qp + qm)) ℝ),
      LinearizesSig (stdSig qp qm) XF D ∧
      Prolonged (calculus p) D ∧ Prolonged (calculus p) R ∧
      ∀ z, Holonomic (calculus p) z → ∀ x i j,
        jetVariationSig (stdSig qp qm) (XF x) (R x (z x)) i j = z x (Sym2.mk i j) 0

/-- Objective 3, Part 2 (Sharpness Witness at 2q = s_n + n + 1):
at (n, q) = (2, 3) (where s_2 = 3, 2q = 6 = s_2 + 2 + 1 < s_2 + 2n = 7), there exists an
explicit smooth isotropic immersion F = (f₁, f₂) : O ⊆ ℝ² → ℝ^{3, 3} whose linearized
metric operator admits an explicit 1st-order smooth differential right inverse. -/
def IsotropicInvertibleWitness23 : Prop :=
  ∃ (O : Set (R 2)) (f₁ f₂ : R 2 → R 3),
    IsOpen O ∧ O.Nonempty ∧
    ContDiffOn ℝ ∞ f₁ O ∧ ContDiffOn ℝ ∞ f₂ O ∧
    (∀ x ∈ O, Function.Injective (fderiv ℝ (pairMap f₁ f₂) x)) ∧
    (∀ x ∈ O, phiSig (splitSig 3) (pairMap f₁ f₂) x = 0) ∧
    ∃ inv : (R 2 → Mat 2) → (R 2 → R 6),
      ∀ h : R 2 → Mat 2, ContDiffOn ℝ ∞ h O → (∀ x ∈ O, ∀ i j, h x i j = h x j i) →
        ContDiffOn ℝ ∞ (inv h) O ∧
        ∀ x ∈ O, variationSig (splitSig 3) (pairMap f₁ f₂) (inv h) x = h x

/-- Objective 3, Part 3 (Disproof of C⁰-density of equal-metric immersions at q = n,
including (1,1) and (2,2) where 2q > s_n):
on any connected smooth n-manifold M (open or compact), every smooth equal-metric pair
forming an immersion F = (f₁, f₂) : M → ℝ^{n, n} is globally congruent (f₂ = O f₁ + c),
hence equal-metric immersions are NOT C⁰-dense when M has at least two points. -/
def EqualMetricImmersionObstructionAtN : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [Nontrivial M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    (∀ f₁ f₂ : M → R n, SmoothMap n f₁ → SmoothMap n f₂ →
      Immersion n (pairMap f₁ f₂) → EqualMetric (n := n) f₁ f₂ →
      ∃ (O : Matrix (Fin n) (Fin n) ℝ) (c : R n),
        Oᵀ * O = 1 ∧ ∀ p : M, f₂ p = O *ᵥ f₁ p + c) ∧
    (∃ (f₁₀ f₂₀ : M → R n) (K : Set M) (ε : ℝ),
      Continuous f₁₀ ∧ Continuous f₂₀ ∧ IsCompact K ∧ 0 < ε ∧
      ¬ C0ApproxEqualMetricImmOn (n := n) K f₁₀ f₂₀ ε)

/-- Objective 3, Part 4 (Non-immersion C⁰-density at n = 1, q = 1 on both open ℝ and compact S¹):
dropping the immersion requirement at (1, 1) restores full C⁰-density even on compact S¹. -/
def Gromov78Dim1NonImmersion : Prop :=
  (∀ (f₁₀ f₂₀ : R 1 → R 1) (K : Set (R 1)) (ε : ℝ),
    Continuous f₁₀ → Continuous f₂₀ → IsCompact K → 0 < ε →
    C0ApproxEqualMetricOn (n := 1) K f₁₀ f₂₀ ε) ∧
  (∀ (f₁₀ f₂₀ : ℝ → ℝ) (ε : ℝ),
    Continuous f₁₀ → Continuous f₂₀ →
    Function.Periodic f₁₀ 1 → Function.Periodic f₂₀ 1 → 0 < ε →
    ∃ f₁ f₂ : ℝ → ℝ, ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧
      Function.Periodic f₁ 1 ∧ Function.Periodic f₂ 1 ∧
      (∀ t, (deriv f₁ t)^2 = (deriv f₂ t)^2) ∧
      (∀ t, |f₁ t - f₁₀ t| < ε ∧ |f₂ t - f₂₀ t| < ε))

/-- Objective 3, Part 5 (Positive Gromov 78 via high-frequency L_u(v) = 0 linearization for q > s_n):
holds for EVERY n > 0 and q > s_n on BOTH open ℝ^n (on every compact K ⊂ ℝ^n) AND
on the compact n-torus T^n = (ℝ/ℤ)^n (globally!), with joint immersions. -/
def Gromov78AboveSn : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
    (∀ (f₁₀ f₂₀ : R n → R q) (K : Set (R n)) (ε : ℝ),
      Continuous f₁₀ → Continuous f₂₀ → IsCompact K → 0 < ε →
      C0ApproxEqualMetricImmOn (n := n) K f₁₀ f₂₀ ε) ∧
    (∀ (f₁₀ f₂₀ : R n → R q) (ε : ℝ),
      Continuous f₁₀ → Continuous f₂₀ →
      (∀ x (i : Fin n), f₁₀ (x + basisVector i) = f₁₀ x) →
      (∀ x (i : Fin n), f₂₀ (x + basisVector i) = f₂₀ x) →
      0 < ε →
      ∃ f₁ f₂ : R n → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
        (∀ x (i : Fin n), f₁ (x + basisVector i) = f₁ x) ∧
        (∀ x (i : Fin n), f₂ (x + basisVector i) = f₂ x) ∧
        Immersion n (pairMap f₁ f₂) ∧
        EqualMetric (n := n) f₁ f₂ ∧
        (∀ x, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε))

/-- Objective 3, Part 6 (Positive Gromov 78 via Microextension + Holonomic R-Approximation):
whenever a local (n + 1)-dimensional Ω_inv-regular isotropic germ exists (in particular q > s_{n+1}),
C⁰-approximation by smooth equal-metric immersions holds on the compact cube [0, 1]^n ⊂ ℝ^n. -/
def Gromov78ViaMicroextension : Prop :=
  ∀ (n q : ℕ), 0 < n → slots (n + 1) < q →
    ∀ (f₁₀ f₂₀ : R n → R q) (ε : ℝ),
      Continuous f₁₀ → Continuous f₂₀ → 0 < ε →
      C0ApproxEqualMetricImmOn (n := n) {x : R n | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} f₁₀ f₂₀ ε

/-- Objective 3, Part 7 (Compact Cartan rigidity test at q < s_n):
on any connected smooth n-manifold M (compact or open), for q < s_n, every generic f₁
admits NO non-congruent smooth equal-metric partner f₂. -/
def CompactRigidityTestBelowSn : Prop :=
  ∀ (n q : ℕ), 0 < n → q < slots n →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q), RelativeGeneric n U ∧
      ∀ f₁ ∈ U, ∀ f₂ : M → R q, SmoothMap n f₂ → EqualMetric (n := n) f₁ f₂ →
        ∃ (O : Matrix (Fin q) (Fin q) ℝ) (c : R q),
          Oᵀ * O = 1 ∧ ∀ p : M, f₂ p = O *ᵥ f₁ p + c

end Gromov.EqualMetrics
end
