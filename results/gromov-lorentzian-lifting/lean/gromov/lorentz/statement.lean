module

public import gromov.lifting.statement
public import gromov.rigidity.statement
public import gromov.real_chart
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
Pure definitions and theorem statements for:
1. Global algebraic embeddings into ℝ^{q, q} (Gromov p. 38 Remark (b), q = s_n + 1,
   including arbitrary 4D Lorentzian spacetimes into ℝ^{11, 11}).
2. Flat pseudo-Euclidean extensions of Gromov 77 (infinitesimal inversion + sharp threshold),
   De Leo smooth openness, parametric short lifting, and Cartan rigidity (76) to ℝ^{q₊, q₋}.
3. Lorentzian lifting in 11 dimensions (n = 4, q = 11 / arbitrary signature ℝ^{q₊, q₋})
   and the tangent variation splitting into metric-evolving lifts (R_X h) versus
   metric-preserving isometric bendings ((1 - R_X L_X) V).

This file contains only definitions and target propositions; no main theorems are proved here.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Matrix Gromov.Targets Gromov.Nash Gromov.Lifting
  Gromov.Rigidity Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.Lorentz

/-! ### 1. Constant pseudo-Euclidean signatures and metric operators -/

/-- A constant diagonal signature vector on ℝ^q. -/
abbrev Sig (q : ℕ) := Fin q → ℝ

/-- A nondegenerate constant diagonal signature has entries ±1. -/
def IsUnitSig {q : ℕ} (η : Sig q) : Prop := ∀ r, η r ^ 2 = 1

/-- Standard pseudo-Euclidean signature (+1 on the first qp slots, -1 on the last qm slots). -/
def stdSig (qp qm : ℕ) : Sig (qp + qm) :=
  fun r => if r.val < qp then 1 else -1

/-- Split neutral signature on ℝ^{q, q}. -/
abbrev splitSig (q : ℕ) : Sig (q + q) := stdSig q q

/-- Lorentzian ambient signature on ℝ^{qp, 1}. -/
abbrev minkowskiSig (qp : ℕ) : Sig (qp + 1) := stdSig qp 1

/-- Diagonal signature matrix J_η = diag(η). -/
def diagSig {q : ℕ} (η : Sig q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal η

/-- Linear involution J_η : ℝ^q → ℝ^q acting componentwise by η. -/
def flipSig {q : ℕ} (η : Sig q) (v : R q) : R q :=
  fun r => η r * v r

/-- Concatenate two ℝ^q-valued maps into ℝ^{q + q}. -/
def pairMap {M : Type} {q : ℕ} (f g : M → R q) : M → R (q + q) :=
  fun p r => if h : r.val < q then f p ⟨r.val, h⟩ else g p ⟨r.val - q, by omega⟩

/-- Gromov's split-signature algebraic ansatz F(f, v) = (f + v, v) : M → ℝ^{q, q}. -/
def splitAnsatz {M : Type} {q : ℕ} (f v : M → R q) : M → R (q + q) :=
  pairMap (f + v) v

/-- Indefinite pullback metric Φ_η(X)_{ij} = ∑_r η_r ∂_i X^r ∂_j X^r. -/
def metricSig {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (X : M → R q) : Tensors n M :=
  fun c x i j => ∑ r, η r * partialMap X c x i r * partialMap X c x j r

/-- Linearization of Φ_η at X along variation Y. -/
def linearizedSig {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (X Y : M → R q) : Tensors n M :=
  fun c x i j => ∑ r, η r * (partialMap X c x i r * partialMap Y c x j r +
    partialMap X c x j r * partialMap Y c x i r)

/-- Local Euclidean-coordinate variation for signature η. -/
def variationSig {n q : ℕ} (η : Sig q) (X Y : R n → R q) (x : R n) (i j : Fin n) : ℝ :=
  ∑ r, η r * (fderiv ℝ X x (basisVector i) r * fderiv ℝ Y x (basisVector j) r +
    fderiv ℝ X x (basisVector j) r * fderiv ℝ Y x (basisVector i) r)

/-- Local coordinate indefinite metric for signature η. -/
def phiSig {n q : ℕ} (η : Sig q) (X : R n → R q) (x : R n) (i j : Fin n) : ℝ :=
  ∑ r, η r * fderiv ℝ X x (basisVector i) r * fderiv ℝ X x (basisVector j) r

/-- Formal jet variation for signature η, used for the sharp threshold obstruction. -/
def jetVariationSig {n q : ℕ} (η : Sig q) (X Y : Jet n (Fin q) ℝ) (i j : Fin n) : ℝ :=
  ∑ r, η r * (X r (unitMI i) * Y r (unitMI j) + X r (unitMI j) * Y r (unitMI i))

/-- Prolonged operator condition for the η-linearized metric on formal jets. -/
def LinearizesSig {n q : ℕ} {U : Type} (η : Sig q)
    (X : U → Jet n (Fin q) ℝ) (D : Op n U (Fin q) (SymSlot n) ℝ) : Prop :=
  ∀ x z i j, D x z (Sym2.mk i j) 0 = jetVariationSig η (X x) z i j

/-! ### 2. Proper smooth embeddings and tensor signatures (Lorentzian metrics) -/

/-- A proper smooth embedding: smooth immersion that is injective and proper. -/
def ProperEmbedding (n : ℕ) {q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  Immersion n X ∧ Function.Injective X ∧ IsProperMap X

/-- Bilinear pairing of a coordinate symmetric matrix g : Mat n on R n. -/
def bilinForm {n : ℕ} (g : Mat n) (v w : R n) : ℝ :=
  ∑ i, ∑ j, v i * w j * g i j

/-- Pointwise matrix signature (p, m) with p + m = n: symmetric and congruent via GL_n(ℝ)
to diag(+1, ..., +1, -1, ..., -1). -/
def HasMatSignature {n : ℕ} (p m : ℕ) (_hpm : p + m = n) (g : Mat n) : Prop :=
  (∀ i j, g i j = g j i) ∧
  ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧
    ∀ i j, bilinForm g (fun k => A k i) (fun k => A k j) =
      if i = j then (if i.val < p then 1 else -1) else 0

/-- A smooth tensor on M has pointwise signature (p, m) on an open set U. -/
def HasSignatureOn {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (p m : ℕ) (hpm : p + m = n) (U : Set M) (g : Tensors n M) : Prop :=
  ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U → HasMatSignature p m hpm (g c x)

/-- Global pointwise signature (p, m) on M. -/
def HasSignature {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (p m : ℕ) (hpm : p + m = n) (g : Tensors n M) : Prop :=
  HasSignatureOn p m hpm univ g

/-- Lorentzian signature (n - 1, 1) (mostly-plus convention) on an n-manifold (n ≥ 1). -/
def IsLorentzianOn {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (hn : 1 ≤ n) (U : Set M) (g : Tensors n M) : Prop :=
  HasSignatureOn (n - 1) 1 (by omega) U g

/-- Global Lorentzian metric on M. -/
def IsLorentzian {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (hn : 1 ≤ n) (g : Tensors n M) : Prop :=
  IsLorentzianOn hn univ g

/-- 4-dimensional spacetime Lorentzian metric of signature (3, 1). -/
abbrev IsSpacetime4 {M : Type} [TopologicalSpace M] [ChartedSpace (R 4) M]
    (g : Tensors 4 M) : Prop :=
  IsLorentzian (by decide : 1 ≤ 4) g

/-! ### 3. Translation-invariant linear solver and regularity for signature η -/

/-- A translation-invariant linear differential right inverse for variationSig η. -/
structure MachineSig {n q : ℕ} (η : Sig q) (k : ℕ) where
  domain : Set (Tower n k (R q))
  coeff : Tower n k (R q) → Coef n q k
  isOpen : IsOpen domain
  regular : ContDiffOn ℝ ∞ coeff domain
  solves : ∀ {X : R n → R q} {h : R n → Mat n} {x : R n},
    Reg X x → jet k X x ∈ domain → Reg h x →
    (∀ᶠ y in 𝓝 x, ∀ i l, h y i l = h y l i) →
    variationSig η X (fun y => coeff (jet k X y) (jet k h y)) x = h x

/-- Regularity with respect to an atlas cover C and a signature-η machine S. -/
def RegularSig {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) (U : Set M) (f : M → R q) : Prop :=
  ∀ i, ∀ y ∈ C.K i, y ∈ U →
    jet k (localMap f (C.chart i)) ((C.chart i).val y) ∈ S.domain

/-- Global regular class associated to (C, S). -/
def ClassOfSig {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) : Set (M → R q) :=
  {f : M → R q | SmoothMap n f ∧ RegularSig C S univ f}

/-- Exact solution of Φ_η(f) = g on U. -/
def SolvesSig {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (U : Set M) (g : Tensors n M) (f : M → R q) : Prop :=
  ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U → metricSig η f c x = g c x

/-- Parameterized family of regular solutions of Φ_η(X_p) = g on U. -/
def SectionsSig {n q k : ℕ} {P M : Type} [TopologicalSpace P]
    [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k)
    (g : Tensors n M) (U : Set M) (X : P → M → R q) : Prop :=
  Maps n U X ∧ ∀ p, SolvesSig η U g (X p) ∧ RegularSig C S U (X p)

/-- Parameterized family of smooth symmetric covariant 2-tensors on U. -/
def TensorFamily (n : ℕ) {P M : Type} [TopologicalSpace P]
    [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set M) (g : P → Tensors n M) : Prop :=
  (∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    ∀ p, Family (fun a => g a c) p x) ∧
  (∀ p, ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    ∀ i j, g p c x i j = g p c x j i) ∧
  (∀ p, ∀ c d : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U → c.val.symm x ∈ d.val.source →
    ∀ i j, g p c x i j =
      ∑ a, ∑ b, J c d x i a * J c d x j b * g p d (d.val (c.val.symm x)) a b)

/-! ### 4. Target Propositions for Objective 1: Global Algebraic Embeddings & Flat Pseudo-Euclidean Extensions -/

/-- Gromov p. 38 Remark (b): global algebraic smooth isometric immersion (and proper smooth
embedding whenever M embeds properly into ℝ^q) F(g) = (f + R_f(g - Φ(f)), R_f(g - Φ(f)))
into ℝ^{q, q} for every q > s_n (in particular q = s_n + 1) and every smooth symmetric 2-tensor g. -/
def GlobalAlgebraicEmbedding : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q), GoodSet n U ∧
      ∃ (inv : (M → R q) → Tensors n M → (M → R q)),
        (∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
          let F := splitAnsatz f (inv f (g - metric f))
          Immersion n F ∧ same (metricSig (splitSig q) F) g ∧
          (ProperEmbedding n f → ProperEmbedding n F)) ∧
        (∀ f₀ : M → R q, ProperEmbedding n f₀ →
          ∃ f ∈ U, ProperEmbedding n f ∧
            ∀ g : Tensors n M, SmoothTensor g →
              let F := splitAnsatz f (inv f (g - metric f))
              ProperEmbedding n F ∧ same (metricSig (splitSig q) F) g)

/-- Specialization of GlobalAlgebraicEmbedding to 4D Lorentzian spacetimes in ℝ^{11, 11}. -/
def Spacetime4DAlgebraicEmbedding : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R 4) M] [IsManifold 𝓘(ℝ, R 4) ∞ M],
    (∃ f₀ : M → R 11, ProperEmbedding 4 f₀) →
    ∃ (f : M → R 11) (inv : Tensors 4 M → (M → R 11)),
      ProperEmbedding 4 f ∧
      ∀ g : Tensors 4 M, SmoothTensor g → IsSpacetime4 g →
        let F := splitAnsatz f (inv (g - metric f))
        ProperEmbedding 4 F ∧ same (metricSig (splitSig 11) F) g

/-- Infinitesimal inversion for indefinite signature η on an open dense class U. -/
def InfinitesimalSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (U : Set (M → R q)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Set (Inputs n q a)) (r : Chart n M → Rule n q a b),
    (∀ c, IsOpen (Ω c) ∧ ContDiffOn ℝ ∞ (r c) (Ω c)) ∧
    (∀ X ∈ U, ∀ c, ∀ x ∈ c.val.target, (x, jet a (localMap X c) x) ∈ Ω c) ∧
    ∀ X ∈ U, ∀ h : Tensors n M, SmoothTensor h →
      ∃ Y : M → R q, SmoothMap n Y ∧ same (linearizedSig η X Y) h ∧
        ∀ c, ∀ x ∈ c.val.target,
          localMap Y c x = r c (x, jet a (localMap X c) x) (jet b (h c) x)

/-- De Leo smooth local openness for indefinite signature η. -/
def LocallyOpenSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (U : Set (M → R q)) : Prop :=
  ∀ X ∈ U, ∀ v : Window n M, ∃ w : Window n M, ∀ h : Tensors n M,
    SmoothTensor h → Close w (metricSig η X) h →
    ∃ Y ∈ U, Close v (localMap X) (localMap Y) ∧ same (metricSig η Y) h

/-- Parametric fixed-metric short homotopy lifting for signature η. -/
def LiftsSig {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (C : Cover n M) (S : MachineSig (n := n) η k) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P],
    ∀ (U V K : Set M), IsOpen U → IsOpen V → IsCompact K → K ⊆ V → V ⊆ U →
    ∀ (g : Tensors n M) (X : P → M → R q) (H : Time × P → M → R q),
    SectionsSig C S g U X → Maps n V H → (∀ a, SolvesSig η V g (H a)) →
    (∀ p, EqOn (H (0, p)) (X p) V) →
    ∃ (Y : Time × P → M → R q) (W D : Set M) (ε : Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      SectionsSig C S g U Y ∧ (∀ p, Y (0, p) = X p) ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ t ≤ ε, ∀ p, EqOn (Y (t, p)) (H (t, p)) W) ∧
      (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

/-- Joint Gromov 77 + De Leo openness + Parametric Lifting for all ℝ^{qp, qm} with qp + qm > s_n. -/
def ParametricPseudoEuclidean : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → slots n < qp + qm →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ (k : ℕ) (C : Cover n M) (S : MachineSig (n := n) (stdSig qp qm) k),
      GoodSet n (ClassOfSig C S) ∧
      InfinitesimalSig (stdSig qp qm) n (ClassOfSig C S) ∧
      LocallyOpenSig (stdSig qp qm) n (ClassOfSig C S) ∧
      LiftsSig C S

/-- Sharp nonexistence obstruction at qp + qm ≤ s_n for indefinite signature η. -/
def SharpObstructionPseudoEuclidean : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → qp + qm ≤ slots n →
  ∀ (O : Set (Space n)), IsOpen O → ∀ p : O,
  ∀ (X : O → Jet n (Fin (qp + qm)) ℝ),
    ¬∃ (D : Op n O (Fin (qp + qm)) (SymSlot n) ℝ)
       (R : Op n O (SymSlot n) (Fin (qp + qm)) ℝ),
      LinearizesSig (stdSig qp qm) X D ∧
      Prolonged (calculus p) D ∧ Prolonged (calculus p) R ∧
      ∀ z, Holonomic (calculus p) z → ∀ x i j,
        jetVariationSig (stdSig qp qm) (X x) (R x (z x)) i j = z x (Sym2.mk i j) 0

/-- Equal indefinite metric realization on an open set V. -/
def RealizesSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (X Y : M → R q) (V : Set M) : Prop :=
  ∀ (c : Chart n M) (x : R n), x ∈ c.val.target → c.val.symm x ∈ V →
    ContDiffAt ℝ ∞ (localMap Y c) x ∧ metricSig η Y c x = metricSig η X c x

/-- Local pseudo-orthogonal congruence Y = B X + c with B ∈ O(η), i.e., Bᵀ J_η B = J_η. -/
def CongruentSig {q : ℕ} (η : Sig q) {M : Type} [TopologicalSpace M]
    (X Y : M → R q) (p : M) : Prop :=
  ∃ (B : Matrix (Fin q) (Fin q) ℝ) (c : R q),
    Bᵀ * diagSig η * B = diagSig η ∧
    ∀ᶠ z in 𝓝 p, Y z = B *ᵥ X z + c

/-- Global pseudo-orthogonal congruence on a set O. -/
def GlobalCongruentSig {q : ℕ} (η : Sig q) {M : Type}
    (X Y : M → R q) (O : Set M) : Prop :=
  ∃ (B : Matrix (Fin q) (Fin q) ℝ) (c : R q),
    Bᵀ * diagSig η * B = diagSig η ∧
    ∀ z ∈ O, Y z = B *ᵥ X z + c

/-- Local Cartan rigidity in signature η. -/
def RigidSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (X : M → R q) : Prop :=
  ∀ (V : Set M), IsOpen V → ∀ Y : M → R q, RealizesSig η n X Y V →
    ∀ p ∈ V, CongruentSig η X Y p

/-- Global Cartan rigidity on connected open sets in signature η. -/
def GlobalRigidSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (X : M → R q) : Prop :=
  ∀ (V : Set M), IsOpen V → IsConnected V → ∀ Y : M → R q, RealizesSig η n X Y V →
    GlobalCongruentSig η X Y V

/-- Cartan rigidity (Gromov 76) in arbitrary constant indefinite targets ℝ^{qp, qm} at qp + qm < s_n. -/
def Cartan76PseudoEuclidean : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → qp + qm < slots n →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R (qp + qm)),
      RelativeGeneric n U ∧ ∀ X ∈ U, RigidSig (stdSig qp qm) n X ∧ GlobalRigidSig (stdSig qp qm) n X

/-! ### 5. Target Propositions for Objective 2: Lorentzian Lifting in 11D & Tangent Splitting -/

/-- Stable parametric short lifting for compact families of evolving metrics of fixed
signature (p, m) (including Lorentzian (n - 1, 1) and 4D spacetimes in ℝ^{10, 1}). -/
def EvolvingSignatureLifts {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (p m : ℕ) (hpm : p + m = n)
    (C : Cover n M) (S : MachineSig (n := n) η k) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P],
    ∀ (U V K : Set M), IsOpen U → IsOpen V → IsCompact K → K ⊆ V → V ⊆ U →
    ∀ (X : P → M → R q) (g : Time × P → Tensors n M),
      Maps n U X → (∀ a, RegularSig C S U (X a)) →
      (∀ a, HasSignatureOn p m hpm U (metricSig η (X a))) →
      TensorFamily n U g →
      (∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U → g (0, a) c x = metricSig η (X a) c x) →
      (∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U \ K →
        g a c x = metricSig η (X a.2) c x) →
      ∃ (Y : Time × P → M → R q) (D : Set M) (ε : Time),
        IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
        Maps n U Y ∧
        (∀ a, RegularSig C S U (Y a)) ∧
        (∀ a, HasSignatureOn p m hpm U (metricSig η (Y a))) ∧
        (∀ a, Y (0, a) = X a) ∧
        (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧
        (∀ t ≤ ε, ∀ a, SolvesSig η U (g (t, a)) (Y (t, a))) ∧
        (∀ a, (∀ t, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
          g (t, a) c x = metricSig η (X a) c x) → ∀ t, Y (t, a) = X a)

/-- Lorentzian lifting in 11 dimensions (n = 4, ℝ^{10, 1}) and arbitrary ℝ^{qp, qm} (qp + qm > s_n). -/
def LorentzianLifting : Prop :=
  ∀ (n qp qm p m : ℕ) (hpm : p + m = n), 0 < n → slots n < qp + qm →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ (k : ℕ) (C : Cover n M) (S : MachineSig (n := n) (stdSig qp qm) k),
      GoodSet n (ClassOfSig C S) ∧
      LiftsSig C S ∧
      EvolvingSignatureLifts p m hpm C S

/-- Infinitesimal bending equation for signature η on an open set O. -/
def BendsOnSig {q : ℕ} (η : Sig q) (n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M] (X V : M → R q) (O : Set M) : Prop :=
  ∀ (c : Chart n M) (x : R n), x ∈ c.val.target → c.val.symm x ∈ O →
    ContDiffAt ℝ ∞ (localMap V c) x ∧ linearizedSig η X V c x = 0

/-- Smooth global maps on M as an ℝ-submodule of M → R q. -/
def SmoothMapSubmodule (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Submodule ℝ (M → R q) where
  carrier := {V | SmoothMap n V}
  add_mem' h₁ h₂ c := (h₁ c).add (h₂ c)
  zero_mem' _ := contDiffOn_const
  smul_mem' r _ h c := (h c).const_smul r

/-- Smooth symmetric 2-tensors on M as an ℝ-submodule of Tensors n M. -/
def SmoothTensorSubmodule (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Submodule ℝ (Tensors n M) where
  carrier := {h | SmoothTensor h}
  add_mem' h₁ h₂ :=
    ⟨fun c => (h₁.1 c).add (h₂.1 c),
     fun c x hx i j => by simp [Pi.add_apply, h₁.2.1 c x hx i j, h₂.2.1 c x hx i j],
     fun c d x hx hd i j => by
       simp only [Pi.add_apply, h₁.2.2 c d x hx hd i j, h₂.2.2 c d x hx hd i j,
         mul_add, Finset.sum_add_distrib]⟩
  zero_mem' :=
    ⟨fun _ => contDiffOn_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  smul_mem' r _ h :=
    ⟨fun c => (h.1 c).const_smul r,
     fun c x hx i j => by simp [Pi.smul_apply, h.2.1 c x hx i j],
     fun c d x hx hd i j => by
       simp only [Pi.smul_apply, smul_eq_mul, h.2.2 c d x hx hd i j, Finset.mul_sum]
       refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring⟩

/-- Clean tangent variation splitting for a regular map X in signature η:
direct-sum decomposition V = R_X(L_X V) + (V - R_X(L_X V)) into metric-evolving lifts
and metric-preserving isometric bendings, with support preservation and short-time
nonlinear integration of both summands. -/
def TangentSplitting {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (X : M → R q) : Prop :=
  ∃ (inv : Tensors n M → (M → R q)),
    -- Linearity, well-definedness on chart targets, and smoothness of inv
    (∀ h₁ h₂, inv (h₁ + h₂) = inv h₁ + inv h₂) ∧
    (∀ a : ℝ, ∀ h, inv (a • h) = a • inv h) ∧
    (∀ h₁ h₂, same h₁ h₂ → inv h₁ = inv h₂) ∧
    (∀ h, SmoothTensor h → SmoothMap n (inv h)) ∧
    -- Right inverse property L_X (inv h) = h
    (∀ h, SmoothTensor h → same (linearizedSig η X (inv h)) h) ∧
    -- Locality / support preservation: if h = 0 on open O then inv h = 0 on O
    (∀ h, SmoothTensor h → ∀ O : Set M, IsOpen O →
      (∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ O → h c x = 0) → EqOn (inv h) 0 O) ∧
    -- Exact splitting of every smooth variation V = V_evol + V_bend
    (∀ V : M → R q, SmoothMap n V →
      let V_evol := inv (linearizedSig η X V)
      let V_bend := V - V_evol
      V = V_evol + V_bend ∧
      SmoothMap n V_evol ∧ SmoothMap n V_bend ∧
      same (linearizedSig (n := n) η X V_evol) (linearizedSig (n := n) η X V) ∧
      BendsOnSig η n X V_bend univ ∧
      -- Idempotence and mutual annihilation of projections
      inv (linearizedSig (n := n) η X V_evol) = V_evol ∧
      inv (linearizedSig (n := n) η X V_bend) = 0 ∧
      -- Support preservation for compactly supported variations
      (∀ K : Set M, IsClosed K → EqOn V 0 Kᶜ → EqOn V_evol 0 Kᶜ ∧ EqOn V_bend 0 Kᶜ))

/-- Full Objective 2 target: tangent variation splitting plus nonlinear short-time integration
of compactly supported metric-evolving lifts (with initial velocity inv h) and
metric-preserving isometric bendings (with initial velocity W ∈ ker L_X). -/
def LorentzianSplittingAndIntegration : Prop :=
  ∀ (n qp qm : ℕ), 0 < n → slots n < qp + qm →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ (k : ℕ) (C : Cover n M) (S : MachineSig (n := n) (stdSig qp qm) k),
      GoodSet n (ClassOfSig C S) ∧
      ∀ X ∈ ClassOfSig C S,
        ∃ (inv : Tensors n M → (M → R (qp + qm))),
          -- Clean linear splitting V = inv (L_X V) + (V - inv (L_X V))
          (∀ h₁ h₂, inv (h₁ + h₂) = inv h₁ + inv h₂) ∧
          (∀ a : ℝ, ∀ h, inv (a • h) = a • inv h) ∧
          (∀ h₁ h₂, same h₁ h₂ → inv h₁ = inv h₂) ∧
          (∀ h, SmoothTensor h → SmoothMap n (inv h)) ∧
          (∀ h, SmoothTensor h → same (linearizedSig (n := n) (stdSig qp qm) X (inv h)) h) ∧
          (∀ h, SmoothTensor h → ∀ O : Set M, IsOpen O →
            (∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ O → h c x = 0) → EqOn (inv h) 0 O) ∧
          (∀ V : M → R (qp + qm), SmoothMap n V →
            let V_evol := inv (linearizedSig (n := n) (stdSig qp qm) X V)
            let V_bend := V - V_evol
            V = V_evol + V_bend ∧
            SmoothMap n V_evol ∧ SmoothMap n V_bend ∧
            same (linearizedSig (n := n) (stdSig qp qm) X V_evol)
              (linearizedSig (n := n) (stdSig qp qm) X V) ∧
            BendsOnSig (stdSig qp qm) n X V_bend univ ∧
            inv (linearizedSig (n := n) (stdSig qp qm) X V_evol) = V_evol ∧
            inv (linearizedSig (n := n) (stdSig qp qm) X V_bend) = 0 ∧
            (∀ K : Set M, IsClosed K → EqOn V 0 Kᶜ → EqOn V_evol 0 Kᶜ ∧ EqOn V_bend 0 Kᶜ)) ∧
          -- Short-time nonlinear integration of compactly supported metric-evolving lifts (inv h)
          (∀ (h : Tensors n M) (K : Set M), SmoothTensor h → IsCompact K →
            (∀ c, ∀ x ∈ c.val.target, c.val.symm x ∉ K → h c x = 0) →
            ∃ (Y : ℝ → M → R (qp + qm)) (D : Set M) (ε : ℝ),
              IsCompact D ∧ 0 < ε ∧ Y 0 = X ∧
              (∀ t ∈ Set.Icc (-ε) ε, EqOn (Y t) X Dᶜ ∧ Y t ∈ ClassOfSig C S ∧
                same (metricSig (n := n) (stdSig qp qm) (Y t))
                  (metricSig (n := n) (stdSig qp qm) X + t • h)) ∧
              (∀ p : M, HasDerivAt (fun t : ℝ => Y t p) (inv h p) 0)) ∧
          -- Short-time nonlinear integration of compactly supported isometric bendings W ∈ ker L_X
          (∀ (W : M → R (qp + qm)) (K : Set M),
            SmoothMap n W → BendsOnSig (stdSig qp qm) n X W univ → IsCompact K → EqOn W 0 Kᶜ →
            ∃ (Z : ℝ → M → R (qp + qm)) (D : Set M) (ε : ℝ),
              IsCompact D ∧ 0 < ε ∧ Z 0 = X ∧
              (∀ t ∈ Set.Icc (-ε) ε, EqOn (Z t) X Dᶜ ∧ Z t ∈ ClassOfSig C S ∧
                same (metricSig (n := n) (stdSig qp qm) (Z t))
                  (metricSig (n := n) (stdSig qp qm) X)) ∧
              (∀ p : M, HasDerivAt (fun t : ℝ => Z t p) (W p) 0))

end Gromov.Lorentz
end
