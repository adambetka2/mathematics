module

public import Gromov.Lorentz.Statement
public import Gromov.PartialResult
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Matrix Gromov.Targets Gromov.Nash Gromov.Lifting
  Gromov.Lorentz Gromov.Rigidity Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.EqualMetrics

def towerToSeries {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : Tower n k F) : FormalMultilinearSeries ℝ (R n) F :=
  fun m => if h : m ≤ k then z ⟨m, Nat.lt_succ_of_le h⟩ else 0

def jetComp {n q k : ℕ} (z : Tower n k (R q)) (ψ : Tower n k (R n)) : Tower n k (R q) :=
  fun i => (towerToSeries z).taylorComp (towerToSeries ψ) i.val

def OmegaInvLoc {n q k : ℕ} {η : Sig q} (S : MachineSig (n := n) η k) :
    Set (Tower n k (R q)) :=
  {z | ∃ φ : OpenPartialHomeomorph (R n) (R n),
    (0 : R n) ∈ φ.source ∧ φ 0 = 0 ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    jetComp z (jet k φ.symm 0) ∈ S.domain}

def RegularInv {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k) (U : Set M) (X : M → R q) : Prop :=
  ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    jet k (localMap X c) x ∈ OmegaInvLoc S

def ClassInv {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k) : Set (M → R q) :=
  {X : M → R q | SmoothMap n X ∧ RegularInv S univ X}

def SectionsInv {n q k : ℕ} {P M : Type} [TopologicalSpace P]
    [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (S : MachineSig (n := n) η k)
    (g : Tensors n M) (U : Set M) (X : P → M → R q) : Prop :=
  Maps n U X ∧ ∀ p, SolvesSig η U g (X p) ∧ RegularInv S U (X p)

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

def IsSubmersion {n n₀ : ℕ} {M M₀ : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M]
    [TopologicalSpace M₀] [ChartedSpace (R n₀) M₀]
    (p : M → M₀) : Prop :=
  ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R n₀) ∞ p ∧
  ∀ (c : Chart n M) (d : Chart n₀ M₀) (x : R n),
    x ∈ c.val.target → p (c.val.symm x) ∈ d.val.source →
    Function.Surjective (fderiv ℝ (d.val ∘ p ∘ c.val.symm) x)

def pullbackTensor {n n₀ : ℕ} {M M₀ : Type}
    [TopologicalSpace M] [ChartedSpace (R n) M]
    [TopologicalSpace M₀] [ChartedSpace (R n₀) M₀]
    (p : M → M₀) (g₀ : Tensors n₀ M₀) : Tensors n M :=
  fun c x i j =>
    let d : Chart n₀ M₀ := ⟨chartAt (R n₀) (p (c.val.symm x)), chart_mem_atlas _ _⟩
    let D := fderiv ℝ (d.val ∘ p ∘ c.val.symm) x
    ∑ a, ∑ b, D (basisVector i) a * D (basisVector j) b * g₀ d (d.val (p (c.val.symm x))) a b

def zeroTensor (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Tensors n M :=
  0

def IsIsotropic {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (U : Set M) (F : M → R q) : Prop :=
  SolvesSig η U (zeroTensor n M) F

structure LocalSolutionFamily {n q k : ℕ} {η : Sig q}
    (S : MachineSig (n := n) η k) (g : Tensors n (R n)) (A : Set (R n)) where
  radius : ℝ
  radius_pos : 0 < radius
  sec : R n → R n → R q
  smooth_family : ∀ y ∈ A, ∀ x ∈ Metric.ball y radius, Family sec y x
  solves : ∀ y ∈ A, SolvesSig η (Metric.ball y radius) g (sec y)
  regular : ∀ y ∈ A, RegularInv S (Metric.ball y radius) (sec y)

def stdCube (n k : ℕ) : Set (R n) :=
  {x : R n | (∀ i : Fin n, i.val < k → x i ∈ Set.Icc (0 : ℝ) 1) ∧
             (∀ i : Fin n, k ≤ i.val → x i = 0)}

def IsVerticalShift {n : ℕ} (_hn : 0 < n) (h : R n → R n) : Prop :=
  ∃ φ : R n → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ x, h x = fun i => if i.val + 1 = n then x i + φ x else x i) ∧
    Function.Bijective h ∧ ContDiff ℝ ∞ (Function.invFun h)

def IsSubmersionMetricRn {n : ℕ} (hn : 0 < n) (g : Tensors n (R n)) : Prop :=
  ∃ g₀ : Tensors (n - 1) (R (n - 1)),
    SmoothTensor g₀ ∧
    same g (pullbackTensor (fun x : R n => fun i : Fin (n - 1) => x ⟨i.val, by omega⟩) g₀)

def openSlab (n : ℕ) : Set (R n) :=
  {x : R n | ∀ i : Fin n, i.val + 1 < n → x i ∈ Set.Ioo (0 : ℝ) 1}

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

def EqualMetric {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f₁ f₂ : M → R q) : Prop :=
  same (metric (n := n) f₁) (metric (n := n) f₂)

def C0ApproxEqualMetricOn {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (K : Set M) (f₁₀ f₂₀ : M → R q) (ε : ℝ) : Prop :=
  ∃ f₁ f₂ : M → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧ EqualMetric (n := n) f₁ f₂ ∧
    ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε

def C0ApproxEqualMetricImmOn {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (K : Set M) (f₁₀ f₂₀ : M → R q) (ε : ℝ) : Prop :=
  ∃ f₁ f₂ : M → R q, SmoothMap n f₁ ∧ SmoothMap n f₂ ∧
    Immersion n (pairMap f₁ f₂) ∧ EqualMetric (n := n) f₁ f₂ ∧
    ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε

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

def Gromov78ViaMicroextension : Prop :=
  ∀ (n q : ℕ), 0 < n → slots (n + 1) < q →
    ∀ (f₁₀ f₂₀ : R n → R q) (ε : ℝ),
      Continuous f₁₀ → Continuous f₂₀ → 0 < ε →
      C0ApproxEqualMetricImmOn (n := n) {x : R n | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} f₁₀ f₂₀ ε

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
