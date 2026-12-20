module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import gromov.dimensions

@[expose] public section

/-!
Precise global targets A and B. These are propositions defined for later
proof, not declarations of theorems. All chart domains are open. Components
off a chart's target are ignored, including when comparing two tensors.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold

namespace Gromov.Targets

abbrev R (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

abbrev Chart (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :=
  ↥(atlas (R n) M)

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

abbrev Tensors (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :=
  Chart n M → R n → Mat n

def localMap (X : M → R q) (c : Chart n M) : R n → R q :=
  X ∘ c.val.symm

def SmoothMap (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∀ c : Chart n M, ContDiffOn ℝ ∞ (localMap X c) c.val.target

def Immersion (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  SmoothMap n X ∧ ∀ c : Chart n M, ∀ x ∈ c.val.target,
    Function.Injective (fderiv ℝ (localMap X c) x)

def basisVector (i : Fin n) : R n := Pi.single i 1

/-- Coordinate matrix of the derivative of the transition c → d. -/
def J (c d : Chart n M) (x : R n) (i a : Fin n) : ℝ :=
  fderiv ℝ (d.val ∘ c.val.symm) x (basisVector i) a

/-- Smooth symmetric covariant tensors, with the overlap law on each chart pair. -/
def SmoothTensor (h : Tensors n M) : Prop :=
  (∀ c, ContDiffOn ℝ ∞ (h c) c.val.target) ∧
  (∀ c, ∀ x ∈ c.val.target, ∀ i j, h c x i j = h c x j i) ∧
  ∀ c d, ∀ x ∈ c.val.target, c.val.symm x ∈ d.val.source → ∀ i j,
    h c x i j = ∑ a, ∑ b, J c d x i a * J c d x j b * h d (d.val (c.val.symm x)) a b

def same (g h : Tensors n M) : Prop := ∀ c, Set.EqOn (g c) (h c) c.val.target

def partialMap (X : M → R q) (c : Chart n M) (x : R n) (i : Fin n) : R q :=
  fderiv ℝ (localMap X c) x (basisVector i)

def metric (X : M → R q) : Tensors n M :=
  fun c x i j => ∑ r, partialMap X c x i r * partialMap X c x j r

def linearized (X Y : M → R q) : Tensors n M :=
  fun c x i j => ∑ r, (partialMap X c x i r * partialMap Y c x j r +
    partialMap X c x j r * partialMap Y c x i r)

/-- A finite collection of derivative orders, including degree zero. The
ambient spaces include nonsymmetric arrays. We evaluate formulas on actual jets. -/
abbrev Tower (n a : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (j : Fin (a+1)) → ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R n) F

def jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℕ) (f : R n → F) (x : R n) : Tower n a F :=
  fun j => iteratedFDeriv ℝ j.val f x

/-- One basis neighborhood in the strong Whitney topology, specified by a
locally finite countable family. Finite families can be padded by empty sets. -/
structure Window (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  order : ℕ
  chart : ℕ → Chart n M
  K : ℕ → Set M
  compact : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ (chart i).val.source
  localFinite : LocallyFinite K
  eps : ℕ → ℝ
  pos : ∀ i, 0 < eps i

def Close {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Window n M) (f g : Chart n M → R n → F) : Prop :=
  ∀ i, ∀ p ∈ w.K i,
    ‖jet w.order (f (w.chart i)) ((w.chart i).val p) -
      jet w.order (g (w.chart i)) ((w.chart i).val p)‖ < w.eps i

def GoodSet (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, Immersion n X) ∧
  (∀ X ∈ U, ∃ w : Window n M, ∀ Y, SmoothMap n Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  ∀ X, SmoothMap n X → ∀ w : Window n M, ∃ Y ∈ U, Close w (localMap X) (localMap Y)

abbrev Inputs (n q a : ℕ) := R n × Tower n a (R q)
abbrev Rule (n q a b : ℕ) := Inputs n q a → (Tower n b (Mat n) →L[ℝ] R q)

/-- Uniform finite orders. A common rule on each chart works simultaneously
for every X in U and every h. The output is a single smooth global variation.
Per-chart rules are defined on open neighborhoods of the realized jet inputs. -/
def Infinitesimal (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Set (Inputs n q a)) (r : Chart n M → Rule n q a b),
    (∀ c, IsOpen (Ω c) ∧ ContDiffOn ℝ ∞ (r c) (Ω c)) ∧
    (∀ X ∈ U, ∀ c, ∀ x ∈ c.val.target, (x, jet a (localMap X c) x) ∈ Ω c) ∧
    ∀ X ∈ U, ∀ h : Tensors n M, SmoothTensor h →
      ∃ Y : M → R q, SmoothMap n Y ∧ same (linearized X Y) h ∧
        ∀ c, ∀ x ∈ c.val.target,
          localMap Y c x = r c (x, jet a (localMap X c) x) (jet b (h c) x)

/-- A nonlinear metric equation for every sufficiently close smooth tensor. -/
def LocallyOpen (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  ∀ X ∈ U, ∀ v : Window n M, ∃ w : Window n M, ∀ h : Tensors n M,
    SmoothTensor h → Close w (metric X) h →
    ∃ Y ∈ U, Close v (localMap X) (localMap Y) ∧ same (metric Y) h

/-- Item 77 in Euclidean targets, in coordinate form. -/
def Microflexibility : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U

/-- The joint objective, with the same open dense set in both conclusions. -/
def Joint : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U ∧ LocallyOpen n U

end Gromov.Targets
end
