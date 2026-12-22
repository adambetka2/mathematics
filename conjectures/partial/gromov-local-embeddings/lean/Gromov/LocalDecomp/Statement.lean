module

public import Gromov.LocalDecomp.Torus
public import Gromov.Denominator
public import Gromov.Localized
public import Gromov.Joint
public import Gromov.Lower

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology Gromov.Targets Gromov.Universal Gromov.Nash

namespace Gromov.LocalDecomp

def RegularFlatGerm (n q : ℕ) : Prop :=
  ∃ (f₀ : R n → R q) (r₀ : ℝ), 0 < r₀ ∧
    ContDiff ℝ ∞ f₀ ∧
    (∀ x ∈ closedBall (0 : R n) r₀, phi f₀ x = Torus.flatMetric n) ∧
    ∃ (k : ℕ) (S : Machine n q k), ∀ x ∈ closedBall (0 : R n) r₀, jet k f₀ x ∈ S.domain

def UniversalRegularFlatGerm (n q : ℕ) : Prop :=
  ∃ b ∈ coeffs n q (limit n), b ∈ ideal n q ∧
    (∀ p : Point n q ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit n))) ∧
    ∃ (f₀ : R n → R q) (r₀ : ℝ), 0 < r₀ ∧
      ContDiff ℝ ∞ f₀ ∧
      (∀ x ∈ closedBall (0 : R n) r₀, phi f₀ x = Torus.flatMetric n) ∧
      ∀ x ∈ closedBall (0 : R n) r₀, denom b (limit n) (jet (limit n) f₀ x) ≠ 0

def SymmetricGermAt {n : ℕ} (g : R n → Mat n) (x₀ : R n) : Prop :=
  (∃ U : Set (R n), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ g U) ∧
    ∀ᶠ x in 𝓝 x₀, ∀ i j, g x i j = g x j i

def RiemannianAt {n : ℕ} (g : R n → Mat n) (x₀ : R n) : Prop :=
  SymmetricGermAt g x₀ ∧
    ∀ v : R n, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * g x₀ i j

def LocalIsometricEmbedding {n : ℕ} (g : R n → Mat n) (q : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : R n → R q,
    ContDiff ℝ ∞ f ∧
    Set.InjOn f (ball (0 : R n) r) ∧
    (∀ x ∈ ball (0 : R n) r, Function.Injective (fderiv ℝ f x)) ∧
    ∀ x ∈ ball (0 : R n) r, phi f x = g x

def signature (p m : ℕ) : Fin (p + m) → ℝ :=
  fun r => if r.val < p then 1 else -1

def pseudoPhi {n : ℕ} (p m : ℕ) (f : R n → R (p + m)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin (p + m),
    signature p m r * fderiv ℝ f x (basisVector i) r * fderiv ℝ f x (basisVector j) r

def pseudoMetric {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (p m : ℕ) (X : M → R (p + m)) : Tensors n M :=
  fun c x i j => ∑ r : Fin (p + m),
    signature p m r * partialMap X c x i r * partialMap X c x j r

def pseudoFlatMatrix (p m : ℕ) : Mat (p + m) :=
  fun i j => if i = j then signature p m i else 0

def PseudoRiemannianAt {p m : ℕ} (g : R (p + m) → Mat (p + m)) (x₀ : R (p + m)) : Prop :=
  SymmetricGermAt g x₀ ∧
    ∃ A : R (p + m) ≃L[ℝ] R (p + m),
      ∀ i j, ∑ a, ∑ b, A (basisVector i) a * A (basisVector j) b * g x₀ a b =
        pseudoFlatMatrix p m i j

def LocalPseudoEmbedding {n : ℕ} (g : R n → Mat n) (q_plus q_minus : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : R n → R (q_plus + q_minus),
    ContDiff ℝ ∞ f ∧
    Set.InjOn f (ball (0 : R n) r) ∧
    (∀ x ∈ ball (0 : R n) r, Function.Injective (fderiv ℝ f x)) ∧
    ∀ x ∈ ball (0 : R n) r, pseudoPhi q_plus q_minus f x = g x

def GlobalPseudoImmersion {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (g : Tensors n M) (q_plus q_minus : ℕ) : Prop :=
  ∃ f : M → R (q_plus + q_minus),
    Immersion n f ∧ same (pseudoMetric q_plus q_minus f) g

def RegularPseudoFlatGerm (p m q_plus q_minus : ℕ) : Prop :=
  ∃ (f₀ : R (p + m) → R (q_plus + q_minus)) (r₀ : ℝ), 0 < r₀ ∧
    ContDiff ℝ ∞ f₀ ∧
    (∀ x ∈ closedBall (0 : R (p + m)) r₀, pseudoPhi q_plus q_minus f₀ x = pseudoFlatMatrix p m) ∧
    ∃ (k : ℕ) (S : Machine (p + m) (q_plus + q_minus) k),
      ∀ x ∈ closedBall (0 : R (p + m)) r₀, jet k f₀ x ∈ S.domain

def adjointOp {n q : ℕ} (f : R n → R q) (E : R n → Mat n) (x : R n) (r : Fin q) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i)

def AdjointKernel {n q : ℕ} (f : R n → R q) (E : R n → Mat n) : Prop :=
  ContDiff ℝ ∞ E ∧
    (∀ x i j, E x i j = E x j i) ∧
    (∃ x, E x ≠ 0) ∧
    ∀ x r, adjointOp f E x r = 0

def PeriodicAdjointKernel {n q : ℕ} (f : R n → R q) (E : R n → Mat n) : Prop :=
  AdjointKernel f E ∧ Torus.Periodic E

structure CylindricalData (m : ℕ) where
  Q : Matrix (Fin m) (Fin m) ℝ
  ortho : Qᵀ * Q = 1
  γ : ℝ → R 2
  smooth : ContDiff ℝ ∞ γ
  unitSpeed : ∀ s, (deriv (fun t => γ t 0) s) ^ 2 + (deriv (fun t => γ t 1) s) ^ 2 = 1

def cylindricalMap {m : ℕ} (hm : 0 < m) (C : CylindricalData m) (w : R m) : R (m + 1) :=
  let u := C.Q *ᵥ w
  fun r =>
    if h0 : r.val = 0 then C.γ (u ⟨0, hm⟩) 0
    else if h1 : r.val = 1 then C.γ (u ⟨0, hm⟩) 1
    else u ⟨r.val - 1, by omega⟩

def RegularFlatTorusImmersion (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  SmoothMap n f₀ ∧
    same (metric f₀) (Torus.flatTorusMetric n) ∧
    ∃ (k : ℕ) (S : Machine n q k),
      ∀ c : Chart n (Torus n), ∀ x ∈ c.val.target, jet k (localMap f₀ c) x ∈ S.domain

def UniversalRegularFlatTorus (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  ∃ b ∈ coeffs n q (limit n), b ∈ ideal n q ∧
    (∀ p : Point n q ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit n))) ∧
    SmoothMap n f₀ ∧
    same (metric f₀) (Torus.flatTorusMetric n) ∧
    ∀ c : Chart n (Torus n), ∀ x ∈ c.val.target,
      denom b (limit n) (jet (limit n) (localMap f₀ c) x) ≠ 0

def TorusPerturbationProperty (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  ∀ v : Window n (Torus n), ∃ w : Window n (Torus n),
    ∀ h : Tensors n (Torus n), SmoothTensor h → Close w (Torus.flatTorusMetric n) h →
      ∃ Y : Torus n → R q, Immersion n Y ∧
        Close v (localMap f₀) (localMap Y) ∧ same (metric Y) h

def localScalar {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (u : M → ℝ) (c : Chart n M) : R n → ℝ :=
  u ∘ c.val.symm

def conformalMetric {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f : M → R q) (u : M → ℝ) : Tensors n M :=
  fun c x => Real.exp (-2 * u (c.val.symm x)) • metric f c x

def conformalLinearized {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f V : M → R q) (u σ : M → ℝ) : Tensors n M :=
  fun c x => Real.exp (-2 * u (c.val.symm x)) •
    (linearized f V c x - (2 * σ (c.val.symm x)) • metric f c x)

def RelativeGeneric (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {q : ℕ} (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, Immersion n X) ∧
  (∀ X ∈ U, ∃ w : Window n M, ∀ Y, Immersion n Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  ∀ X, Immersion n X → ∀ w : Window n M, ∃ Y ∈ U, Close w (localMap X) (localMap Y)

abbrev ConfRule (n q a b : ℕ) := Inputs n q a → (Tower n b (Mat n) →L[ℝ] (R q × ℝ))

def ConformalInfinitesimal (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {q : ℕ} (U : Set (M → R q)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Set (Inputs n q a)) (r : Chart n M → ConfRule n q a b),
    (∀ c, IsOpen (Ω c) ∧ ContDiffOn ℝ ∞ (r c) (Ω c)) ∧
    (∀ X ∈ U, ∀ c, ∀ x ∈ c.val.target, (x, jet a (localMap X c) x) ∈ Ω c) ∧
    ∀ X ∈ U, ∀ h : Tensors n M, SmoothTensor h →
      ∃ (V : M → R q) (σ : M → ℝ),
        SmoothMap n V ∧ SmoothScalar n σ ∧
        same (conformalLinearized X V (fun _ => 0) σ) h ∧
        ∀ c, ∀ x ∈ c.val.target,
          (localMap V c x, localScalar σ c x) =
            r c (x, jet a (localMap X c) x) (jet b (h c) x)

def ConformalLocallyOpen (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {q : ℕ} (U : Set (M → R q)) : Prop :=
  ∀ X ∈ U, ∀ u : M → ℝ, SmoothScalar n u → ∀ v₁ v₂ : Window n M,
    ∃ w : Window n M, ∀ h : Tensors n M, SmoothTensor h →
      Close w (conformalMetric X u) h →
      ∃ (Y : M → R q) (u' : M → ℝ),
        Y ∈ U ∧ SmoothScalar n u' ∧
        Close v₁ (localMap X) (localMap Y) ∧
        Close v₂ (localScalar u) (localScalar u') ∧
        same (conformalMetric Y u') h

def GenericConformalInversionAndOpenness (n q : ℕ) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q),
      RelativeGeneric n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U

def conformalLinearChart {n q : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} (p : O)
    (X V : Fin q → O → ℝ) (σ : O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  Gromov.Jets.RealChart.linearMetric p X V x i j -
    2 * σ x * ∑ r : Fin q,
      Gromov.Jets.RealChart.partialD p i (X r) x *
      Gromov.Jets.RealChart.partialD p j (X r) x

def WeightedPullbackDecomp {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (g : Tensors n M) (p : ℕ) (qs : Fin p → ℕ) : Prop :=
  ∃ (ψ : Fin p → M → ℝ) (f : (ν : Fin p) → M → R (qs ν)),
    (∀ ν, SmoothScalar n (ψ ν)) ∧
    (∀ ν, SmoothMap n (f ν)) ∧
    ∀ c : Chart n M, ∀ x ∈ c.val.target,
      g c x = ∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 • metric (f ν) c x

def LocalWeightedPullbackDecomp {n : ℕ} (g : R n → Mat n) (p : ℕ) (qs : Fin p → ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∃ (ψ : Fin p → R n → ℝ) (f : (ν : Fin p) → R n → R (qs ν)),
      (∀ ν, ContDiff ℝ ∞ (ψ ν)) ∧
      (∀ ν, ContDiff ℝ ∞ (f ν)) ∧
      ∀ x ∈ ball (0 : R n) r,
        g x = ∑ ν : Fin p, (ψ ν x) ^ 2 • phi (f ν) x

end Gromov.LocalDecomp
end
