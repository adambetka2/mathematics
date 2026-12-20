module

public import gromov.local_decomp.torus
public import gromov.denominator
public import gromov.localized
public import gromov.joint
public import gromov.lower

@[expose] public section

/-!
Definitions and target propositions for the `local-and-decomp` module:
1. Regular flat germs & local `C^∞` isometric / pseudo-Riemannian embeddings
   (Gromov p. 47).
2. Gromov's `T^3 ⊂ ℝ^6 ⊂ ℝ^7` (and `T^n ⊂ ℝ^{s_n+1}`) flat torus perturbation
   problem (Gromov Item 4, p. 5).
3. Conformal immersions (`f*δ = e^{2u} g`, sharp threshold `q ≥ s_n`) and
   Gromov 75 weighted pullback metric decompositions (`g = ∑ ψ_ν^2 f_ν*δ`, p. 68).

This file contains definitions and statement propositions only. All definitions
are independently audited against Mathlib in `statement_audit.lean` before any
main theorems are proved.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology Gromov.Targets Gromov.Universal Gromov.Nash

namespace Gromov.LocalDecomp

-- ============================================================================
-- Section 1: Regular Flat Germs & Local Isometric / Pseudo-Riemannian Embeddings
-- ============================================================================

/-- A flat smooth isometric germ `f₀ : (Bⁿ, δ) → ℝ^q` equipped with a
translation-invariant linear differential right inverse `S : Machine n q k`
whose open jet domain covers `closedBall 0 r₀`. -/
def RegularFlatGerm (n q : ℕ) : Prop :=
  ∃ (f₀ : R n → R q) (r₀ : ℝ), 0 < r₀ ∧
    ContDiff ℝ ∞ f₀ ∧
    (∀ x ∈ closedBall (0 : R n) r₀, phi f₀ x = Torus.flatMetric n) ∧
    ∃ (k : ℕ) (S : Machine n q k), ∀ x ∈ closedBall (0 : R n) r₀, jet k f₀ x ∈ S.domain

/-- A flat smooth isometric germ `f₀ : (Bⁿ, δ) → ℝ^q` avoiding the universal
real denominator `{b(j^L f₀) = 0}` from `Gromov.Universal.denominator`
(at order `L = limit n`). -/
def UniversalRegularFlatGerm (n q : ℕ) : Prop :=
  ∃ b ∈ coeffs n q (limit n), b ∈ ideal n q ∧
    (∀ p : Point n q ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit n))) ∧
    ∃ (f₀ : R n → R q) (r₀ : ℝ), 0 < r₀ ∧
      ContDiff ℝ ∞ f₀ ∧
      (∀ x ∈ closedBall (0 : R n) r₀, phi f₀ x = Torus.flatMetric n) ∧
      ∀ x ∈ closedBall (0 : R n) r₀, denom b (limit n) (jet (limit n) f₀ x) ≠ 0

/-- A smooth symmetric 2-tensor germ at `x₀`: `C^∞` on an open neighborhood of
`x₀` and symmetric near `x₀` (no positivity or curvature assumptions; includes
indefinite, degenerate, and flat tensors). -/
def SymmetricGermAt {n : ℕ} (g : R n → Mat n) (x₀ : R n) : Prop :=
  (∃ U : Set (R n), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ g U) ∧
    ∀ᶠ x in 𝓝 x₀, ∀ i j, g x i j = g x j i

/-- A smooth Riemannian metric germ at `x₀` (no curvature nondegeneracy
assumption; includes degenerate or vanishing curvature). -/
def RiemannianAt {n : ℕ} (g : R n → Mat n) (x₀ : R n) : Prop :=
  SymmetricGermAt g x₀ ∧
    ∀ v : R n, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * g x₀ i j

/-- Local `C^∞` isometric embedding of a metric germ `g` near `0 ∈ ℝⁿ` into
Euclidean space `ℝ^q` (injective smooth immersion inducing `g` on a ball). -/
def LocalIsometricEmbedding {n : ℕ} (g : R n → Mat n) (q : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : R n → R q,
    ContDiff ℝ ∞ f ∧
    Set.InjOn f (ball (0 : R n) r) ∧
    (∀ x ∈ ball (0 : R n) r, Function.Injective (fderiv ℝ f x)) ∧
    ∀ x ∈ ball (0 : R n) r, phi f x = g x

/-- Diagonal signature vector `(+1, …, +1, -1, …, -1)` on `ℝ^{p + m}`. -/
def signature (p m : ℕ) : Fin (p + m) → ℝ :=
  fun r => if r.val < p then 1 else -1

/-- Pullback of the pseudo-Euclidean inner product of signature `(p, m)` along
a map `f : ℝⁿ → ℝ^{p + m}`. -/
def pseudoPhi {n : ℕ} (p m : ℕ) (f : R n → R (p + m)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin (p + m),
    signature p m r * fderiv ℝ f x (basisVector i) r * fderiv ℝ f x (basisVector j) r

/-- Pullback of the pseudo-Euclidean metric of signature `(p, m)` on a manifold `M`. -/
def pseudoMetric {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (p m : ℕ) (X : M → R (p + m)) : Tensors n M :=
  fun c x i j => ∑ r : Fin (p + m),
    signature p m r * partialMap X c x i r * partialMap X c x j r

/-- Standard flat pseudo-Riemannian metric matrix of signature `(p, m)`. -/
def pseudoFlatMatrix (p m : ℕ) : Mat (p + m) :=
  fun i j => if i = j then signature p m i else 0

/-- A smooth pseudo-Riemannian metric germ of signature `(p, m)` at `x₀`:
smooth, symmetric near `x₀`, and congruent to `pseudoFlatMatrix p m` at `x₀`. -/
def PseudoRiemannianAt {p m : ℕ} (g : R (p + m) → Mat (p + m)) (x₀ : R (p + m)) : Prop :=
  SymmetricGermAt g x₀ ∧
    ∃ A : R (p + m) ≃L[ℝ] R (p + m),
      ∀ i j, ∑ a, ∑ b, A (basisVector i) a * A (basisVector j) b * g x₀ a b =
        pseudoFlatMatrix p m i j

/-- Local `C^∞` pseudo-Riemannian isometric embedding of a symmetric tensor germ `g`
near `0 ∈ ℝⁿ` into pseudo-Euclidean space `ℝ^{q₊, q₋}`. -/
def LocalPseudoEmbedding {n : ℕ} (g : R n → Mat n) (q_plus q_minus : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : R n → R (q_plus + q_minus),
    ContDiff ℝ ∞ f ∧
    Set.InjOn f (ball (0 : R n) r) ∧
    (∀ x ∈ ball (0 : R n) r, Function.Injective (fderiv ℝ f x)) ∧
    ∀ x ∈ ball (0 : R n) r, pseudoPhi q_plus q_minus f x = g x

/-- Global `C^∞` pseudo-Riemannian isometric immersion of a symmetric 2-tensor `g`
on a smooth manifold `M` into `ℝ^{q₊, q₋}`. -/
def GlobalPseudoImmersion {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (g : Tensors n M) (q_plus q_minus : ℕ) : Prop :=
  ∃ f : M → R (q_plus + q_minus),
    Immersion n f ∧ same (pseudoMetric q_plus q_minus f) g

/-- Regular flat pseudo-Riemannian germ `(B^{p+m}, δ_{p,m}) → ℝ^{q₊, q₋}`.
Note that the linearized pseudo-Euclidean operator satisfies
`L_{f₀, η}(V) = L_{f₀}(η • V)`, so a Euclidean `Machine` directly yields a
pseudo-Euclidean linear right inverse via sign multiplication. -/
def RegularPseudoFlatGerm (p m q_plus q_minus : ℕ) : Prop :=
  ∃ (f₀ : R (p + m) → R (q_plus + q_minus)) (r₀ : ℝ), 0 < r₀ ∧
    ContDiff ℝ ∞ f₀ ∧
    (∀ x ∈ closedBall (0 : R (p + m)) r₀, pseudoPhi q_plus q_minus f₀ x = pseudoFlatMatrix p m) ∧
    ∃ (k : ℕ) (S : Machine (p + m) (q_plus + q_minus) k),
      ∀ x ∈ closedBall (0 : R (p + m)) r₀, jet k f₀ x ∈ S.domain

-- ============================================================================
-- Section 2: Gromov's Flat Torus Perturbation Problem (Item 4, p. 5)
-- ============================================================================

/-- Formal adjoint `L_f*(E)` of the linearized metric operator at `f : ℝⁿ → ℝ^q`,
evaluated on a symmetric `(2, 0)`-tensor `E : ℝⁿ → Mat n`:
`L_f*(E)_r(x) = ∑_{i, j} ∂_i (E^{ij} ∂_j f_r)(x)`. -/
def adjointOp {n q : ℕ} (f : R n → R q) (E : R n → Mat n) (x : R n) (r : Fin q) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x (basisVector i)

/-- A nontrivial smooth symmetric kernel element of the formal adjoint `L_f*`. -/
def AdjointKernel {n q : ℕ} (f : R n → R q) (E : R n → Mat n) : Prop :=
  ContDiff ℝ ∞ E ∧
    (∀ x i j, E x i j = E x j i) ∧
    (∃ x, E x ≠ 0) ∧
    ∀ x r, adjointOp f E x r = 0

/-- A nontrivial smooth `2π`-periodic symmetric kernel element of `L_f*`. -/
def PeriodicAdjointKernel {n q : ℕ} (f : R n → R q) (E : R n → Mat n) : Prop :=
  AdjointKernel f E ∧ Torus.Periodic E

/-- A cylindrical isometric bending `ℝ^m → ℝ^{m+1}` along a unit vector `v ∈ ℝ^m`
using a unit-speed plane curve `γ : ℝ → ℝ²`. Specifically, given an orthogonal
frame `(v, e₁, …, e_{m-1})` of `ℝ^m`, it bends the `v`-coordinate along `γ`
and leaves the orthogonal hyperplane unchanged. -/
structure CylindricalData (m : ℕ) where
  Q : Matrix (Fin m) (Fin m) ℝ
  ortho : Qᵀ * Q = 1
  γ : ℝ → R 2
  smooth : ContDiff ℝ ∞ γ
  unitSpeed : ∀ s, (deriv (fun t => γ t 0) s) ^ 2 + (deriv (fun t => γ t 1) s) ^ 2 = 1

/-- The cylindrical isometric immersion `ℝ^m → ℝ^{m+1}` induced by `C : CylindricalData m`. -/
def cylindricalMap {m : ℕ} (hm : 0 < m) (C : CylindricalData m) (w : R m) : R (m + 1) :=
  let u := C.Q *ᵥ w
  fun r =>
    if h0 : r.val = 0 then C.γ (u ⟨0, hm⟩) 0
    else if h1 : r.val = 1 then C.γ (u ⟨0, hm⟩) 1
    else u ⟨r.val - 1, by omega⟩

/-- A smooth flat isometric immersion `f₀ : Tⁿ → ℝ^q` equipped with a global
translation-invariant linear differential right inverse `Machine n q k` covering
every angular chart of `Tⁿ`. -/
def RegularFlatTorusImmersion (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  SmoothMap n f₀ ∧
    same (metric f₀) (Torus.flatTorusMetric n) ∧
    ∃ (k : ℕ) (S : Machine n q k),
      ∀ c : Chart n (Torus n), ∀ x ∈ c.val.target, jet k (localMap f₀ c) x ∈ S.domain

/-- A smooth flat isometric immersion `f₀ : Tⁿ → ℝ^q` avoiding the universal
denominator `{b(j^L f₀) = 0}` from `Gromov.Universal.denominator` at every
point of `Tⁿ`. -/
def UniversalRegularFlatTorus (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  ∃ b ∈ coeffs n q (limit n), b ∈ ideal n q ∧
    (∀ p : Point n q ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit n))) ∧
    SmoothMap n f₀ ∧
    same (metric f₀) (Torus.flatTorusMetric n) ∧
    ∀ c : Chart n (Torus n), ∀ x ∈ c.val.target,
      denom b (limit n) (jet (limit n) (localMap f₀ c) x) ≠ 0

/-- The small-perturbation realization property around a flat immersion `f₀ : Tⁿ → ℝ^q`:
every sufficiently `C^∞`-small smooth perturbation `h` of the flat metric on `Tⁿ`
is induced smoothly by an immersion `Y : Tⁿ → ℝ^q` arbitrarily close to `f₀`. -/
def TorusPerturbationProperty (n q : ℕ) (f₀ : Torus n → R q) : Prop :=
  ∀ v : Window n (Torus n), ∃ w : Window n (Torus n),
    ∀ h : Tensors n (Torus n), SmoothTensor h → Close w (Torus.flatTorusMetric n) h →
      ∃ Y : Torus n → R q, Immersion n Y ∧
        Close v (localMap f₀) (localMap Y) ∧ same (metric Y) h

-- ============================================================================
-- Section 3: Conformal Immersions (q ≥ s_n) & Gromov 75 Metric Decomposition
-- ============================================================================

-- `SmoothScalar` is inherited directly from `Gromov.Targets.SmoothScalar` (in `Gromov.Spread`).

/-- Local chart expression of a scalar function `u : M → ℝ`. -/
def localScalar {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (u : M → ℝ) (c : Chart n M) : R n → ℝ :=
  u ∘ c.val.symm

/-- The conformally rescaled pullback metric `e^{-2u} f*δ`. Thus
`same (conformalMetric f u) g` expresses the exact conformal immersion equation
`f*δ = e^{2u} g`. -/
def conformalMetric {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f : M → R q) (u : M → ℝ) : Tensors n M :=
  fun c x => Real.exp (-2 * u (c.val.symm x)) • metric f c x

/-- First variation of `conformalMetric (f + t • V) (u + t • σ)` at `t = 0`:
`e^{-2u} (L_f(V) - 2 σ Φ(f))`. -/
def conformalLinearized {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (f V : M → R q) (u σ : M → ℝ) : Tensors n M :=
  fun c x => Real.exp (-2 * u (c.val.symm x)) •
    (linearized f V c x - (2 * σ (c.val.symm x)) • metric f c x)

/-- Open and dense inside the space of smooth immersions `Immersion n`
(the natural genericity notion when `q < 2n`, e.g., `q = s_n` for `n = 1, 2`;
for `q ≥ 2n` we also establish full `GoodSet` density in all smooth maps). -/
def RelativeGeneric (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {q : ℕ} (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, Immersion n X) ∧
  (∀ X ∈ U, ∃ w : Window n M, ∀ Y, Immersion n Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  ∀ X, Immersion n X → ∀ w : Window n M, ∃ Y ∈ U, Close w (localMap X) (localMap Y)

/-- A chartwise conformal differential right-inverse rule outputting `(V, σ) ∈ ℝ^q × ℝ`. -/
abbrev ConfRule (n q a b : ℕ) := Inputs n q a → (Tower n b (Mat n) →L[ℝ] (R q × ℝ))

/-- Uniform finite-order smooth conformal differential right inverse on `U`:
for every `X ∈ U` and every smooth symmetric 2-tensor `h`, produces `(V, σ)`
solving `L_X(V) - 2 σ Φ(X) = h` via a smooth rule of uniform finite orders `(a, b)`. -/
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

/-- Smooth local conformal openness on `U`: near every `(X, u)` with `X ∈ U`
and smooth `u : M → ℝ`, every smooth symmetric 2-tensor `h` sufficiently close
to `e^{-2u} X*δ` is realized as `e^{-2u'} Y*δ` with `(Y, u')` close to `(X, u)`. -/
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

/-- Global sharp conformal inversion and openness predicate at dimensions `(n, q)`.
Note that when `q < 2n` (`n = 1, 2` at `q = s_n`), genericity is relative to
smooth immersions (since immersions are not dense in all smooth maps); when
`n ≥ 3` or `s_n < q`, we also prove full `GoodSet` density in all smooth maps. -/
def GenericConformalInversionAndOpenness (n q : ℕ) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ U : Set (M → R q),
      RelativeGeneric n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U

/-- Chartwise conformal linearized metric operator for the sharp lower-bound test
(`q < s_n` obstruction, using `Gromov.Jets.RealChart` with zero genericity assumptions). -/
def conformalLinearChart {n q : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} (p : O)
    (X V : Fin q → O → ℝ) (σ : O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  Gromov.Jets.RealChart.linearMetric p X V x i j -
    2 * σ x * ∑ r : Fin q,
      Gromov.Jets.RealChart.partialD p i (X r) x *
      Gromov.Jets.RealChart.partialD p j (X r) x

/-- Gromov 75 (p. 68): global weighted pullback metric decomposition
`g = ∑_{ν = 0}^{p - 1} ψ_ν^2 f_ν*δ` on a smooth manifold `M`, with `ψ_ν` smooth
real functions and `f_ν : M → ℝ^{q_ν}` smooth maps. -/
def WeightedPullbackDecomp {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (g : Tensors n M) (p : ℕ) (qs : Fin p → ℕ) : Prop :=
  ∃ (ψ : Fin p → M → ℝ) (f : (ν : Fin p) → M → R (qs ν)),
    (∀ ν, SmoothScalar n (ψ ν)) ∧
    (∀ ν, SmoothMap n (f ν)) ∧
    ∀ c : Chart n M, ∀ x ∈ c.val.target,
      g c x = ∑ ν : Fin p, (ψ ν (c.val.symm x)) ^ 2 • metric (f ν) c x

/-- Local weighted pullback metric decomposition `g = ∑_{ν = 0}^{p - 1} ψ_ν^2 f_ν*δ`
on a ball `ball 0 r` (`r > 0`) around `0 ∈ ℝⁿ`. -/
def LocalWeightedPullbackDecomp {n : ℕ} (g : R n → Mat n) (p : ℕ) (qs : Fin p → ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∃ (ψ : Fin p → R n → ℝ) (f : (ν : Fin p) → R n → R (qs ν)),
      (∀ ν, ContDiff ℝ ∞ (ψ ν)) ∧
      (∀ ν, ContDiff ℝ ∞ (f ν)) ∧
      ∀ x ∈ ball (0 : R n) r,
        g x = ∑ ν : Fin p, (ψ ν x) ^ 2 • phi (f ν) x

end Gromov.LocalDecomp
end
