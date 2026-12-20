module

public import gromov.targets
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! Cartan rigidity in item 76. The second realization may have an arbitrary open domain and need not be close or generic. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def RelativeGeneric (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, Immersion n X) ∧
  (∀ X ∈ U, ∃ w : Window n M, ∀ Y, Immersion n Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  ∀ X, Immersion n X → ∀ w : Window n M, ∃ Y ∈ U, Close w (localMap X) (localMap Y)

/-- Values of Y off V play no role. -/
def Realizes (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X Y : M → R q) (V : Set M) : Prop :=
  ∀ (c : Chart n M) (x : R n), x ∈ c.val.target → c.val.symm x ∈ V →
    ContDiffAt ℝ ∞ (localMap Y c) x ∧ metric Y c x = metric X c x

def Congruent (X Y : M → R q) (p : M) : Prop :=
  ∃ (B : Matrix (Fin q) (Fin q) ℝ) (c : R q), Bᵀ * B = 1 ∧
    ∀ᶠ z in 𝓝 p, Y z = B *ᵥ X z + c

def Rigid (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∀ (V : Set M), IsOpen V → ∀ Y : M → R q, Realizes n X Y V →
    ∀ p ∈ V, Congruent X Y p

def Cartan76 : Prop :=
  ∀ (n q : ℕ), 0 < n → q < slots n →
    ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Rigid n X

end Gromov.Rigidity
end
