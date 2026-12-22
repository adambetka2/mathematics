module

public import Gromov.Unification.Threshold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open scoped ContDiff Manifold
open Filter Topology Set Matrix Targets Rigidity Unification

variable {q : ℕ} {M : Type} [TopologicalSpace M]

def KillingOn (X V : M → R q) (O : Set M) : Prop :=
  ∃ (A : MatQ q) (b : R q), Aᵀ = -A ∧ ∀ z ∈ O, V z = A *ᵥ X z + b

variable (n : ℕ) [ChartedSpace (R n) M]

def BendsOn (X V : M → R q) (O : Set M) : Prop :=
  ∀ (c : Chart n M) (x : R n), x ∈ c.val.target → c.val.symm x ∈ O →
    ContDiffAt ℝ ∞ (localMap V c) x ∧ linearized X V c x = 0

def KernelRigid (X : M → R q) : Prop :=
  ∀ O : Set M, IsOpen O → IsConnected O → ∀ V : M → R q,
    BendsOn n X V O ↔ KillingOn X V O

def Extends (X : M → R q) : Prop :=
  ∀ O : Set M, IsOpen O → ∀ K : Set M, IsCompact K → K ⊆ O →
    ∃ W D : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ D ∧ IsCompact D ∧ D ⊆ O ∧
      ∀ V : M → R q, BendsOn n X V O →
        ∃ Z : M → R q, BendsOn n X Z univ ∧ EqOn Z V W ∧ EqOn Z 0 Dᶜ

end Gromov.Bendings
end
