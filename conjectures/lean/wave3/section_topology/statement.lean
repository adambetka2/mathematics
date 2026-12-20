module
public import wave3.representation_topology.proof
public import Mathlib.Topology.CompactOpen

@[expose] public section
noncomputable section
namespace Wave3.Sections
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations
variable {X I J : Type} [TopologicalSpace X] {n p : ℕ}

/-- X is the disjoint union of local charts. An edge identifies covectors over
two representatives of one point by a linear change of coordinates. -/
abbrev Gluing (X : Type) (n : ℕ) := X → X → (R n →ₗ[ℝ] R n) → Prop

abbrev Solutions (G : Gluing X n) (σ : X → Slots n p) (I : Type) [Fintype I] (reg : Bool) :=
  {A : C(X, I → R n) // (∀ x, A x ∈ Fibre (σ x) I reg) ∧
    ∀ x y T, G x y T → ∀ i, T (A x i) = A y i}

abbrev Time := Set.Icc (0:ℝ) 1
variable [Fintype I] [Fintype J] {G : Gluing X n} {σ : X → Slots n p} {reg : Bool}

def Contracts (I : Type) [Fintype I] (B : Solutions G σ J reg) : Prop :=
  ∃ H : C(Time × Solutions G σ I reg, Solutions G σ (I ⊕ J) reg),
    (∀ A x, (H (⟨0,by simp⟩,A)).val x = Sum.elim (A.val x) (0 : J → R n)) ∧
    (∀ A x, (H (⟨1,by simp⟩,A)).val x = Sum.elim (0 : I → R n) (B.val x))

def StableSections (G : Gluing X n) (σ : X → Slots n p) : Prop :=
  ∀ (I : Type) [Fintype I] (reg : Bool)
    (B : Solutions G σ (Index n p ⊕ Fin n) reg), Contracts I B
end Wave3.Sections
