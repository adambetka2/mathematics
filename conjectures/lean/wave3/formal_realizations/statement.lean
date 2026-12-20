module
public import wave3.section_topology.statement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
namespace Wave3.Formal
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations Wave3.Sections Matrix
variable {X I : Type} [TopologicalSpace X] {n p : ℕ} [Fintype I]

def powers (p : ℕ) (v : I → R n) : Matrix (SymSlotP n p) I ℝ :=
  Matrix.of fun s i => veronese p (v i) s

/-- Scalar linear relations expressing the prescribed tensor are independent
of the chart used to read the tensor and the powers. -/
def Compatible (G : Gluing X n) (σ : X → Slots n p) (V : X → I → R n) : Prop :=
  ∀ x y T, G x y T → (∀ i, T (V x i) = V y i) ∧
    ∀ c, (powers p (V x)) *ᵥ c = σ x ↔ (powers p (V y)) *ᵥ c = σ y

def SpanningRealization (G : Gluing X n) (σ : X → Slots n p) (I : Type) [Fintype I] : Prop :=
  ∀ V : X → I → R n, Continuous V → Compatible G σ V →
    (∀ x, Function.Surjective (powers p (V x)).mulVec) →
    Nonempty (Solutions G σ I false)

def TrivialRealization (σ : X → Slots n p) : Prop :=
  Nonempty (Solutions (fun _ _ _ => False) σ (Index n p) false)
end Wave3.Formal
