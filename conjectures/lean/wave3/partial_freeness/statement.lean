module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Sym.Sym2

@[expose] public section
noncomputable section
namespace Wave3.Partial
variable {E V W I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def D (f : E → V) (X : E → E) (x : E) := fderiv ℝ f x (X x)
def second (f : E → V) (X : I → E → E) (x : E) : Sym2 I → V :=
  Sym2.lift ⟨fun i j => D (D f (X j)) (X i) x + D (D f (X i)) (X j) x,
    fun _ _ => add_comm _ _⟩

def HFree (f : E → V) (X : I → E → E) (x : E) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i => D f (X i) x) (second f X x))

/-- The anticommutators in constant directions, before normal projection. -/
def Hess (F : V → W) (y : V) (v : I → V) : Sym2 I → W :=
  let B := fderiv ℝ (fderiv ℝ F) y
  Sym2.lift ⟨fun i j => B (v i) (v j) + B (v j) (v i),fun _ _ => add_comm _ _⟩

def normal (F : V → W) (y : V) := (fderiv ℝ F y).toLinearMap.range.mkQ

/-- Full first rank and independent second rows modulo the first rows. -/
def Free (F : V → W) (y : V) : Prop :=
  Function.Injective (fderiv ℝ F y) ∧
  ∀ (J : Type) (b : Module.Basis J ℝ V), LinearIndependent ℝ (normal F y ∘ Hess F y b)

def Composition (f : E → V) (F : V → W) (X : I → E → E) (x : E) : Prop :=
  ContDiffAt ℝ 2 f x → ContDiffAt ℝ 2 F (f x) →
  (∀ i, DifferentiableAt ℝ (X i) x) →
  LinearIndependent ℝ (fun i => D f (X i) x) → Free F (f x) →
  HFree (F ∘ f) X x
end Wave3.Partial
