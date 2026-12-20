module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Dual
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
abbrev X := EuclideanSpace ℝ (Fin 4)
abbrev Field (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  X → X →L[ℝ] E →L[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric compatibility. In the adjoint bundle the action is [a(x)(v),u]. -/
def Skew (A : Field E) : Prop := ∀ x v u, ⟪u,A x v u⟫ = 0

def Test (φ : X → E) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Exteriors of centered convex bodies are closed under outward dilations. -/
def Exterior (Ω : Set X) : Prop := ∀ x ∈ Ω, ∀ t : ℝ, 1 ≤ t → t • x ∈ Ω

def weight (R : ℝ) (x : X) : ℝ := Real.sqrt (R^2 + ‖x‖^2)

/-- Covariant derivative along the bounded radial vector x / weight R x. -/
def radial (R : ℝ) (A : Field E) (φ : X → E) (x : X) : E :=
  (weight R x)⁻¹ • (fderiv ℝ φ x x + A x x (φ x))

/-- A radial correction with coefficient d. The full electric field is
(x / weight R x) ⊗ d(x) on Ω and zero outside. Testing against *global*
test sections accounts for possible boundary distributions. -/
def Solves (Ω : Set X) (R : ℝ) (A : Field E) (h d : X → E) : Prop :=
  ∀ φ : X → E, Test φ →
    (∫ x in Ω, ⟪d x,radial R A φ x⟫) = -(∫ x in Ω, ⟪h x,φ x⟫)

/-- Critical L² annular source version of the exterior correction in
Oh–Tataru §4.2. This does not assert an H⁻¹ → L² operator bound. -/
def AnnularCorrection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (Ω : Set X), Exterior Ω → ∀ R : ℝ, 0 < R →
    ∀ A : Field E, Skew A →
    (∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω)) →
    ∀ h : Lp E 2 (volume.restrict Ω), (∀ᵐ x ∂volume.restrict Ω, R < ‖x‖ → h x = 0) →
    ∃ d : Lp E 2 (volume.restrict Ω), ‖d‖ ≤ 2*R*‖h‖ ∧ Solves Ω R A h d
end Wave3.Gauss
