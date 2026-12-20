module
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import wave3.differential_powers.polarization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
namespace Wave3.Global
open scoped ContDiff Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

abbrev TM (M : Type) [TopologicalSpace M] [ChartedSpace H M] :=
  Σ x : M, TangentSpace I x

def d (f : M → ℝ) (w : TM I M) : ℝ := mvfderiv I f w.1 w.2

/-- Smooth symmetric forms in local coordinates, evaluated on the diagonal.
Each monomial can have distinct scalar coordinates in its p slots. -/
def Tensor (p : ℕ) (g : TM I M → ℝ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ (m : ℕ) (a : Fin m → M → ℝ) (z : Fin m → Fin p → M → ℝ),
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (a j) U) ∧
      (∀ j k, ContMDiffOn I 𝓘(ℝ) ∞ (z j k) U) ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y,
        g ⟨y,v⟩ = ∑ j, a j y * ∏ k, d I (z j k) ⟨y,v⟩

def Embedded (p : ℕ) (g : TM I M → ℝ) : Prop :=
  ∃ (q : ℕ) (f : Fin q → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
    Topology.IsEmbedding (fun x => fun i => f i x) ∧
    (∀ x, Function.Injective (fun v : TangentSpace I x => fun i => d I (f i) ⟨x,v⟩)) ∧
    ∀ w, (∑ i, d I (f i) w ^ p) = g w
end Wave3.Global
