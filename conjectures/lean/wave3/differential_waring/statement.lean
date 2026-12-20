module
public import wave3.globalization.statement
public import wave3.formal_realizations.proof

@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets
open scoped Manifold ContDiff
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def gradient (z : M → ℝ) (a : M) (x : R n) : R n :=
  fun i => d1 i (z ∘ (chartAt (R n) a).symm) x

def Spans (p : ℕ) (z : Fin m → M → ℝ) : Prop :=
  ∀ y : M, ∃ a : M, y ∈ (chartAt (R n) a).source ∧
    Function.Surjective (Formal.powers p (fun j => gradient (z j) a ((chartAt (R n) a) y))).mulVec

def Decomposes (p q : ℕ) (g : TM 𝓘(ℝ,R n) M → ℝ) : Prop :=
  ∃ f : Fin q → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ (f i)) ∧
    ∀ w, (∑ i, d 𝓘(ℝ,R n) (f i) w ^ p) = g w

def CompactBound (p : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop :=
  ∀ g : TM 𝓘(ℝ,R n) M → ℝ, Tensor 𝓘(ℝ,R n) p g →
    Decomposes p ((p+2)*(symDim n p+n)) g
end Wave3.Waring
