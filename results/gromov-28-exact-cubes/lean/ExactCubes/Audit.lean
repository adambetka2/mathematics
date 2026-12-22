import ExactCubes.UpperBounds
import ExactCubes.NoncompactBound
open Wave3.Waring Wave3.Global HigherOrderPDE Gromov.Targets
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "I" => 𝓘(ℝ,R n)
example [CompactSpace M] (hn : 0 < n) (g : TM I M → ℝ) (hg : Tensor I 3 g) :
    ∃ f : Fin (5*((n+2).choose 3+n)) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
      ∀ x : M, ∀ v : TangentSpace I x,
        (∑ i, mvfderiv I (f i) x v ^ 3) = g ⟨x,v⟩ := by
  obtain ⟨f,hf,he⟩ := cubes_compact hn g hg
  exact ⟨f,hf,fun x v => he ⟨x,v⟩⟩

example (hn : 0 < n) (g : TM I M → ℝ) (hg : Tensor I 3 g) :
    ∃ f : Fin (5*((n+2).choose 3+n)) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
      ∀ x : M, ∀ v : TangentSpace I x,
        (∑ i, mvfderiv I (f i) x v ^ 3) = g ⟨x,v⟩ := by
  obtain ⟨f,hf,he⟩ := cubes_general_five hn g hg
  exact ⟨f,hf,fun x v => he ⟨x,v⟩⟩

example (hn : 0 < n) (g : TM I M → ℝ) (hg : Tensor I 3 g) :
    ∃ f : Fin (6*((n+2).choose 3+n)) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
      ∀ x : M, ∀ v : TangentSpace I x,
        (∑ i, mvfderiv I (f i) x v ^ 3) = g ⟨x,v⟩ := by
  obtain ⟨f,hf,he⟩ := cubes_general hn g hg
  exact ⟨f,hf,fun x v => he ⟨x,v⟩⟩
#print axioms Wave3.Waring.cubes_general
#print axioms Wave3.Waring.cubes_general_five
#print axioms Wave3.Waring.cubes_compact
#print axioms Wave3.Waring.general_cost_cubic_five
