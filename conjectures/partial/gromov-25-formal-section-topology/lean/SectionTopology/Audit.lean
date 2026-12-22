import SectionTopology.Proof
import SectionTopology.Manifold
open Wave3.Sections HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
open scoped Manifold ContDiff
example {X I : Type} [TopologicalSpace X] [LocallyCompactSpace X] [Fintype I]
    {n p : ℕ} (hp : 0 < p) (G : Gluing X n) (σ : X → Slots n p)
    (reg : Bool) (B : Solutions G σ (Index n p ⊕ Fin n) reg) :
    ∃ H : C(Time × Solutions G σ I reg, Solutions G σ (I ⊕ (Index n p ⊕ Fin n)) reg),
      (∀ A x, (H (⟨0,by simp⟩,A)).val x =
        Sum.elim (A.val x) (0 : (Index n p ⊕ Fin n) → R n)) ∧
      (∀ A x, (H (⟨1,by simp⟩,A)).val x = Sum.elim (0 : I → R n) (B.val x)) :=
  gromov25_stable hp G σ I reg B
#print axioms Wave3.Sections.gromov25_stable

example {n p : ℕ} (hn : 0 < n) (hp : Odd p) {M : Type} [TopologicalSpace M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (σ : (Σ c : atlas (R n) M, c.val.source) → Slots n p) (hc : Continuous σ)
    (hσ : ∀ x y : Σ c : atlas (R n) M, c.val.source, x.2.val = y.2.val → ∀ s,
      σ y s = ∑ I : Fin p → Fin n,
        (∏ k, ∑ b, fderiv ℝ (x.1.val ∘ y.1.val.symm) (y.1.val x.2.val)
          (Pi.single (repT s k) 1) b * (Pi.single (I k) 1 : R n) b) * σ x (symOfTuple I)) :
    (∃ B : Solutions (Overlap n M) σ (Fin (symDim n p + n)) false,
      ∀ (I : Type) [Fintype I], Contracts I B) ∧
    ∃ B : Solutions (Overlap n M) σ (Fin (symDim n p + n) ⊕ Fin (symDim n p + n)) true,
      ∀ (I : Type) [Fintype I], Contracts I B :=
  manifold_stable hn hp hc (by
    rintro x y T ⟨h, rfl⟩
    funext s
    exact hσ x y h s)

#print axioms Wave3.Sections.stable_of_frame
#print axioms Wave3.Sections.manifold_stable
