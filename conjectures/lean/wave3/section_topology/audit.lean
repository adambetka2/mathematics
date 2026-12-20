import wave3.section_topology.proof
open Wave3.Sections HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
example {X I : Type} [TopologicalSpace X] [LocallyCompactSpace X] [Fintype I]
    {n p : ℕ} (hp : 0 < p) (G : Gluing X n) (σ : X → Slots n p)
    (reg : Bool) (B : Solutions G σ (Index n p ⊕ Fin n) reg) :
    ∃ H : C(Time × Solutions G σ I reg, Solutions G σ (I ⊕ (Index n p ⊕ Fin n)) reg),
      (∀ A x, (H (⟨0,by simp⟩,A)).val x =
        Sum.elim (A.val x) (0 : (Index n p ⊕ Fin n) → R n)) ∧
      (∀ A x, (H (⟨1,by simp⟩,A)).val x = Sum.elim (0 : I → R n) (B.val x)) :=
  gromov25_stable hp G σ I reg B
#print axioms Wave3.Sections.gromov25_stable
