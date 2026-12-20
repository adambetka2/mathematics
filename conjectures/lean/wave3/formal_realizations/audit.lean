import wave3.formal_realizations.proof
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations Wave3.Sections Wave3.Formal Matrix
variable {X : Type} [TopologicalSpace X] {n p : ℕ}

example (hn : 0 < n) (hp : Odd p) (σ : X → Slots n p) (hσ : Continuous σ) :
    ∃ B : X → Index n p → R n, Continuous B ∧
      ∀ x s, (∑ i, veronese p (B x i) s) = σ x s := by
  obtain ⟨B⟩ := Wave3.Formal.trivial hn hp hσ
  exact ⟨B.val,B.val.continuous,fun x s => congrFun (B.property.1 x).1 s⟩

example (hp : Odd p) (G : Gluing X n) (σ : X → Slots n p) (hσ : Continuous σ)
    (V : X → (Index n p ⊕ Fin n) → R n) (hv : Continuous V)
    (hg : Compatible G σ V)
    (hs : ∀ x, Function.Surjective (powers p (V x)).mulVec) :
    ∃ B : X → (Index n p ⊕ Fin n) → R n, Continuous B ∧
      (∀ x s, (∑ i, veronese p (B x i) s) = σ x s) ∧
      ∀ x y T, G x y T → ∀ i, T (B x i) = B y i := by
  obtain ⟨B⟩ := gromov24 hp G hσ _ V hv hg hs
  exact ⟨B.val,B.val.continuous,fun x s => congrFun (B.property.1 x).1 s,B.property.2⟩

#print axioms Wave3.Formal.gromov24
#print axioms Wave3.Formal.trivial
