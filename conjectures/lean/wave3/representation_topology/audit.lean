import wave3.representation_topology.proof

open HigherOrderPDE.Waring.Exact Wave3.Representations
example (n p : ℕ) (hn : 0 < n) (hp : Odd p) (σ : Slots n p) (q : ℕ) :
    Stabilizes σ (Fin q) (Fin ((n+p-1).choose p)) false ∧
    Stabilizes σ (Fin q) (Fin ((n+p-1).choose p) ⊕ Fin ((n+p-1).choose p)) true :=
  gromov15_stable n p hn hp σ q

#print axioms Wave3.Representations.gromov15_stable
