import borsuk_r4.proof

open ProofAtlas.BorsukR4

example {a b c d : Fin 5}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    distSq5 (edgeMidpoint a b) (edgeMidpoint c d) = 10 / 3 :=
  edgeMidpoint_disjoint_diamSq hab hcd hac had hbc hbd

example (f : Fin 5 → (Fin 5 → ℝ) → ℝ) :
    (allFifteenDiametralPairs.map
      (fun t => linearShift f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum = 0 :=
  sum_linearShift_eq_zero f

example (f : Fin 5 → (Fin 5 → ℝ) → ℝ) :
    ¬ ∀ t ∈ allFifteenDiametralPairs,
        0 < linearShift f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
  no_strict_first_order_improvement f

example :
    normSq4 cylWitnessPos ≤ 1 / 3 ∧
    normSq4 cylWitnessNeg ≤ 1 / 3 ∧
    orthNormSq4 cylWitnessPos ≤ 1 / 4 ∧
    orthNormSq4 cylWitnessNeg ≤ 1 / 4 ∧
    (∀ j : Fin 3, distSq4 cylWitnessPos (triVert j) ≤ 1) ∧
    (∀ j : Fin 3, distSq4 cylWitnessNeg (triVert j) ≤ 1) ∧
    distSq4 cylWitnessPos cylWitnessNeg = 4 / 3 :=
  cylinder_orth_cut_diam_sq

#print axioms ProofAtlas.BorsukR4.simplexVertex_normSq
#print axioms ProofAtlas.BorsukR4.simplexVertex_dot_ne
#print axioms ProofAtlas.BorsukR4.edgeMidpoint_normSq
#print axioms ProofAtlas.BorsukR4.edgeMidpoint_in_voronoi
#print axioms ProofAtlas.BorsukR4.edgeMidpoint_disjoint_diamSq
#print axioms ProofAtlas.BorsukR4.simplex_kkt_gradient_identity
#print axioms ProofAtlas.BorsukR4.sum_linearShift_eq_zero
#print axioms ProofAtlas.BorsukR4.no_strict_first_order_improvement
#print axioms ProofAtlas.BorsukR4.cylinder_orth_cut_diam_sq
