import wave3.split_signature.proof
open Wave3.Split Module
example {E G P N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Nontrivial E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    {U : Set (E × G)} {Q : E → G →L[ℝ] ℝ} {A : E × G → P} {C : E × G → N}
    (hu : U.Nonempty) (h : Rule U Q A C) :
    finrank ℝ G ≤ finrank ℝ N ∧ finrank ℝ E + finrank ℝ G ≤ finrank ℝ P :=
  obstruction U Q A C hu h
#print axioms Wave3.Split.Rule.vertical
#print axioms Wave3.Split.obstruction
