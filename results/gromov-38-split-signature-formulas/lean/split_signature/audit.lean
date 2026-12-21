import split_signature.proof
import split_signature.constructions
open Wave3.Split Module

example {E G P N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Nontrivial E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    {U : Set (E × G)} {Q : E → G →L[ℝ] ℝ} {A : E × G → P} {C : E × G → N}
    (hu : U.Nonempty) (h : Rule U Q A C) :
    finrank ℝ G ≤ finrank ℝ N ∧ finrank ℝ E + finrank ℝ G ≤ finrank ℝ P :=
  obstruction U Q A C hu h

#check @Wave3.Split.finite_derivative_split_immersion
#check @Wave3.Split.poly_split_metric_eq
#check @Wave3.Split.orderZero_poly_sharp_pos
#check @Wave3.Split.orderZero_lightCone_sharp_neg
#check @Wave3.Split.orderZero_dim1_tight

#print axioms Wave3.Split.Rule.vertical
#print axioms Wave3.Split.obstruction
#print axioms Wave3.Split.finite_derivative_split_immersion
#print axioms Wave3.Split.poly_split_metric_eq
#print axioms Wave3.Split.orderZero_poly_sharp_pos
#print axioms Wave3.Split.orderZero_lightCone_sharp_neg
#print axioms Wave3.Split.orderZero_dim1_tight
