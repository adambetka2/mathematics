import quadrics.proof
import quadrics.extensions
open Wave3.Quadrics Wave3.Weighted

example (n : ℕ) (hn : 0 < n) (g : Fin n → Fin n → Point n → ℝ)
    (hg : ∀ i j, g i j ∈ polynomials ℝ n) :
    ∃ A B : Index n → Point n → ℝ,
      (∀ i, A i ∈ polynomials ℝ n ∧ B i ∈ polynomials ℝ n) ∧
      (∀ x, (∑ i, A i x * B i x) = 1) ∧
      (∀ x i, A (some (.inl i)) x = x i) ∧
      (∀ x : Point n, Function.Injective (fun v =>
        (fun i => fderiv ℝ (A i) x v) : Point n → Index n → ℝ)) ∧
      ∀ x v, (∑ i, fderiv ℝ (A i) x v * fderiv ℝ (B i) x v) =
        ∑ i, ∑ j, g i j x * v i * v j :=
  gromov39_quadric n hn g hg

#check @Wave3.Quadrics.sharp_quadric_polynomial_immersion
#check @Wave3.Quadrics.quadric_curve_first_second_deriv
#check @Wave3.Quadrics.quadricR_sectional_const_one
#check @Wave3.Quadrics.quadric_nonflat_at_every_point
#check @Wave3.Quadrics.definite_quadric_no_affine_line
#check @Wave3.Quadrics.no_nonconstant_poly_into_definite_quadric
#check @Wave3.Quadrics.no_poly_immersion_into_definite_quadric
#check @Wave3.Quadrics.hyperbolic_no_affine_line
#check @Wave3.Quadrics.hyperbolic_warped_poly_immersion
#check @Wave3.Quadrics.euclidean_no_poly_warped_immersion

#print axioms Wave3.Quadrics.gromov39_quadric
#print axioms Wave3.Quadrics.sharp_quadric_polynomial_immersion
#print axioms Wave3.Quadrics.quadric_curve_first_second_deriv
#print axioms Wave3.Quadrics.quadricR_sectional_const_one
#print axioms Wave3.Quadrics.quadric_nonflat_at_every_point
#print axioms Wave3.Quadrics.definite_quadric_no_affine_line
#print axioms Wave3.Quadrics.no_nonconstant_poly_into_definite_quadric
#print axioms Wave3.Quadrics.no_poly_immersion_into_definite_quadric
#print axioms Wave3.Quadrics.hyperbolic_no_affine_line
#print axioms Wave3.Quadrics.hyperbolic_warped_poly_immersion
#print axioms Wave3.Quadrics.euclidean_no_poly_warped_immersion
