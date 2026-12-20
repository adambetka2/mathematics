import wave3.quadrics.proof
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
#print axioms Wave3.Quadrics.gromov39_quadric
