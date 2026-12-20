import wave3.differential_powers.proof

example (p : ℕ) (hp : 2 ≤ p) :
    ∃ (m : ℕ) (F : Fin m → ℂ × ℂ → ℂ),
      (∀ j, Differentiable ℂ (F j)) ∧ ∀ y z u v : ℂ,
        ∑ j, (fderiv ℂ (F j) (y,z) (u,v)) ^ p = y * v ^ p := by
  obtain ⟨m,F,hF,h⟩ := Wave3.gromov45 p hp
  exact ⟨m,F,hF,fun y z u v => h (y,z) (u,v)⟩

#print axioms Wave3.gromov45
#print axioms Wave3.polynomial_powers
