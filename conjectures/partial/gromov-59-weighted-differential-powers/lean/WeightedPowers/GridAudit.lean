import WeightedPowers.Classification

open Wave3.Weighted Wave3.Weighted.EvenPowers

example (n p d : ℕ) (hp : 2 ≤ p) (he : Even p) (T : Form ℝ n) (ht : BoundedForm p d T) :
    (∃ (m : ℕ) (f g : Fin m → (Fin n → ℝ) → ℝ),
      (∀ i, f i ∈ polynomials ℝ n) ∧ (∀ i, g i ∈ polynomials ℝ n) ∧
      ∀ x v, ∑ i, f i x ^ p * (fderiv ℝ (g i) x v) ^ p = T (x,v)) ↔
    ∀ c : Grid n p d → ℝ, (∀ P Q : MvPolynomial (Fin n) ℝ,
      P.totalDegree + Q.totalDegree ≤ d/p + 1 →
      0 ≤ ∑ j, c j * (applyPoly P (lattice j.1) *
        fderiv ℝ (applyPoly Q) (lattice j.1) (lattice j.2))^p) →
      0 ≤ ∑ j, c j * T (lattice j.1,lattice j.2) :=
  (classification n p d hp he T ht).1

#print axioms Wave3.Weighted.EvenPowers.question59
#print axioms Wave3.Weighted.EvenPowers.classification
#print axioms Wave3.Weighted.EvenPowers.sign_classification
#print axioms Wave3.Weighted.EvenPowers.global_criterion
#print axioms Wave3.Weighted.EvenPowers.positive_obstruction
#print axioms Wave3.Weighted.EvenPowers.radial_rigidity
