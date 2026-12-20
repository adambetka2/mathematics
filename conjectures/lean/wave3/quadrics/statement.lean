module
public import wave3.weighted_powers.proof

@[expose] public section
noncomputable section
namespace Wave3.Quadrics
open Wave3.Weighted
abbrev Rows (n : ℕ) := Fin n ⊕ (Fin n × Fin n × Fin 3)
abbrev Index (n : ℕ) := Option (Rows n)
abbrev Point (n : ℕ) := Space ℝ n
variable {n : ℕ}

/-- The ambient quadratic form has one hyperbolic plane per index. -/
def Q (a b : Index n → ℝ) := ∑ i, a i * b i
def quadric (A B : Index n → Point n → ℝ) :=
  ∀ x, Q (fun i => A i x) (fun i => B i x) = 1

def Metric (g : Fin n → Fin n → Point n → ℝ) (x v : Point n) :=
  ∑ i, ∑ j, g i j x * v i * v j

def AlgebraicImmersions : Prop :=
  ∀ n : ℕ, 0 < n → ∀ g : Fin n → Fin n → Point n → ℝ,
    (∀ i j, g i j ∈ polynomials ℝ n) →
    ∃ A B : Index n → Point n → ℝ,
      (∀ i, A i ∈ polynomials ℝ n ∧ B i ∈ polynomials ℝ n) ∧
      quadric A B ∧
      (∀ x i, A (some (.inl i)) x = x i) ∧
      (∀ x : Point n, Function.Injective (fun v =>
        (fun i => fderiv ℝ (A i) x v) : Point n → Index n → ℝ)) ∧
      ∀ x v, Q (fun i => fderiv ℝ (A i) x v) (fun i => fderiv ℝ (B i) x v) =
        Metric g x v
end Wave3.Quadrics
