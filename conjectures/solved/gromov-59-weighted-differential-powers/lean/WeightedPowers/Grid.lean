module

public import WeightedPowers.Statement
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Point (n : ℕ) := Space ℝ n
abbrev Grid (n p d : ℕ) := (Fin n → Fin (d+1)) × (Fin n → Fin (p+1))

variable {n p d : ℕ}

def applyPoly (P : Poly n) (x : Point n) := MvPolynomial.eval x P

def Degree (d : ℕ) (f : Point n → ℝ) :=
  ∃ P : Poly n, P.totalDegree ≤ d ∧ applyPoly P = f

def BoundedForm (p d : ℕ) (T : Form ℝ n) :=
  (∀ v, Degree d (fun x => T (x,v))) ∧ (∀ x, Degree p (fun v => T (x,v)))

def atom (p : ℕ) (P Q : Poly n) : Form ℝ n :=
  fun w => (applyPoly P w.1 * fderiv ℝ (applyPoly Q) w.1 w.2)^p

def small (p d : ℕ) (P Q : Poly n) := P.totalDegree + Q.totalDegree ≤ d/p + 1

def sample (T : Form ℝ n) (i : Grid n p d) : ℝ :=
  T ((fun j => (i.1 j : ℕ)), (fun j => (i.2 j : ℕ)))

def Dual (p d : ℕ) (T : Form ℝ n) :=
  ∀ c : Grid n p d → ℝ,
    (∀ P Q : Poly n, small p d P Q → 0 ≤ ∑ i, c i * sample (atom p P Q) i) →
      0 ≤ ∑ i, c i * sample T i

def FiniteTest (p d : ℕ) (T : Form ℝ n) :=
  ∃ (m : ℕ) (_ : m ≤ Fintype.card (Grid n p d) + 1) (P Q : Fin m → Poly n),
    (∀ i, small p d (P i) (Q i)) ∧
    ∀ j : Grid n p d, ∑ i, sample (atom p (P i) (Q i)) j = sample T j

def Classification : Prop :=
  ∀ (n p d : ℕ), 2 ≤ p → Even p → ∀ T : Form ℝ n, BoundedForm p d T →
    (WeightedSum (polynomials ℝ n) p T ↔ Dual p d T) ∧
    (WeightedSum (polynomials ℝ n) p T ↔ FiniteTest p d T)

def planeForm (p : ℕ) : Form ℝ 2 :=
  fun w => w.2 0 ^ p + w.2 1 ^ p + (w.1 0 * w.2 1 - w.1 1 * w.2 0)^p

def PositiveObstruction : Prop :=
  ∀ p : ℕ, 2 ≤ p → Even p →
    planeForm p ∈ tensors (polynomials ℝ 2) p ∧
    (∀ x v : Point 2, v ≠ 0 → 0 < planeForm p (x,v)) ∧
    ¬ WeightedSum (polynomials ℝ 2) p (planeForm p)

def Question59 : Prop :=
  (∀ n p : ℕ, 3 ≤ p → Classifies (polynomials ℂ n) p ∧ Classifies (entire n) p ∧
    (Odd p → Classifies (polynomials ℝ n) p) ∧
    (Even p → ∀ T : Form ℝ n,
      WeightedSum (polynomials ℝ n) p T ↔
        ∃ d : ℕ, BoundedForm p d T ∧ Dual p d T)) ∧
  Classification ∧ PositiveObstruction

end Wave3.Weighted.EvenPowers
end
