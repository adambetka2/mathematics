module

public import WeightedPowers.Grid

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

variable {n : ℕ}

def SignRule (a b : Bool) (P Q : Poly n) :=
  (a = true → ∀ x, 0 < applyPoly P x) ∧ (b = true → ∀ x, 0 < applyPoly Q x)

def Restricted (a b : Bool) (p : ℕ) (T : Form ℝ n) :=
  ∃ (m : ℕ) (P Q : Fin m → Poly n), (∀ i, SignRule a b (P i) (Q i)) ∧
    ∀ x v, ∑ i, atom p (P i) (Q i) (x,v) = T (x,v)

def RestrictedTest (a b : Bool) (p d : ℕ) (T : Form ℝ n) :=
  ∃ (m : ℕ) (_ : m ≤ Fintype.card (Grid n p d) + 1) (P Q : Fin m → Poly n),
    (∀ i, small p d (P i) (Q i) ∧ SignRule a b (P i) (Q i)) ∧
    ∀ j : Grid n p d, ∑ i, sample (atom p (P i) (Q i)) j = sample T j

def SignClassification : Prop :=
  ∀ (n p d : ℕ), 2 ≤ p → Even p → ∀ (a b : Bool) (T : Form ℝ n), BoundedForm p d T →
    (Restricted a b p T ↔ RestrictedTest a b p d T)

end Wave3.Weighted.EvenPowers
end
