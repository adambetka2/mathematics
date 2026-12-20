module

public import gromov.curved.conormal_probe
public import gromov.curved.polynomial

@[expose] public section

/-! A formal jet for every ambient connection coefficient and all of its target derivatives, with the full chain rule. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial


namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

abbrev Component (q : ℕ) := Fin q × Fin q × Fin q
abbrev Address (n q : ℕ) := Universal.Index n q ⊕ Component q × MI q
abbrev Pol (n q : ℕ) := MvPolynomial (Address n q) ℝ

def coord (r : Fin q) (a : MI n) : Pol n q := X (.inl (r,a))
def gamma (n : ℕ) (g : Component q) (a : MI q) : Pol n q := X (.inr (g,a))
def U (r : Fin q) (i : Fin n) : Pol n q := coord r (unitMI i)

def Γ (r : Fin q) (i j : Fin n) : Pol n q :=
  ∑ a, ∑ b, gamma n (r,a,b) 0 * U a i * U b j

def H (r : Fin q) (i j : Fin n) : Pol n q := coord r (unitMI i + unitMI j) + Γ r i j

def rise (q : ℕ) (i : Fin n) : Address n q → Pol n q
  | .inl (r,a) => coord r (a + unitMI i)
  | .inr (g,a) => ∑ r, gamma n g (a + unitMI r) * U r i

def total (q : ℕ) (i : Fin n) : Derivation ℝ (Pol n q) (Pol n q) :=
  mkDerivation ℝ (rise q i)

def horizontal (q : ℕ) (i : Fin n) : Derivation ℚ (Pol n q) (Pol n q) :=
  (total q i).restrictScalars ℚ

lemma map_coord (i : Fin n) (r : Fin q) (a : MI n) :
    total q i (coord r a) = coord r (a + unitMI i) :=
  mkDerivation_X _ _ _

lemma map_gamma (i : Fin n) (g : Component q) (a : MI q) :
    total q i (gamma n g a) = ∑ r, gamma n g (a + unitMI r) * U r i :=
  mkDerivation_X _ _ _

lemma map_U (i j : Fin n) (r : Fin q) :
    total q i (U r j) = coord r (unitMI j + unitMI i) := map_coord _ _ _

lemma commute_gamma (i j : Fin n) (g : Component q) (a : MI q) :
    total q i (total q j (gamma n g a)) = total q j (total q i (gamma n g a)) := by
  simp only [map_gamma,map_sum,Derivation.leibniz,smul_eq_mul,map_U,Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm (unitMI i) (unitMI j)]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    rw [add_right_comm a]
    ring

theorem commute : Commutes (horizontal (n := n) q) := by
  intro i j f
  change total q i (total q j f) = total q j (total q i f)
  induction f using MvPolynomial.induction_on with
  | C a => simp [total]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a t ha =>
    have ht : total q i (total q j (X t)) = total q j (total q i (X t)) := by
      rcases t with ⟨r,b⟩|⟨g,b⟩
      · change total q i (total q j (coord r b)) = total q j (total q i (coord r b))
        simp only [map_coord,add_right_comm b]
      · exact commute_gamma i j g b
    simp only [Derivation.leibniz,smul_eq_mul,map_add,ha,ht]
    ring

end Ambient

end Gromov.Curved.Conormal
end
