module

public import gromov.curved.conormal_ambient

@[expose] public section

/-! The universal module on symmetric densities with all target connection jets left as variables. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

abbrev Row (n q : ℕ) := Universal.Slot n →₀ Pol n q

def next (q : ℕ) (i : Fin n) : Row n q →+ Row n q :=
  Finsupp.mapRange.addMonoidHom (total q i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (Universal.inc i)

lemma next_apply (i : Fin n) (w : Row n q) :
    next q i w = Finsupp.mapRange (total q i) (map_zero _) w +
      Finsupp.mapDomain (Universal.inc i) w := rfl

lemma next_product (q : ℕ) (i : Fin n) (c : Pol n q) (w : Row n q) :
    next q i (c • w) = horizontal q i c • w + c • next q i w := by
  rw [next_apply, next_apply, Finsupp.mapDomain_smul, smul_add, ← add_assoc]
  congr 1
  apply Finsupp.ext
  intro s
  simp only [Finsupp.mapRange_apply, smul_apply, add_apply,
    smul_eq_mul, horizontal, Derivation.restrictScalars_apply, Derivation.leibniz]
  rw [add_comm, mul_comm (w s)]

lemma next_single (i : Fin n) (w : Pol n q) (s : Universal.Slot n) :
    next q i (Finsupp.single s w) =
      Finsupp.single s (total q i w) + Finsupp.single (Universal.inc i s) w := by
  rw [next_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]

def wordD (q : ℕ) : List (Fin n) → Row n q →+ Row n q
  | [] => AddMonoidHom.id _
  | i::l => (wordD q l).comp (next q i)

def valueRow (q : ℕ) (p : SymSlot n) : Row n q := Finsupp.single (p,0) 1

def words (n q : ℕ) (F : Fin q → Row n q) : Set (Row n q) :=
  {w | ∃ r l, w = wordD q l (F r)}

def equations (F : Fin q → Row n q) : Submodule (Pol n q) (Row n q) :=
  Submodule.span _ (words n q F)

theorem word_mem (F : Fin q → Row n q) (r : Fin q) (l : List (Fin n)) :
    wordD q l (F r) ∈ equations F :=
  Submodule.subset_span ⟨r,l,rfl⟩

lemma word_append (i : Fin n) (l : List (Fin n)) (w : Row n q) :
    next q i (wordD q l w) = wordD q (l ++ [i]) w := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih => exact ih (next q j w)

theorem equations_closed (F : Fin q → Row n q) (i : Fin n) (w : Row n q)
    (hw : w ∈ equations F) : next q i w ∈ equations F := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r,l,rfl⟩ := h
    rw [word_append]
    exact word_mem F r _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add]
    exact (equations F).add_mem hv hw
  | smul a v hv ih =>
    rw [next_product]
    exact (equations F).add_mem ((equations F).smul_mem _ hv) ((equations F).smul_mem _ ih)

/-- The diagonal density entries appear once and the off-diagonal entries twice,
because the summation runs over all ordered pairs. -/
def row (r : Fin q) : Row n q :=
  Stack.zeroth H Sym2.mk (valueRow q) r +
    ∑ i, ∑ j, U r j • next q i (valueRow q (Sym2.mk i j))

def I (n q : ℕ) := multipliers (equations (row (n := n) (q := q))) (valueRow q)

theorem system :
    Stack.Equations (horizontal (n := n) q) (next q) (equations row) U H Sym2.mk
      (valueRow q) :=
  ⟨⟨next_product _,equations_closed _⟩,fun r => word_mem row r []⟩

theorem alternative {P : Ideal (Pol n q)} (hp : P.IsPrime) (hb : I n q ≤ P) :
    (∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧ Stable (horizontal q) Q) ∨
      Characteristic (horizontal q) U H Sym2.mk P :=
  obstruction system commute hp hb

end Ambient

end Gromov.Curved.Conormal
end
