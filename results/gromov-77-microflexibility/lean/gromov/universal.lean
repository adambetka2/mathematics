module

public import gromov.generic_jet
public import gromov.component
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! The jet ring and the differential module of expressions *linear* in E.
The coefficient ideal is built using arbitrarily high, finite differentiations.
No bound on the order of the witness is imposed at contraction time. -/

set_option autoImplicit false
noncomputable section

open MvPolynomial
open Gromov.Jets

namespace Gromov.Universal

abbrev Index (n q : ℕ) := Fin q × MI n
abbrev RingX (n q : ℕ) := MvPolynomial (Index n q) ℝ
abbrev Slot (n : ℕ) := SymSlot n × MI n
abbrev Row (n q : ℕ) := Slot n →₀ RingX n q

variable {n q : ℕ}

def total (q : ℕ) (i : Fin n) : Derivation ℝ (RingX n q) (RingX n q) :=
  MvPolynomial.mkDerivation ℝ (fun t => X (t.1, t.2 + unitMI i))

@[simp] theorem total_X (i : Fin n) (r : Fin q) (a : MI n) :
    total q i (X (r,a)) = X (r,a + unitMI i) :=
  MvPolynomial.mkDerivation_X _ _ _

def rationalTotal (q : ℕ) (i : Fin n) : Derivation ℚ (RingX n q) (RingX n q) :=
  (total q i).restrictScalars ℚ

def inc (i : Fin n) (s : Slot n) : Slot n := (s.1, s.2 + unitMI i)

def next (q : ℕ) (i : Fin n) : Row n q →+ Row n q :=
  Finsupp.mapRange.addMonoidHom (total q i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (inc i)

lemma next_apply (i : Fin n) (w : Row n q) :
    next q i w = Finsupp.mapRange (total q i) (map_zero _) w +
      Finsupp.mapDomain (inc i) w := rfl

lemma next_product (q : ℕ) (i : Fin n) (c : RingX n q) (w : Row n q) :
    next q i (c • w) = rationalTotal q i c • w + c • next q i w := by
  rw [next_apply, next_apply, Finsupp.mapDomain_smul, smul_add, ← add_assoc]
  congr 1
  apply Finsupp.ext
  intro s
  simp only [Finsupp.mapRange_apply, smul_apply, add_apply,
    smul_eq_mul, rationalTotal, Derivation.restrictScalars_apply, Derivation.leibniz]
  rw [add_comm, mul_comm (w s)]

lemma next_single (i : Fin n) (w : RingX n q) (s : Slot n) :
    next q i (Finsupp.single s w) =
      Finsupp.single s (total q i w) + Finsupp.single (inc i s) w := by
  rw [next_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]

def wordD (q : ℕ) : List (Fin n) → Row n q →+ Row n q
  | [] => AddMonoidHom.id _
  | i::l => (wordD q l).comp (next q i)

def valueRow (q : ℕ) (p : SymSlot n) : Row n q := Finsupp.single (p,0) 1

def words (n q : ℕ) (F : Fin q → Row n q) : Set (Row n q) :=
  {w | ∃ r l, w = wordD q l (F r)}

def equations (F : Fin q → Row n q) : Submodule (RingX n q) (Row n q) :=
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

def atJet (Z : Jet n (Fin q) ℝ) : RingX n q →+* ℝ :=
  MvPolynomial.eval (fun t => Z t.1 t.2)

def test (q : ℕ) (u : Slot n → ℝ) : Row n q →ₗ[RingX n q] RingX n q :=
  Finsupp.linearCombination _ (fun s => MvPolynomial.C (u s))

lemma test_single (u : Slot n → ℝ) (s : Slot n) (f : RingX n q) :
    test q u (Finsupp.single s f) = f * C (u s) := by
  rw [test, Finsupp.linearCombination_single, smul_eq_mul]

lemma row_ext {v w : Row n q} (h : ∀ Z u, atJet Z (test q u v) = atJet Z (test q u w)) :
    v = w := by
  classical
  apply Finsupp.ext
  intro s
  apply MvPolynomial.funext
  intro z
  let Z : Jet n (Fin q) ℝ := fun r a => z (r,a)
  let u : Slot n → ℝ := Pi.single s 1
  have hu (v : Row n q) : test q u v = v s := by
    have e : (fun t => (C (u t) : RingX n q)) = Pi.single s 1 := by
      funext t
      by_cases ht : t = s <;> simp [u, ht]
    rw [test, e, Finsupp.linearCombination_single_index, smul_eq_mul, mul_one]
  have eq := h Z u
  rw [hu, hu] at eq
  exact eq

end Gromov.Universal
end
