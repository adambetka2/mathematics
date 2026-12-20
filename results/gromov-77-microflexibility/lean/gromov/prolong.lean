module

public import gromov.universal

@[expose] public section

/-! Identification of the finite adjoint matrix with rows of the universal
differential module. Work in a free module, so polynomial coefficients
can depend on X but never on the density being recovered. -/

set_option autoImplicit false
noncomputable section

open MvPolynomial
open Gromov.Jets

namespace Gromov.Universal

variable {n q k : ℕ}

lemma word_test (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) (r : Fin q)
    (p : SymSlot n) (l : List (Fin n)) (a b : MI n) :
    atJet Z (test q u (wordD q l (Finsupp.single (p,a) (X (r,b))))) =
      wordMul l (fun c => u (p, c + a)) (fun c => Z r (c + b)) := by
  induction l generalizing a b with
  | nil =>
    change atJet Z (test q u (Finsupp.single (p,a) (X (r,b)))) = _
    rw [test_single]
    simp [atJet, wordMul, mul_comm]
  | cons i l ih =>
    change atJet Z (test q u (wordD q l (next q i (Finsupp.single (p,a) (X (r,b)))))) = _
    rw [next_single, total_X, map_add, map_add, map_add]
    simp only [inc, ih, wordMul]
    unfold delta
    simp only [add_assoc, add_comm (unitMI i)]
    rw [add_comm]

def summand (r : Fin q) (p : SymSlot n) (i j : Fin n) : Row n q :=
  next q i (Finsupp.single (p,0) (X (r,unitMI j)))

def F (n q : ℕ) (r : Fin q) : Row n q :=
  ∑ p : SymSlot n, (summand r p p.out.1 p.out.2 + summand r p p.out.2 p.out.1)

def observed (r : Fin q) (a : MI n) : Row n q :=
  (C (1/2 : ℝ) : RingX n q) • wordD q (word_exists a).choose (F n q r)

lemma observed_mem (r : Fin q) (a : MI n) :
    observed r a ∈ equations (F n q) :=
  (equations (F n q)).smul_mem (C (1/2 : ℝ)) (word_mem _ r (word_exists a).choose)

lemma summand_test (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) (r : Fin q)
    (p : SymSlot n) (i j : Fin n) (a : MI n) :
    atJet Z (test q u (wordD q (word_exists a).choose (summand r p i j))) =
      times (fun c => u (p,c)) (delta j (Z r)) (a + unitMI i) := by
  have hd : ∀ s, (i :: (word_exists a).choose).count s = (a + unitMI i) s := by
    intro s
    by_cases h : i = s
    · subst s; simp [(word_exists a).choose_spec, unitMI]
    · simp [(word_exists a).choose_spec, unitMI, h, Ne.symm h]
  rw [times_word _ _ _ _ hd]
  have ht := word_test Z u r p (i :: (word_exists a).choose) 0 (unitMI j)
  simp only [add_zero] at ht
  exact ht

def restrictDensity (k : ℕ) (u : Slot n → ℝ) : Density n k :=
  fun p => u (p.1, coord p.2)

lemma agrees (u : Slot n → ℝ) (p : SymSlot n) (a : Box n k) (i : Fin n)
    (Y : Scalar n ℝ) :
    times (fun c => u (p,c)) Y (coord a + unitMI i) =
      times (extend (restrictDensity k u) p) Y (coord a + unitMI i) := by
  rw [times_symm, times_symm (extend _ p)]
  apply times_agree
  intro b hb
  have le (j : Fin n) : b j < k+1 := by
    have ha : coord a j < k := (a j).isLt
    have h := hb j
    simp only [Pi.add_apply, unitMI] at h
    split at h <;> omega
  unfold extend
  rw [dite_eq_left le]
  rfl

theorem observed_test (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ)
    (r : Fin q) (a : Box n k) :
    atJet Z (test q u (observed r (coord a))) =
      adjointPencil n k q Z (restrictDensity k u) (r,a) := by
  rw [adjoint_eval]
  unfold observed F
  rw [map_smul, smul_eq_mul, map_mul]
  have hc : atJet Z (C (1/2 : ℝ)) = 1/2 := MvPolynomial.eval_C _
  rw [hc, map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_add, map_add, map_add, summand_test, summand_test, agrees, agrees]
  unfold component
  ring

end Gromov.Universal
end
