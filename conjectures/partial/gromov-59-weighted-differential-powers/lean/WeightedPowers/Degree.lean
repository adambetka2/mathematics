module

public import WeightedPowers.Differential
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma deg_le {P : Poly n} {m : Fin n →₀ ℕ} (hm : m ∈ P.support) :
    m.degree ≤ P.totalDegree := le_totalDegree hm

lemma deg_all {P : Poly n} {d : ℕ} (h : ∀ m ∈ P.support, m.degree ≤ d) :
    P.totalDegree ≤ d := Finset.sup_le h

lemma deg_attained {P : Poly n} (hp : P ≠ 0) :
    ∃ m ∈ P.support, P.totalDegree = m.degree :=
  Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hp) _

lemma derivative_degree (P : Poly n) (i : Fin n) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  apply deg_all
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hh := deg_le (P := P) (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [map_add, Finsupp.degree_single] at hh
  omega

lemma directional_degree (P : Poly n) (v : Point n) :
    (directional P v).totalDegree ≤ P.totalDegree - 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using derivative_degree P i)

lemma top_partial {P : Poly n} (hp : 0 < P.totalDegree) :
    ∃ i : Fin n, pderiv i P ≠ 0 ∧ (pderiv i P).totalDegree + 1 = P.totalDegree := by
  obtain ⟨m,hm,hd⟩ := deg_attained (P := P) (by rintro rfl; simp at hp)
  have h : m ≠ 0 := by intro e; rw [e,map_zero] at hd; omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
  have hs : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have ha := tsub_add_cancel_of_le hs
  have hh : m - Finsupp.single i 1 ∈ (pderiv i P).support := by
    rw [mem_support_iff, coeff_pderiv, ha]
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
  have hl := deg_le hh
  have hu := derivative_degree P i
  have e := congrArg Finsupp.degree ha
  rw [map_add, Finsupp.degree_single] at e
  exact ⟨i, support_nonempty.mp ⟨_, hh⟩, by omega⟩

lemma partial_eq (P : Poly n) (i : Fin n) :
    directional P (Pi.single i 1) = pderiv i P := by
  simp [directional, Pi.single_apply]

def radial (P : Poly n) : Poly n := ∑ i, X i * pderiv i P

lemma radial_apply (P : Poly n) (x : Point n) :
    fderiv ℝ (applyPoly P) x x = eval x (radial P) := by
  simp [direction,radial,directional,mul_comm]

lemma coeff_radial (P : Poly n) (m : Fin n →₀ ℕ) :
    (radial P).coeff m = P.coeff m * m.degree := by
  rw [radial, coeff_sum, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_mul']
  split
  next h =>
    have hi := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi),
      Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
  next h => simp [Finsupp.notMem_support_iff.mp h]

lemma radial_degree {P : Poly n} (hp : 0 < P.totalDegree) :
    radial P ≠ 0 ∧ (radial P).totalDegree = P.totalDegree := by
  obtain ⟨m,hm,hd⟩ := deg_attained (P := P) (by rintro rfl; simp at hp)
  have ht : m ∈ (radial P).support := by
    rw [mem_support_iff, coeff_radial, ← hd]
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
  refine ⟨support_nonempty.mp ⟨_,ht⟩,le_antisymm ?_ (hd ▸ deg_le ht)⟩
  apply deg_all
  intro u hu
  rw [mem_support_iff,coeff_radial] at hu
  exact deg_le (mem_support_iff.mpr (left_ne_zero_of_mul hu))

end Wave3.Weighted.EvenPowers
end
