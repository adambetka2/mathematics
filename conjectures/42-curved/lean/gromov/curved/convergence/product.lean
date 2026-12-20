module

public import gromov.curved.convergence.norm
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

/-! Submultiplicativity of the absolute bounds and the subring of convergent
multivariate real series. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k l : ℕ} {a b : Multi n} {f g : Series n} {c d : ℝ}

lemma mass_mul (k : ℕ) (f g : Series n) (a : Multi n) :
    mass k (f*g) a ≤ ∑ t ∈ Finset.antidiagonal a, mass k f t.1 * mass k g t.2 := by
  rw [mass,coeff_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (rad_pos _ _).le) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  rw [← Finset.mem_antidiagonal.mp ht,rad_mul,mass,mass,abs_mul]
  exact le_of_eq (by ring)

lemma Bound.mul (h : Bound f k c) (h' : Bound g k d) : Bound (f*g) k (c*d) := by
  classical
  intro s
  let T := s.biUnion Finset.antidiagonal
  let P := T.image Prod.fst
  let Q := T.image Prod.snd
  have hd : (s : Set (Multi n)).PairwiseDisjoint Finset.antidiagonal := by
    intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hxy ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂))
  have hs : T ⊆ P ×ˢ Q := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
  refine le_trans (Finset.sum_le_sum fun a (_ : a ∈ s) => mass_mul k f g a) ?_
  rw [← Finset.sum_biUnion hd]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun t _ _ =>
    mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _))) ?_
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul (h P) (h' Q) (Finset.sum_nonneg fun _ _ => mass_nonneg _ _ _) h.nonneg

lemma mono_converges (a : Multi n) (c : ℝ) : Converges (monomial a c) :=
  ⟨0,_,bound_monomial _ _ _⟩

lemma C_converges (c : ℝ) : Converges (MvPowerSeries.C c : Series n) :=
  mono_converges 0 c

lemma Converges.add (h : Converges f) (g' : Converges g) : Converges (f+g) := by
  obtain ⟨k,c,h⟩ := h
  obtain ⟨l,d,g'⟩ := g'
  exact ⟨max k l,_,(h.mono (le_max_left _ _)).add (g'.mono (le_max_right _ _))⟩

lemma Converges.neg (h : Converges f) : Converges (-f) := by
  obtain ⟨k,c,h⟩ := h
  exact ⟨k,c,h.neg⟩

lemma Converges.mul (h : Converges f) (g' : Converges g) : Converges (f*g) := by
  obtain ⟨k,c,h⟩ := h
  obtain ⟨l,d,g'⟩ := g'
  exact ⟨max k l,_,(h.mono (le_max_left _ _)).mul (g'.mono (le_max_right _ _))⟩

def ringOf (n : ℕ) : Subring (Series n) where
  carrier := {f | Converges f}
  one_mem' := by simpa using (C_converges (n := n) 1)
  zero_mem' := ⟨0,0,bound_zero n 0⟩
  add_mem' := Converges.add
  mul_mem' := Converges.mul
  neg_mem' := Converges.neg

abbrev Germ (n : ℕ) := ↥(ringOf n)

end Gromov.Curved.Convergence
