module

public import gromov.curved.convergence.weight

@[expose] public section

/-! Weighted absolute convergence expressed by finite sums. The index k
increases as the polydisc shrinks. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k l : ℕ} {a b : Multi n} {f g : Series n} {c d : ℝ}

def rad (k : ℕ) (a : Multi n) : ℝ := ((weight a : ℝ)^k)⁻¹

def mass (k : ℕ) (f : Series n) (a : Multi n) : ℝ := |coeff a f| * rad k a

def Bound (f : Series n) (k : ℕ) (c : ℝ) : Prop :=
  ∀ s : Finset (Multi n), ∑ a ∈ s, mass k f a ≤ c

def Converges (f : Series n) : Prop := ∃ k c, Bound f k c

lemma rad_pos (k : ℕ) (a : Multi n) : 0 < rad k a := by
  have := weight_pos a
  unfold rad
  positivity

lemma rad_mul (k : ℕ) (a b : Multi n) : rad k (a+b) = rad k a * rad k b := by
  simp [rad,weight_add,mul_pow,mul_comm]

lemma rad_le {k l : ℕ} (h : k ≤ l) (a : Multi n) : rad l a ≤ rad k a := by
  have ha : (1 : ℝ) ≤ weight a := by exact_mod_cast weight_pos a
  simpa only [rad,one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha h)

lemma mass_nonneg (k : ℕ) (f : Series n) (a : Multi n) : 0 ≤ mass k f a :=
  mul_nonneg (abs_nonneg _) (rad_pos _ _).le

lemma mass_pos (k : ℕ) (h : coeff a f ≠ 0) : 0 < mass k f a :=
  mul_pos (abs_pos.mpr h) (rad_pos _ _)

lemma Bound.nonneg (h : Bound f k c) : 0 ≤ c := by simpa using h ∅

lemma Bound.weaken (h : Bound f k c) (hle : c ≤ d) : Bound f k d := fun s => (h s).trans hle

lemma Bound.mono (h : Bound f k c) (hle : k ≤ l) : Bound f l c := by
  intro s
  exact (Finset.sum_le_sum (s := s) (fun a _ =>
    mul_le_mul_of_nonneg_left (rad_le hle a) (abs_nonneg _))).trans (h s)

lemma Bound.single (h : Bound f k c) (a : Multi n) : mass k f a ≤ c := by
  simpa using h {a}

lemma bound_zero (n k : ℕ) : Bound (0 : Series n) k 0 := by
  intro s
  simp [mass]

lemma Bound.neg (h : Bound f k c) : Bound (-f) k c := by
  intro s
  simpa only [mass,map_neg,abs_neg] using h s

lemma Bound.add (h : Bound f k c) (h' : Bound g k d) : Bound (f+g) k (c+d) := by
  intro s
  refine le_trans ?_ (add_le_add (h s) (h' s))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [mass,map_add,mass,mass,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (rad_pos _ _).le

lemma Bound.sub (h : Bound f k c) (h' : Bound g k d) : Bound (f-g) k (c+d) :=
  by rw [sub_eq_add_neg]; exact h.add h'.neg

lemma bound_monomial (k : ℕ) (a : Multi n) (c : ℝ) :
    Bound (monomial a c) k (|c| * rad k a) := by
  classical
  intro s
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp [mass]
    · intro b _ h
      simp [mass,coeff_monomial,h]
  · have hh : ∀ b ∈ s, mass k (monomial a c) b = 0 := by
      intro b hb
      have h : b ≠ a := by rintro rfl; contradiction
      simp [mass,coeff_monomial,h]
    rw [Finset.sum_eq_zero hh]
    exact mul_nonneg (abs_nonneg _) (rad_pos _ _).le

end Gromov.Curved.Convergence
