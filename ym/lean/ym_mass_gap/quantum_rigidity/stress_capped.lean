module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-! Scalar estimates in §§5–7 of stress-capped.md. The Wilson score pairing,
frame estimates, spectral projections and their costs are analytic inputs. -/
@[expose] public section
namespace YMMassGap.StressCapped
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- At one pin, A is squared retained length, B is squared gradient length,
and e is the signed error in the pairing. No division at a null test. -/
theorem pointwise {A B e κ I η : K} (ha : 0 ≤ A) (hi : 0 ≤ I)
    (hk : 0 ≤ κ) (hη : 0 ≤ η) (hb : 0 ≤ B)
    (pairing : (A+e)^2 ≤ κ*A*I) (err : -(η/4)*B ≤ e) :
    A - η/2*B ≤ κ*I := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    exact (sub_nonpos.mpr (mul_nonneg (div_nonneg hη zero_le_two) hb)).trans (mul_nonneg hk hi)
  · apply le_of_mul_le_mul_left _ h
    linarith only [pairing, sq_nonneg e, mul_le_mul_of_nonneg_left err ha]

/-- Weighted finite version of (11). The high-covariance directions cost
at most η/2 of the total gradient. D measures the remaining exceptional part. -/
theorem averaged {ι : Type*} (s : Finset ι) (w A B D H I e : ι → K) {κ η : K}
    (hk : 0 ≤ κ) (hη : 0 ≤ η)
    (data : ∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ I i ∧
      B i = A i + D i + H i ∧ (A i + e i)^2 ≤ κ*A i*I i ∧ -(η/4)*B i ≤ e i)
    (budget : ∑ i ∈ s, w i * H i ≤ η/2 * ∑ i ∈ s, w i * B i) :
    max 0 ((1-η)*(∑ i ∈ s, w i * B i) - ∑ i ∈ s, w i * D i)
      ≤ κ * ∑ i ∈ s, w i * I i := by
  apply max_le
  · exact mul_nonneg hk (Finset.sum_nonneg fun i hi =>
      mul_nonneg (data i hi).1 (data i hi).2.2.2.1)
  have aux : ∑ i ∈ s, ((1-η/2)*(w i*B i) - w i*D i - w i*H i)
      ≤ ∑ i ∈ s, κ*(w i*I i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hw, ha, hb, hi', split, pair, err⟩ := data i hi
    have hp := pointwise ha hi' hk hη hb pair err
    have bound : (1-η/2)*B i - D i - H i ≤ κ*I i := by
      linarith only [hp, split]
    linarith only [mul_le_mul_of_nonneg_left bound hw]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at aux
  linarith only [aux, budget]

/-- Count small eigenvalues without making an assumption on their multiplicity.
The inverse moment is an input. -/
theorem count_small {ι : Type*} (s : Finset ι) (e : ι → K) (p : ℕ)
    {t r C : K} (hr : 0 < r) (ht : 0 ≤ t) (he : ∀ i ∈ s, 0 ≤ e i)
    (moment : ∑ i ∈ s, 1 / (e i+r)^p ≤ C) :
    ((s.filter (fun i => e i ≤ t)).card : K) ≤ C * (t+r)^p := by
  have term : ∀ i ∈ s, 0 ≤ 1 / (e i+r)^p := fun i hi =>
    div_nonneg zero_le_one (pow_nonneg (add_nonneg (he i hi) hr.le) _)
  let a := s.filter (fun i => e i ≤ t)
  have sub : a ⊆ s := Finset.filter_subset _ _
  have bound : ∑ _i ∈ a, (1:K)/(t+r)^p ≤ C := by
    refine le_trans (Finset.sum_le_sum (s := a) (g := fun i => 1 / (e i+r)^p) ?_) ?_
    · intro i hi
      have h := Finset.mem_filter.mp hi
      exact one_div_le_one_div_of_le (pow_pos (add_pos_of_nonneg_of_pos (he i h.1) hr) _)
        (pow_le_pow_left₀ (add_nonneg (he i h.1) hr.le) (add_le_add_left h.2 _) _)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg sub fun i hi _ => term i hi).trans moment
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at bound
  exact (div_le_iff₀ (pow_pos (add_pos_of_nonneg_of_pos ht hr) _)).mp bound

end YMMassGap.StressCapped
