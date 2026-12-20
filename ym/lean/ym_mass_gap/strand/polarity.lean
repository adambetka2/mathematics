module

public import ym_mass_gap.strand.hessian

/-! A coordinate sign comparison for the alternating column.
The finite group can be the product of independent sign flips at all sites. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace YMMassGap.Strand

variable {G : Type*} [Group G] [Fintype G]

private theorem bare (χ : G →* ℝ) : 0 ≤ ∑ x, χ x := by
  by_cases h : ∀ g, χ g = 1
  · simp [h]
  push Not at h
  obtain ⟨g,hg⟩ := h
  have he : χ g * (∑ x, χ x) = ∑ x, χ x := by
    simp_rw [mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) χ
  have hz : (χ g - 1) * (∑ x, χ x) = 0 := by linarith
  exact le_of_eq (mul_eq_zero.mp hz |>.resolve_left (sub_ne_zero.mpr hg)).symm

/-- All one-sign and pair-sign couplings in the conditional law are
nonnegative. Every sign product then has nonnegative expectation. -/
theorem polarity {ι : Type*} (s : Finset ι) (J : ι → ℝ)
    (κ : ι → G →* ℝ) (sgn : ∀ i g, κ i g = 1 ∨ κ i g = -1)
    (ferro : ∀ i, 0 ≤ J i) (χ : G →* ℝ) :
    0 ≤ ∑ x, χ x * exp (∑ i ∈ s, J i * κ i x) := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty => simpa using bare χ
  | @insert i s hi ih =>
    let c := (exp (J i) + exp (-J i))/2
    let d := (exp (J i) - exp (-J i))/2
    have hc : 0 ≤ c := by unfold c; positivity
    have hd : 0 ≤ d := by
      unfold d
      have h := exp_le_exp.mpr (show -J i ≤ J i by linarith [ferro i])
      linarith
    have eq (x : G) : χ x * exp (∑ j ∈ insert i s, J j * κ j x) =
        c * (χ x * exp (∑ j ∈ s, J j * κ j x)) +
        d * ((χ * κ i) x * exp (∑ j ∈ s, J j * κ j x)) := by
      rw [sum_insert hi,exp_add,MonoidHom.mul_apply]
      unfold c d
      rcases sgn i x with h|h
      · rw [h,mul_one]; ring
      · rw [h,mul_neg_one]; ring
    simp_rw [eq,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg hc (ih χ)) (mul_nonneg hd (ih (χ * κ i)))

/-- After one ball integration at each endpoint the two directed
neighbor contributions are both positive. -/
theorem bridge {D b s y left right v : ℝ}
    (hb : 0 ≤ b)
    (hleft : b*s*y / D^2 ≤ left) (hright : b*s*y / D^2 ≤ right)
    (first : b*(left+right) ≤ v) :
    2*b^2*s*y / D^2 ≤ v := by
  linarith only [mul_le_mul_of_nonneg_left hleft hb, mul_le_mul_of_nonneg_left hright hb,
    first,show 2*b^2*s*y / D^2 = b*(b*s*y / D^2)+b*(b*s*y / D^2) by ring]

end YMMassGap.Strand
