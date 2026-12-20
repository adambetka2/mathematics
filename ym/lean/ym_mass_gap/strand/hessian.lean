module

public import ym_mass_gap.strand.defects

/-! The exact Ward row sum turns a signed second variation into a
nonnegative sum of differences. A nearest-neighbor interaction survives. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace YMMassGap.Strand

variable {ι : Type*} [Fintype ι]

def response (d : ℝ) (W : ι → ι → ℝ) (v : ι → ℝ) :=
  d * ∑ i, v i^2 - ∑ i, ∑ j, W i j * (v i * v j)

/-- Each index records one staple at one time. The weight repeats
across the four staples. -/
theorem signed {d : ℝ} (W : ι → ι → ℝ)
    (sym : ∀ i j, W i j = W j i) (ward : ∀ i, ∑ j, W i j = d) (v : ι → ℝ) :
    2 * response d W v = ∑ i, ∑ j, W i j * (v i-v j)^2 := by
  have a : ∑ i, ∑ j, W i j * v i^2 = d * ∑ i, v i^2 := by
    simp_rw [← sum_mul, ward]
    rw [mul_sum]
  have b : ∑ i, ∑ j, W i j * v j^2 = d * ∑ i, v i^2 := by
    rw [sum_comm]
    exact Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]) a
  have h (i j : ι) : W i j * (v i-v j)^2 =
      W i j * v i^2 + W i j * v j^2 - 2 * (W i j * (v i*v j)) := by ring
  simp_rw [h,sum_sub_distrib,sum_add_distrib,← mul_sum]
  unfold response
  linarith

theorem common {d : ℝ} (W : ι → ι → ℝ) (ward : ∀ i, ∑ j, W i j = d)
    (sym : ∀ i j, W i j = W j i) (a : ℝ) : response d W (fun _ => a) = 0 := by
  have h := signed W sym ward (fun _ => a)
  simp at h
  linarith

/-- R can include every pair on a common time slice and all pairs
on adjacent time slices, in both directions. -/
theorem retained {d c : ℝ} (W : ι → ι → ℝ)
    (sym : ∀ i j, W i j = W j i) (ward : ∀ i, ∑ j, W i j = d)
    (nn : ∀ i j, 0 ≤ W i j) (R : ι → Finset ι) (localCost : ∀ i, ∀ j ∈ R i, c ≤ W i j)
    (v : ι → ℝ) :
    c * (∑ i, ∑ j ∈ R i, (v i-v j)^2) ≤ 2 * response d W v := by
  rw [signed W sym ward, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
    (localCost i j hj) (sq_nonneg _))) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ =>
    mul_nonneg (nn i j) (sq_nonneg _))

/-- The extra ferromagnetic path around a time circle increases the
direct sign correlation. Products stand for the two path weights. -/
theorem two_paths {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    u ≤ (u+v)/(1+u*v) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+u*v)]
  have h : 0 ≤ 1-u^2 := by nlinarith
  linarith only [mul_nonneg h hv]

end YMMassGap.Strand
