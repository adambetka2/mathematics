import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Collective corner bounds for the SU(2) spatial slice

The representation identities and the Gibbs estimates are separate paper
arguments. These lemmas use the weighted Gauss identity, bound the total
corner cost and pass from four commuting corner eigenvalues to the price
of raising a square.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped InnerProductSpace
open Finset

namespace YMMassGap.Shift.GTGStar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Divide the Gauss constraint by the largest incident weight. -/
theorem gaussSum {ι : Type*} (s : Finset ι) (x : ι → E) (w : ι → ℝ)
    (bound : ∀ i ∈ s, ‖x i‖ ≤ 1) (cap : ∀ i ∈ s, w i ≤ 1)
    (largest : 2 ≤ ∑ i ∈ s, w i) (gauss : ∑ i ∈ s, w i • x i = 0) :
    ‖∑ i ∈ s, x i‖ ≤ (s.card : ℝ) - 2 := by
  calc
    _ = ‖∑ i ∈ s, (1 - w i) • x i‖ := by
      simp only [sub_smul, one_smul, sum_sub_distrib, gauss, sub_zero]
    _ ≤ ∑ i ∈ s, ‖(1 - w i) • x i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (1 - w i) := by
      apply sum_le_sum
      intro i hi
      have h := sub_nonneg.mpr (cap i hi)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
      exact mul_le_of_le_one_right h (bound i hi)
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      linarith

/-- x,y,z are the sums of opposite link pairs. Subtract one quarter
per corner, discarding at most u zero-zero corners. -/
theorem star (x y z : E) (k u : ℝ) (low : 2 ≤ k) (high : k ≤ 6)
    (discard : 2*u ≤ (6-k)*(5-k))
    (size : ‖x+y+z‖ ≤ k-2) :
    1/3 ≤ 3 - (⟪x,y⟫_ℝ + ⟪x,z⟫_ℝ + ⟪y,z⟫_ℝ)/2 - u/4 := by
  have pair : 3 * (⟪x,y⟫_ℝ + ⟪x,z⟫_ℝ + ⟪y,z⟫_ℝ) ≤ ‖x+y+z‖^2 := by
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
    have h := add_nonneg (add_nonneg (sq_nonneg ‖x-y‖) (sq_nonneg ‖x-z‖))
        (sq_nonneg ‖y-z‖)
    simp only [norm_sub_sq_real] at h
    linarith
  have sq := pow_le_pow_left₀ (norm_nonneg _) size 2
  nlinarith only [pair,sq,discard,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high),high]

private theorem pairs {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) :
    a+b+c+d-1 ≤ a*b+a*c+a*d+b*c+b*d+c*d := by
  have lab := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have lcd := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hd.2)
  have s := mul_nonneg lab lcd
  nlinarith only [s, mul_nonneg (mul_nonneg ha.1 hb.1) hc.1,
    mul_nonneg (mul_nonneg ha.1 hb.1) hd.1,
    mul_nonneg (mul_nonneg hc.1 hd.1) hb.1,
    mul_nonneg (mul_nonneg hc.1 hd.1) (mul_nonneg ha.1 (sub_nonneg.mpr hb.2))]

/-- On an active square r is the sum of the four harmonic degrees.
Each normalized factor dominates 1/(r+1). -/
theorem face {a b c d r : ℝ} (hr : 1 ≤ r)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (la : 1 ≤ (r+1)*a) (lb : 1 ≤ (r+1)*b)
    (lc : 1 ≤ (r+1)*c) (ld : 1 ≤ (r+1)*d) :
    (a+b+c+d-1)/96 ≤ r^2/4 * (a*b*c*d) := by
  have t {u v : ℝ} (hu : 1 ≤ (r+1)*u) (hv : 1 ≤ (r+1)*v) :
      1 ≤ (r+1)^2*(u*v) := by
    rw [show (r+1)^2*(u*v) = ((r+1)*u)*((r+1)*v) by ring]
    exact one_le_mul_of_one_le_of_one_le hu hv
  have h := mul_le_mul_of_nonneg_right
    (show (r+1)^2 ≤ 4*r^2 by nlinarith) (mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hc.1) hd.1)
  linarith only [pairs ha hb hc hd,h,
    mul_le_mul_of_nonneg_left (t la lb) (mul_nonneg hc.1 hd.1),
    mul_le_mul_of_nonneg_left (t la lc) (mul_nonneg hb.1 hd.1),
    mul_le_mul_of_nonneg_left (t la ld) (mul_nonneg hb.1 hc.1),
    mul_le_mul_of_nonneg_left (t lb lc) (mul_nonneg ha.1 hd.1),
    mul_le_mul_of_nonneg_left (t lb ld) (mul_nonneg ha.1 hc.1),
    mul_le_mul_of_nonneg_left (t lc ld) (mul_nonneg ha.1 hb.1)]

/-- Sum over active vertices and active faces after matching the two
counts of the corner contribution. -/
theorem collective {ι κ : Type*} (V : Finset ι) (P : Finset κ)
    (starCost : ι → ℝ) (faceCost energy : κ → ℝ)
    (stars : ∀ i ∈ V, 1/3 ≤ starCost i)
    (matchCost : ∑ i ∈ V, starCost i ≤ ∑ p ∈ P, faceCost p)
    (faces : ∀ p ∈ P, faceCost p / 96 ≤ energy p) :
    (V.card : ℝ)/288 ≤ ∑ p ∈ P, energy p := by
  have h := sum_le_sum stars
  have g := sum_le_sum faces
  rw [← sum_div] at g
  rw [sum_const,nsmul_eq_mul] at h
  linarith

end YMMassGap.Shift.GTGStar

#print axioms YMMassGap.Shift.GTGStar.gaussSum
#print axioms YMMassGap.Shift.GTGStar.star
#print axioms YMMassGap.Shift.GTGStar.face
#print axioms YMMassGap.Shift.GTGStar.collective
