import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace YMMassGap.HuberContraction

open BigOperators

noncomputable def huber (t x : ℝ) : ℝ :=
  if |x| ≤ t then x ^ 2 / 2 else t * |x| - t ^ 2 / 2

theorem huber_dual {t x : ℝ} (ht : 0 ≤ t) :
    (∀ z : ℝ, |z| ≤ t → z * x - z ^ 2 / 2 ≤ huber t x) ∧
      ∃ z : ℝ, |z| ≤ t ∧ z * x - z ^ 2 / 2 = huber t x := by
  refine ⟨?_, ?_⟩
  · intro z hz
    unfold huber
    split_ifs with hx
    · nlinarith [sq_nonneg (x - z)]
    · push Not at hx
      have hzx : z * x ≤ |z| * |x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h1 : |z| * |x| - |z| ^ 2 / 2 ≤ t * |x| - t ^ 2 / 2 := by
        nlinarith [abs_nonneg z]
      rw [sq_abs] at h1
      linarith
  · unfold huber
    split_ifs with hx
    · exact ⟨x, hx, by ring⟩
    · push Not at hx
      rcases le_total 0 x with hx0 | hx0
      · refine ⟨t, by rw [abs_of_nonneg ht], ?_⟩
        rw [abs_of_nonneg hx0]
      · refine ⟨-t, by rw [abs_neg, abs_of_nonneg ht], ?_⟩
        rw [abs_of_nonpos hx0]; ring

theorem huber_contraction {ι_y ι_x ι_e : Type*} [Fintype ι_y] [Fintype ι_x] [Fintype ι_e]
    (D₁ : ι_y → ι_x → ℝ) (D₂ : ι_y → ι_e → ℝ) (u : ι_x → ℝ) (w : ι_e → ℝ) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hcol : ∀ x : ι_x, ∑ y : ι_y, |D₁ y x| ≤ α)
    (hiso : ∀ z : ι_y → ℝ,
      (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) ^ 2) +
        (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) ^ 2) ≤ ∑ y : ι_y, (z y) ^ 2) :
    ∑ y : ι_y, huber t ((∑ x : ι_x, D₁ y x * u x) + (∑ e : ι_e, D₂ y e * w e)) ≤
      (∑ x : ι_x, huber (α * t) (u x)) + (1 / 2 : ℝ) * ∑ e : ι_e, (w e) ^ 2 := by
  let v : ι_y → ℝ := fun y => (∑ x : ι_x, D₁ y x * u x) + (∑ e : ι_e, D₂ y e * w e)
  choose z hz_abs hz_eq using fun y => (huber_dual (x := v y) ht).2
  have hsum_eq : ∑ y : ι_y, huber t (v y) =
      (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x) +
      (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e) -
      (1 / 2 : ℝ) * ∑ y : ι_y, (z y) ^ 2 := by
    have h1 : ∑ y : ι_y, huber t (v y) = ∑ y : ι_y, (z y * v y - (z y) ^ 2 / 2) :=
      Finset.sum_congr rfl fun y _ => (hz_eq y).symm
    have h2 : ∑ y : ι_y, z y * v y =
        (∑ y : ι_y, ∑ x : ι_x, D₁ y x * z y * u x) +
        (∑ y : ι_y, ∑ e : ι_e, D₂ y e * z y * w e) := by
      dsimp [v]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;>
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
    have hswap1 : ∑ y : ι_y, ∑ x : ι_x, D₁ y x * z y * u x =
        ∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul ..).symm
    have hswap2 : ∑ y : ι_y, ∑ e : ι_e, D₂ y e * z y * w e =
        ∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul ..).symm
    have hhalf : ∑ y : ι_y, (z y) ^ 2 / 2 = (1 / 2 : ℝ) * ∑ y : ι_y, (z y) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, Finset.sum_sub_distrib, h2, hswap1, hswap2, hhalf]
  have hD1_bound : ∀ x : ι_x, |∑ y : ι_y, D₁ y x * z y| ≤ α * t := fun x => by
    calc |∑ y : ι_y, D₁ y x * z y|
        ≤ ∑ y : ι_y, |D₁ y x * z y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : ι_y, |D₁ y x| * t := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz_abs y) (abs_nonneg _)
      _ = (∑ y : ι_y, |D₁ y x|) * t := (Finset.sum_mul ..).symm
      _ ≤ α * t := mul_le_mul_of_nonneg_right (hcol x) ht
  have hx_term : ∑ x : ι_x, ((∑ y : ι_y, D₁ y x * z y) * u x - (∑ y : ι_y, D₁ y x * z y) ^ 2 / 2) ≤
      ∑ x : ι_x, huber (α * t) (u x) :=
    Finset.sum_le_sum fun x _ => (huber_dual (mul_nonneg hα ht)).1 _ (hD1_bound x)
  have he_term : ∑ e : ι_e, ((∑ y : ι_y, D₂ y e * z y) * w e - (∑ y : ι_y, D₂ y e * z y) ^ 2 / 2) ≤
      (1 / 2 : ℝ) * ∑ e : ι_e, (w e) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    nlinarith [sq_nonneg (w e - ∑ y : ι_y, D₂ y e * z y)]
  have hsplit_x : ∑ x : ι_x, ((∑ y : ι_y, D₁ y x * z y) * u x - (∑ y : ι_y, D₁ y x * z y) ^ 2 / 2) =
      (∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) * u x) -
        (1 / 2 : ℝ) * ∑ x : ι_x, (∑ y : ι_y, D₁ y x * z y) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => by ring
  have hsplit_e : ∑ e : ι_e, ((∑ y : ι_y, D₂ y e * z y) * w e - (∑ y : ι_y, D₂ y e * z y) ^ 2 / 2) =
      (∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) * w e) -
        (1 / 2 : ℝ) * ∑ e : ι_e, (∑ y : ι_y, D₂ y e * z y) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ => by ring
  have hiso_z := hiso z
  change ∑ y : ι_y, huber t (v y) ≤ _
  rw [hsum_eq]
  linarith

end YMMassGap.HuberContraction
