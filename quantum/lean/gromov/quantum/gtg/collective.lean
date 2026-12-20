module

public import gromov.quantum.gtg.repair

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}

def mix (w : ι → K) (c : ι → ℝ) := ∑ i, c i • w i

def power (c : ι → ℝ) := ∑ i, (c i)^2

def response (j : ι → H) (x : H) := fun i => ⟪j i,x⟫

def Overlap (w : ι → K) (L : ℝ) : Prop :=
  ∀ c, ‖mix w c‖^2 ≤ L * power c

theorem matched (j : ι → H) (x : H) :
    ⟪mix j (response j x),x⟫ = power (response j x) := by
  simp only [mix, response, power, sum_inner, real_inner_smul_left, sq]

private theorem pair_bound (a b r : ℝ) :
    a * (b*r) ≤ (a^2*|r| + b^2*|r|)/2 := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) h]
  · rw [abs_of_nonpos h]
    nlinarith only [mul_nonneg (sq_nonneg (a+b)) (neg_nonneg.mpr h)]

theorem of_rows (h : ∀ i, ∑ k, |⟪w i,w k⟫| ≤ L) : Overlap w L := by
  intro c
  let f := fun i k => (c i)^2 * |⟪w i,w k⟫|
  have hf : ∑ i, ∑ k, f i k ≤ L * power c := by
    rw [power, mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm L]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  calc
    _ ≤ ∑ i, ∑ k, (f i k + f k i)/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
      unfold f
      rw [real_inner_comm (w k) (w i)]
      exact pair_bound _ _ _
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i k => f k i)]
      linarith

theorem cancel_power {c : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : (power c)^2 ≤ power c * b) : power c ≤ b := by
  by_contra! hlt
  nlinarith only [h, mul_pos (lt_of_le_of_lt hb hlt) (sub_pos.mpr hlt)]

/-- A collective witness lower bound, uniform in every admissible correction. -/
theorem Overlap.residual (h : Overlap j L) (hL : 0 ≤ L)
    {U : Submodule ℝ H} (null : ∀ i, ∀ y ∈ U, ⟪j i,y⟫ = 0)
    (x : H) {u : H} (hu : u ∈ U) :
    power (response j x) ≤ L * ‖x-u‖^2 := by
  let c := response j x
  have he : ⟪mix j c,x-u⟫ = power c := by
    rw [inner_sub_right, matched]
    simp [mix, sum_inner, real_inner_smul_left, null _ u hu, c]
  apply cancel_power (mul_nonneg hL (sq_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (mix j c) (x-u)) 2
  rw [sq_abs, he, mul_pow] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right (h c) (sq_nonneg _)).trans_eq (by ring))

end Gromov.Quantum.GTG
