module

public import MassGap.Descent.Test

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Descent.Wedge
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def insert (F : ι → κ → ℝ) (J : κ → κ → ℝ) (a c : ι) :=
  ∑ b, ∑ d, J b d * (F a b * F c d)

def signed (F : ι → κ → ℝ) (J : κ → κ → ℝ) (a c : ι) :=
  ∑ b, ∑ d, J b d * (F a b * F c d - F a d * F c b)

variable (F : ι → κ → ℝ) (J : κ → κ → ℝ) (hj : ∀ b d, J b d = -J d b)
include hj

omit [Fintype ι] in
theorem skew (a c : ι) : insert F J a c = -insert F J c a := by
  unfold insert
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro d _
  rw [hj d b]
  ring

omit [Fintype ι] in
theorem minor (a c : ι) : signed F J a c = 2 * insert F J a c := by
  have he : signed F J a c = insert F J a c - insert F J c a := by
    unfold signed insert
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [he,skew F J hj c a]
  ring

theorem rows (h : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ a, 0 < h a)
    (hr : ∀ a, ∑ b, |signed F J a b| * h b ≤ 2*c*h a) (a : ι) :
    ∑ b, |∑ r, insert F J r a * insert F J r b| * h b ≤ c^2 * h a := by
  have hl (r : ι) : ∑ b, |insert F J r b| * h b ≤ c*h r := by
    have hu := hr r
    simp only [minor F J hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      mul_assoc,← mul_sum] at hu
    linarith only [hu]
  calc
    _ ≤ ∑ b, ∑ r, |insert F J r a| * (|insert F J r b| * h b) := by
      refine sum_le_sum fun b _ => ?_
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hp b).le).trans ?_
      simp only [abs_mul,sum_mul,mul_assoc]
      exact le_rfl
    _ = ∑ r, |insert F J r a| * ∑ b, |insert F J r b| * h b := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ r, |insert F J r a| * (c*h r) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hl r) (abs_nonneg _)
    _ = c * ∑ r, |insert F J a r| * h r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [skew F J hj r a,abs_neg]
      ring
    _ ≤ c^2 * h a := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl a) hc

omit [Fintype ι] in
theorem rank_one (u : ι → ℝ) (v : κ → ℝ) (a c : ι) :
    insert (fun i j => u i * v j) J a c = 0 := by
  let G := fun i j => u i * v j
  have hz : signed G J a c = 0 :=
    sum_eq_zero fun b _ => sum_eq_zero fun d _ => by dsimp [G]; ring
  rw [minor G J hj] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
end YMMassGap.Descent.Wedge
