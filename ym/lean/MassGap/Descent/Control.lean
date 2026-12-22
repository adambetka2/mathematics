module

public import MassGap.Descent.Test

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Descent.Control

def triangle (i j : Fin 3) : ℝ := if i = j then 2 else -1

theorem cancellations (x : Fin 3 → ℝ) :
    form triangle x = 3*(∑ i, x i^2) - (∑ i, x i)^2 := by
  norm_num [form,triangle,Fin.sum_univ_three]
  ring

theorem strict_rows :
    (∀ x : Fin 3 → ℝ, form triangle x ≤ 3 * ∑ i, x i ^ 2) ∧
    ¬ ∃ h : Fin 3 → ℝ, (∀ i, 0 < h i) ∧ ∀ i, ∑ j, |triangle i j| * h j ≤ 3 * h i := by
  refine ⟨fun x => by rw [cancellations]; linarith [sq_nonneg (∑ i, x i)],?_⟩
  rintro ⟨h,hpos,hr⟩
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  norm_num [triangle,Fin.sum_univ_three] at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂,hpos 0,hpos 1,hpos 2]

theorem ceiling {N : ℕ} {B M : ℝ} (hb : Budget N B M) :
    B ≤ 1 / (2097152 * (2 * cost 0)) := by
  have hl : length 0 ≤ length N := by
    unfold length
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hc : cost 0 ≤ cost N := by
    unfold cost
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold length; positivity) hl 5) (by norm_num)
  have he := cost_pos 0
  rw [le_div_iff₀ (by positivity)]
  linarith only [hb.small,mul_le_mul_of_nonneg_right hc hb.low]

theorem massless {N : ℕ} {B M : ℝ} (h : (7/32:ℝ) / (512*(2*π)^3) ≤ B) :
    ¬ Budget N B M := by
  intro hb
  have hpi := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π)
    (show 2*π ≤ (8:ℝ) by linarith only [Real.pi_le_four]) 3
  have hh : (7/32:ℝ) / (512*8^3) ≤ B :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpi (by norm_num : (0:ℝ) ≤ 512))).trans h
  have hr := hh.trans (ceiling hb)
  norm_num [cost,length] at hr

theorem possible : Budget 192 ((1:ℝ)/10^27) 1 := by
  constructor <;> norm_num [cost,length]

end YMMassGap.Descent.Control
