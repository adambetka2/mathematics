module

public import MassGap.Bending.Spin.Gap

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Bending.YM.Spin

def price (n : ℝ) : ℝ := n*(n+2)/(n+1)

theorem price_nonneg {n : ℝ} (h : 0 ≤ n) : 0 ≤ price n := by unfold price;positivity

theorem price_le (n : ℕ) : price n ≤ cas n := by
  rcases n with _|n
  · norm_num [price,cas]
  · unfold price cas
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    push_cast
    linarith

theorem price_lower {n : ℝ} (h : 2 ≤ n) : 16/9*cas n ≤ (price n)^2 := by
  have hn : 0 < n := by linarith
  unfold price cas
  rw [div_pow,le_div_iff₀ (by positivity)]
  have he : 8*(n+1)^2 ≤ 9*n*(n+2) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ n*(n+2) by positivity)]

theorem pair_square {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    cas a*cas b/3 ≤ (price a*price b/3)^2 := by
  have hc : 0 ≤ cas a := by unfold cas;nlinarith
  have hd : 0 ≤ cas b := by unfold cas;nlinarith
  have h := mul_le_mul (price_lower ha) (price_lower hb)
    (show 0 ≤ 16/9*cas b by positivity) (sq_nonneg _)
  linarith only [h,mul_nonneg hc hd]

def factor (δ : ℝ) (i : ℕ) := if i = 0 then 1 else 1-2*δ

theorem tip (x : ℕ) (δ : ℝ) :
    ∑ i ∈ range (1+1), dim x i*(|drift 1 x i| * factor δ i)/mass 1 x =
    (1-δ)*(price 1*price (1+(x:ℝ))/3) := by
  have hp : 0 ≤ (x:ℝ) := by positivity
  have h₀ : 0 < drift 1 x 0 := by unfold drift cas;linarith
  have h₁ : drift 1 x 1 < 0 := by unfold drift cas;linarith
  rw [sum_range_succ,sum_range_succ,sum_range_zero]
  push_cast
  rw [abs_of_pos h₀,abs_of_neg h₁]
  simp only [factor,ite_true,one_ne_zero,ite_false,price,mass,drift,dim,cas]
  field_simp
  ring

theorem forced {w : ℝ → ℝ} (hw : w 1 = 3/2)
    (h : ∀ a x : ℕ, ∑ i ∈ range (a+1), dim x i*|drift a x i|/mass a x ≤
      w a*w (a+(x:ℝ))/3) (x : ℕ) :
    price (1+(x:ℝ)) ≤ w (1+(x:ℝ)) := by
  have h₀ := tip x 0
  have h₁ := h 1 x
  norm_num [factor,price] at h₀
  push_cast at h₁
  rw [hw] at h₁
  unfold price
  linarith only [h₀,h₁]

theorem weighted (a x : ℕ) :
    ∑ i ∈ range (a+1), dim x i*|drift a x i|/mass a x ≤
      price a*price (a+(x:ℝ))/3 := by
  by_cases ha : a = 0
  · subst a
    simp [dim,drift,cas,mass,price]
  by_cases h₁ : a = 1
  · subst a
    simpa [factor] using (tip x 0).le
  have ht : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  let c := price a*price (a+(x:ℝ))/3
  have hs : cas a*cas (a+(x:ℝ))/3 ≤ c^2 :=
    pair_square ht (by linarith only [ht,Nat.cast_nonneg (α:=ℝ) x])
  have hp : 0 < c := by
    have hu : 0 < (a:ℝ) := by linarith
    unfold c price
    positivity
  have hh (i : ℕ) :
      2*c*(dim x i*|drift a x i|) ≤ dim x i*(drift a x i)^2 + dim x i*c^2 := by
    have h := mul_nonneg (show 0 ≤ dim x i by unfold dim;positivity)
      (sq_nonneg (|drift a x i|-c))
    rw [sub_sq,sq_abs] at h
    linarith only [h]
  have hu := sum_le_sum (s:=range (a+1)) fun i _ => hh i
  rw [← mul_sum,sum_add_distrib,← sum_mul,moment,dimension] at hu
  have hm : 0 < mass a x := by unfold mass;positivity
  rw [← sum_div,div_le_iff₀ hm]
  change _ ≤ c*_
  exact le_of_mul_le_mul_left (by linarith only [hu,mul_le_mul_of_nonneg_left hs hm.le]) hp

end YMMassGap.Bending.YM.Spin
