module

public import MassGap.SelfRotor.Combine

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

theorem memory {η t Q D C : ℝ} (ht : 0 ≤ t) (hs : 1-η ≤ D)
    (hq : Q ≤ 4*η) (evolution : D-C ≤ t*Q) : 1-(1+4*t)*η ≤ C := by
  nlinarith only [hs,evolution,mul_le_mul_of_nonneg_left hq ht]

theorem soft {η κ Q D : ℝ} (hk : 0 < κ) (he : 0 ≤ η) (hu : η ≤ 1/2)
    (hs : 1-η ≤ D) (hq : Q ≤ 4*η) :
    κ*Q/D ≤ 8*κ*η := by
  rw [div_le_iff₀ (by linarith : 0 < D)]
  have hd : 1/2 ≤ D := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hq hk.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hk.le he)]

theorem wilson {a b bad : ℝ} (difference : b-2*a+1 ≤ 4*bad) :
    b-a^2 ≤ 4*bad := by
  nlinarith only [difference,sq_nonneg (a-1)]

theorem persistence {C τ : ℝ} {G κ D : ℕ → ℝ} (hτ : 0 ≤ τ)
    (hg : Tendsto G atTop atTop)
    (hk : ∀ᶠ n in atTop, κ n ≤ exp (G n / 4))
    (h : ∀ᶠ n in atTop, 1-(1+4*κ n*τ)*exp (2*C-3*G n/8) ≤ D n ∧ D n ≤ 1) :
    Tendsto D atTop (𝓝 1) := by
  have he : Tendsto (fun n => exp (2*C-G n/8)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop (8*(2*C-y)))] with n hn
    linarith
  have hl := (he.const_mul (1+4*τ)).const_sub 1
  rw [mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (h.mono fun _ hn => hn.2)
  filter_upwards [hk,h,hg.eventually (eventually_ge_atTop 0)] with n hn hd hp
  apply le_trans _ hd.1
  apply sub_le_sub_left
  have hi : 1 ≤ exp (G n/4) := one_le_exp_iff.mpr (by positivity)
  have hc : 1+4*κ n*τ ≤ (1+4*τ)*exp (G n / 4) := by
    nlinarith only [hi,mul_le_mul_of_nonneg_right hn hτ]
  apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [mul_assoc,← exp_add,show G n/4+(2*C-3*G n/8)=2*C-G n/8 by ring]

theorem frozen {K : ℕ → ℝ} (m : Matches K 1) {h d : ℝ} (hh : 0 < h) (hd : 0 < d)
    {J : ℕ → ℝ} (s : Matches J 1) :
    ∀ᶠ n in atTop, exp (-d*h)*K n < J n := by
  have he : exp (-d*h)*1 < (1:ℝ) := by
    rw [mul_one,exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith) hh
  exact ((cumulant_limit m).const_mul _).eventually_lt (cumulant_limit s) he

theorem normalized {p q a ε : ℝ} (hu : ε < 1)
    (hp : 1-ε ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hl : q ≤ p) (ha : |q-a| ≤ ε) :
    |q/p-a| ≤ 2*ε := by
  have h : 0 < p := by linarith
  have lo : q ≤ q/p := (le_div_iff₀ h).mpr (by nlinarith)
  have hi : q/p ≤ q+ε := (div_le_iff₀ h).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hp h.le])
  rw [abs_le]
  constructor <;> linarith only [lo,hi,(abs_le.mp ha).1,(abs_le.mp ha).2]

end YMMassGap.SelfRotor
