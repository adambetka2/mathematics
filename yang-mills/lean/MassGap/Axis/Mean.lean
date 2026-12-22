module

public import MassGap.Axis.Slab
public import MassGap.Descent.Infrared

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace YMMassGap.Axis

variable {u : ℕ → ℝ}

theorem history_step (u : ℕ → ℝ) (j : ℕ) :
    history u (j+1) = (history u j + u j)/2 := by
  unfold history
  rw [sum_range_succ, show j + 1 - j = 1 by omega, pow_one, add_div, sum_div]
  refine congrArg (· + u j/2) (sum_congr rfl fun r hr => ?_)
  rw [Nat.succ_sub (mem_range.mp hr).le,pow_succ]
  ring

theorem history_sum (u : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, history u j) + 2 * history u n = ∑ j ∈ range n, u j := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,history_step]
    linarith only [ih]

theorem history_nonneg (hu : ∀ i, 0 ≤ u i) (j : ℕ) : 0 ≤ history u j :=
  sum_nonneg fun r _ => div_nonneg (hu r) (by positivity)

def price (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (3 * 2^22 + 8) * u j + 8 * 12^5 * history u j

def SmallMean (u : ℕ → ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∑ j ∈ range n, u j ≤ (n:ℝ) / 10^25

theorem price_sum (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    ∑ j ∈ range n, price u j ≤ 14573576 * ∑ j ∈ range n, u j := by
  simp only [price,sum_add_distrib,← Finset.mul_sum]
  linarith only [history_sum u n,history_nonneg hu n]

theorem common_scale (hu : ∀ i, 0 ≤ u i) (hm : SmallMean u) :
    ∃ᶠ j in atTop, price u j ≤ 15 / 10^19 := by
  rw [frequently_atTop]
  intro a
  obtain ⟨n,hn,hs⟩ := frequently_atTop.mp hm (40*a+1)
  have han : a ≤ n := by omega
  by_contra! h
  have lower : (∑ _j ∈ Ico a n, (15:ℝ)/10^19) ≤ ∑ j ∈ Ico a n, price u j :=
    sum_le_sum fun j hj => (h j (mem_Ico.mp hj).1).le
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub han,sum_Ico_eq_sub _ han] at lower
  have start : 0 ≤ ∑ j ∈ range a, price u j := by
    refine sum_nonneg fun j _ => ?_
    have hp := hu j
    have hh := history_nonneg hu j
    unfold price
    positivity
  have hreal : 40 * (a:ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith only [lower,start,hreal,hs,price_sum hu n,Nat.cast_nonneg (α := ℝ) a]

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [StarRing A]
  {K : ℕ → A} {j : ℕ} {U : Descent.Channel A 44}

end YMMassGap.Axis
