module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Final scale comparisons for stress-shortening.md §4.
The inputs keep the three error sources separate. The constant C is fixed
before choosing the mesh D or shift s. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.BridgeRate

theorem floor_grid {x : ℝ} (h : 1 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by
  have a : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast ((Nat.one_le_floor_iff x).mpr h)
  linarith [Nat.lt_floor_add_one x]

theorem relative {N G moved d q tail : ℝ} (hn : 0 < N)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hg : 0 ≤ G)
    (prop : N-N*q ≤ moved) (loss : (1-d)*moved - tail ≤ G)
    (ht : 0 ≤ tail) : (N-G)/N ≤ d + q + tail/N := by
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  by_cases h : d ≤ 1
  · have a := mul_le_mul_of_nonneg_left prop (sub_nonneg.mpr h)
    linarith only [a,loss,mul_nonneg hd (mul_nonneg hn.le hq)]
  nlinarith [mul_nonneg hn.le hq]

theorem rate {D s ε C d q a : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε < 1) (hc : 0 ≤ C)
    (grid : d ≤ C*s / (⌊D^(1-ε/2)⌋₊:ℝ))
    (prop : q ≤ C*s*log D / D) (tail : a ≤ C / D^3) :
    d + q + a ≤ (3*C + C/(ε/2))*s*D^(-1+ε/2) := by
  have pd : 0 < D := by linarith
  have ps : 0 < s := by linarith
  have pe : 0 < ε/2 := by linarith
  have g : 1 ≤ D^(1-ε/2) := Real.one_le_rpow hD (by linarith)
  have f := floor_grid g
  have pf : 0 < (⌊D^(1-ε/2)⌋₊:ℝ) := by linarith
  have bd : d ≤ 2*C*s*D^(-1+ε/2) := by
    refine grid.trans ?_
    rw [show -1+ε/2 = -(1-ε/2) by ring, rpow_neg pd.le, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ pf (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C*s)]
  have scale : D^(-1+ε/2) = D^(ε/2)/D := by
    rw [show -1+ε/2 = ε/2-1 by ring, rpow_sub pd, rpow_one]
  rw [scale] at bd ⊢
  have bq : q ≤ C/(ε/2)*s*(D^(ε/2)/D) := by
    apply prop.trans
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_rpow_div pd.le pe) (by positivity : 0 ≤ C*s)) pd.le)
    exact le_of_eq (by ring)
  have ba : a ≤ C*s*(D^(ε/2)/D) := by
    refine tail.trans ?_
    calc
      _ ≤ C / D := div_le_div_of_nonneg_left hc pd (le_self_pow₀ hD (by decide : 3 ≠ 0))
      _ ≤ C*s*(D^(ε/2)/D) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ pd.le
        exact (le_mul_of_one_le_right hc hs).trans
          (le_mul_of_one_le_right (by positivity) (one_le_rpow hD pe.le))
  linarith only [bd,bq,ba]

theorem tail_cost {D L A B N C : ℝ} (hd : 1 ≤ D) (hn : 0 < N)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (cap : L^2 ≤ D^9) (base : A ≤ C) (err : B ≤ C / D^12)
    (lower : 1/N ≤ C) : L^2 * (A*B) / N ≤ C^3 / D^3 := by
  have pd : 0 < D := by linarith
  rw [div_eq_mul_one_div]
  apply le_trans (mul_le_mul (mul_le_mul cap (mul_le_mul base err hb hc)
    (mul_nonneg ha hb) (by positivity)) lower (by positivity) (by positivity))
  apply le_of_eq
  field_simp

theorem paper_rate {D s ε C d q a : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε < 1) (hc : 0 ≤ C)
    (grid : d ≤ C*s / (⌊D^(1-ε/2)⌋₊:ℝ))
    (prop : q ≤ C*s*log D / D) (tail : a ≤ C / D^3) :
    d + q + a ≤ (3*C + C/(ε/2))*s*D^(-1+ε) := by
  apply (rate hD hs he he' hc grid prop tail).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD (by linarith))
    (by have : 0 < s := by linarith
        positivity)

theorem prediction {N G moved d q tail D s ε C : ℝ} (hn : 0 < N)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hg : 0 ≤ G)
    (propagate : N-N*q ≤ moved) (loss : (1-d)*moved - tail ≤ G)
    (ht : 0 ≤ tail) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε < 1) (hc : 0 ≤ C)
    (grid : d ≤ C*s / (⌊D^(1-ε/2)⌋₊:ℝ))
    (prop : q ≤ C*s*log D / D) (cost : tail/N ≤ C / D^3) :
    (N-G)/N ≤ (3*C + C/(ε/2))*s*D^(-1+ε/2) :=
  (relative hn hd hq hg propagate loss ht).trans (rate hD hs he he' hc grid prop cost)

end YMMassGap.BridgeRate
