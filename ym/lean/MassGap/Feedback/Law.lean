module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Feedback

def load (b : ℝ) := (1-6*b)/(6*b)
def stiffness (b : ℝ) := ((1-18*b)*(1-2*b))/(b*(1+6*b))
def response (b : ℝ) := 1/(2+stiffness b)
def gap (r : ℝ) := log ((2+r+√(r*(r+4)))/2)
def rate (b : ℝ) := gap (stiffness b)
def Good (b : ℝ) := 0 < b ∧ b < 1/18

variable {b r : ℝ}

theorem Good.load_ge (h : Good b) : 1 ≤ load b := by
  obtain ⟨hb,hu⟩ := h
  rw [load,le_div_iff₀ (by positivity)]
  linarith

theorem Good.pos (h : Good b) : 0 < stiffness b := by
  obtain ⟨hb,hu⟩ := h
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem Good.loss (h : Good b) : 0 < response b ∧ 2*response b < 1 := by
  have hr := h.pos
  unfold response
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

theorem gap_pos (hr : 0 < r) : 0 < gap r :=
  Real.log_pos (by linarith [Real.sqrt_nonneg (r*(r+4))])

theorem gap_eq (hr : 0 < r) : exp (gap r) + exp (-gap r) = 2+r := by
  have hu : 0 < (2+r+√(r*(r+4)))/2 := by positivity
  rw [exp_neg,gap,exp_log hu]
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ r*(r+4) by positivity)]

theorem Good.balance (h : Good b) :
    b*(12*load b+4 + (load b+2)*(exp (rate b)+exp (-rate b))) = load b := by
  have hb := h.1
  rw [rate,gap_eq h.pos,load,stiffness]
  field_simp
  ring

theorem Good.temporal (h : Good b) (x y : ℝ) :
    b * (6*(x+y) + 6*load b*x + 6*load b*y) = x+y := by
  have hb := h.1
  unfold load
  field_simp
  ring

theorem Good.spatial (h : Good b) {x y z : ℝ}
    (hu : y+z ≤ (exp (rate b)+exp (-rate b))*x) :
    b * (12*load b*x + load b*(y+z) + 2*(x+y)+2*(z+x)) ≤ load b*x := by
  have hc : 0 ≤ b*(load b+2) := mul_nonneg h.1.le (by linarith [h.load_ge])
  linarith only [mul_le_mul_of_nonneg_left hu hc,congrArg (fun a : ℝ => a*x) h.balance]

theorem improved (hp : 0 < b) (hu : b < 1/72) :
    exp (-rate b) < 2*b := by
  have h : Good b := ⟨hp,by linarith⟩
  have hl : 1/(2*b) < 1+stiffness b := by
    unfold stiffness
    field_simp
    nlinarith [sq_nonneg b]
  have hr : 1+stiffness b < exp (rate b) := by
    have hg : 0 < rate b := gap_pos h.pos
    have hsum : exp (rate b) + exp (-rate b) = 2+stiffness b := gap_eq h.pos
    linarith [exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)]
  rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  rw [div_lt_iff₀ (by positivity)] at hl
  nlinarith only [hl,mul_lt_mul_of_pos_left hr (show 0 < 2*b by positivity)]

def coarse (r : ℝ) := r*(4+r)

theorem eliminate {a b c d e : ℝ} (h₁ : a+c ≤ (2+r)*b)
    (h₂ : b+d ≤ (2+r)*c) (h₃ : c+e ≤ (2+r)*d) (hp : 0 ≤ r) :
    a+e ≤ (2+coarse r)*c := by
  unfold coarse
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2+r by positivity)]

theorem double_rate (hr : 0 < r) : gap (coarse r) = 2*gap r := by
  have h : 0 < coarse r := by unfold coarse; positivity
  have hs : exp (gap (coarse r)) + exp (-gap (coarse r)) =
      exp (2*gap r) + exp (-(2*gap r)) := by
    rw [gap_eq h, two_mul, neg_add, exp_add,exp_add]
    have hprod : exp (gap r)*exp (-gap r) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    unfold coarse
    nlinarith only [hprod,congrArg (fun x : ℝ => x^2) (gap_eq hr)]
  have he : ∀ a b : ℝ, 0 < a → 0 < b →
      exp a + exp (-a) = exp b + exp (-b) → a = b := by
    intro a b ha hb he'
    rw [exp_neg,exp_neg] at he'
    field_simp at he'
    have hm : (exp a-exp b)*(exp a*exp b-1) = 0 := by linarith
    have hgt : 1 < exp a*exp b := by rw [← exp_add]; exact one_lt_exp_iff.mpr (by linarith)
    exact Real.exp_injective ((sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))))
  exact he _ _ (gap_pos h) (by linarith [gap_pos hr]) hs

end YMMassGap.Feedback
