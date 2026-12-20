module

public import ym_mass_gap.windows.cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Replace each interpolation atom of energy E by E plus two independent
unit exponential energies. The resulting continuum threshold can be zero
without any weight at zero. Add the same optional high-energy line to both
models to control the common one-step loss. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory

def profile (E t : ℝ) : ℝ := exp (-E*t) / (1+t)^2

/-- The factor 1/(1+t)^2 is a positive spectral integral. -/
theorem laplace (E : ℝ) (ht : 0 ≤ t) :
    profile E t =
      ∫ x : ℝ in Set.Ioi 0, ∫ y : ℝ in Set.Ioi 0,
        exp (-x) * exp (-y) * exp (-(E+x+y)*t) := by
  have eq (x y : ℝ) : exp (-x) * exp (-y) * exp (-(E+x+y)*t) =
      (exp (-E*t) * exp ((-(1+t))*x)) * exp ((-(1+t))*y) := by
    simp only [← exp_add]
    congr 1
    ring
  have v := integral_exp_mul_Ioi (by linarith : -(1+t) < 0) 0
  simp_rw [eq,integral_const_mul,v,mul_zero,exp_zero,integral_mul_const,integral_const_mul,v]
  simp only [profile,mul_zero,exp_zero,neg_div_neg_eq]
  field_simp

def hard (n : ℕ) (h w t : ℝ) : ℝ :=
  (1-w) * (upper n h t / (1+t)^2) + w * exp (-(1/h)*t)

def soft (n : ℕ) (h w t : ℝ) : ℝ :=
  (1-w) * (lower n h t / (1+t)^2) + w * exp (-(1/h)*t)

variable {w : ℝ}

theorem mixture (n : ℕ) (h w t : ℝ) :
    hard n h w t = (1-w)/(1+cost n h) *
      (∑ i ∈ range (n+1), pos n (point h) i * profile (energy n h i) t) +
      w * exp (-(1/h)*t) ∧
    soft n h w t = (1-w)/(1+cost n h) *
      (profile 0 t + ∑ i ∈ range (n+1), neg n (point h) i * profile (energy n h i) t) +
      w * exp (-(1/h)*t) := by
  simp only [hard,soft,upper,lower,profile,neg_zero,zero_mul,exp_zero,
    ← mul_div_assoc,← sum_div]
  constructor <;> ring

theorem match_window (hh : 0 < h) (w : ℝ) (hj : j ≤ n) :
    hard n h w (j*h) = soft n h w (j*h) := by
  rw [hard,soft,identical hh hj]

theorem unit (n : ℕ) (hh : 0 < h) (w : ℝ) :
    hard n h w 0 = 1 ∧ soft n h w 0 = 1 := by
  simp [hard,soft,(normalized n hh).1,(normalized n hh).2]

theorem hard_bound (n : ℕ) (hh : 0 < h) (hs : h ≤ 1) (hw : 0 ≤ w) (hl : w ≤ 1)
    (ht : 0 ≤ t) : hard n h w t ≤ exp (-t) := by
  have k : exp (-(1/h)*t) ≤ exp (-t) := by
    rw [exp_le_exp]
    have h1 := (le_div_iff₀ hh).mpr (show 1*h ≤ 1 by linarith)
    linarith only [mul_le_mul_of_nonneg_right h1 ht]
  have z : upper n h t / (1+t)^2 ≤ exp (-t) := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (upper_bounds n hh ht).2.trans (le_mul_of_one_le_right (exp_pos _).le (by nlinarith))
  unfold hard
  linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hl),mul_le_mul_of_nonneg_left k hw]

theorem soft_floor (n : ℕ) (hh : 0 < h) (hw : 0 ≤ w) (hl : w < 1)
    (ht : 0 ≤ t) : ((1-w)/(1+cost n h)) / (1+t)^2 ≤ soft n h w t := by
  have b := mul_le_mul_of_nonneg_left (lower_bounds n hh ht).1 (sub_nonneg.mpr hl.le)
  rw [← mul_div_assoc,mul_one] at b
  unfold soft
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right b (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg hw (exp_pos _).le))

theorem common_loss (n : ℕ) (hh : 0 < h) (hl : w ≤ 1) :
    w*(1-exp (-1)) ≤ 1 - soft n h w h := by
  have z := (div_le_iff₀ (by positivity : 0 < (1+h)^2)).mpr
    (show lower n h h ≤ 1 * (1+h)^2 from (lower_bounds n hh hh.le).2.trans (by nlinarith))
  unfold soft
  rw [show -(1/h)*h = -1 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hl)]

theorem no_exponential {F : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (bound : ∀ t : ℝ, 0 ≤ t → a / (1+t)^2 ≤ F t)
    {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-b*t) < F t := by
  have p := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) b hb
  have q : Tendsto (fun t : ℝ => (1+t)^2 * exp (-b*t)) atTop (𝓝 0) := by
    have r := (p.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)).mul_const (exp b)
    rw [zero_mul] at r
    refine r.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply,id_eq,rpow_two,mul_assoc,← exp_add]
    ring_nf
  have s := q.const_mul C
  rw [mul_zero] at s
  filter_upwards [s.eventually (gt_mem_nhds ha),eventually_ge_atTop (0:ℝ)] with x hx hx0
  apply lt_of_lt_of_le _ (bound x hx0)
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hx]

theorem soft_no_gap (n : ℕ) (hh : 0 < h) (hw : 0 ≤ w) (hl : w < 1)
    {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-b*t) < soft n h w t :=
  no_exponential (div_pos (sub_pos.mpr hl) (by linarith [cost_nn n h]))
    (fun _ ht => soft_floor n hh hw hl ht) hb C

end YMMassGap.Windows
