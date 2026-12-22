module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex

namespace YMMassGap.Bending.Ward

def kernel (h : ℝ) (w : ℂ) : ℂ := (h:ℂ)*w / ((h:ℂ)+w)

def tower : ℕ → ℝ → ℂ → ℂ
  | 0, _, _ => 0
  | n+1, h, w => kernel h w + tower n (h/2) w

variable {h : ℝ} {w : ℂ}

theorem denom (hp : 0 < h) (hw : 0 ≤ w.re) : (h:ℂ)+w ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp at hh
  linarith

theorem tower_diff (n : ℕ) (hp : 0 < h) (hw : 0 ≤ w.re) :
    DifferentiableAt ℂ (tower n h) w := by
  induction n generalizing h with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    change DifferentiableAt ℂ (fun u => (h:ℂ)*u / ((h:ℂ)+u) + tower n (h/2) u) w
    exact (((differentiableAt_const _).mul differentiableAt_id).div
      ((differentiableAt_const _).add differentiableAt_id) (denom hp hw)).add (ih (by positivity))

theorem kernel_re (h : ℝ) (w : ℂ) :
    (kernel h w).re = h*(‖w‖^2+h*w.re)/(h^2+2*h*w.re+‖w‖^2) := by
  simp only [kernel, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, normSq_apply]
  rw [← add_div]
  congr 1 <;> ring

theorem tower_bound (n : ℕ) (hp : 0 < h) (hw : 0 ≤ w.re) :
    (tower n h w).re ≤ 2*h := by
  induction n generalizing h with
  | zero => simp [tower,hp.le]
  | succ n ih =>
    have hh : (kernel h w).re ≤ h := by
      rw [kernel_re,div_le_iff₀ (by positivity)]
      nlinarith only [show 0 ≤ h^3 by positivity, show 0 ≤ h^2*w.re by positivity]
    rw [tower,Complex.add_re]
    linarith [ih (show 0 < h/2 by positivity)]

theorem tower_axis (n : ℕ) (hp : 0 < h) (hw : w.re = 0) :
    (tower n h w).re ≤ 4*‖w‖*h/(‖w‖+h) := by
  induction n generalizing h with
  | zero => simp only [tower, zero_re]; positivity
  | succ n ih =>
    rw [tower,Complex.add_re]
    refine (add_le_add le_rfl (ih (show 0 < h/2 by positivity))).trans ?_
    rw [kernel_re,hw]
    simp only [mul_zero,add_zero]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg (2*‖w‖-3*h/2)),
      sq_nonneg (‖w‖*h),sq_nonneg (‖w‖^2),sq_nonneg (2*‖w‖-3*h/2),sq_nonneg h]

theorem tower_inner (n : ℕ) (hp : 0 < h) (hw : 0 ≤ w.re)
    (hr : ‖w‖ = h*(1/2:ℝ)^n) :
    (n:ℝ)*w.re/4 + ‖w‖/2 ≤ (tower (n+1) h w).re := by
  induction n generalizing h with
  | zero =>
    simp only [pow_zero,mul_one] at hr
    simp only [tower, add_zero, kernel_re, Nat.cast_zero, zero_mul, zero_div, zero_add,hr]
    rw [le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  | succ n ih =>
    have hb : ‖w‖ ≤ h := by
      rw [hr]
      exact mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hh : w.re/4 ≤ (kernel h w).re := by
      rw [kernel_re,le_div_iff₀ (by positivity)]
      have hc : h^2+2*h*w.re+‖w‖^2 ≤ 4*h^2 := by
        nlinarith [w.re_le_norm, norm_nonneg w]
      nlinarith only [mul_le_mul_of_nonneg_left hc hw, mul_nonneg hp.le (sq_nonneg ‖w‖)]
    rw [tower,Complex.add_re,Nat.cast_succ]
    have hi := ih (show 0 < h/2 by positivity) (by rw [hr,pow_succ];ring)
    linarith

end YMMassGap.Bending.Ward
