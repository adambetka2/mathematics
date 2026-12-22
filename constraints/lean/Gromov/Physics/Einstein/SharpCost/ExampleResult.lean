module

public import Gromov.Physics.Einstein.SharpCost.Cost
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost.Example

def lin (t r : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (r^3 * t) • ContinuousLinearMap.fst ℝ ℝ ℝ + r^4 • ContinuousLinearMap.snd ℝ ℝ ℝ

def quad (r : ℝ) (x : ℝ × ℝ) := -(Real.sqrt r * (x.1^2 + x.2^2))

def model (t r : ℝ) (x : ℝ × ℝ) := lin t r x + quad r x

theorem lin_apply (t r : ℝ) (x : ℝ × ℝ) :
    lin t r x = (r^3 * t) * x.1 + r^4 * x.2 := rfl

private theorem sq_est (x y : ℝ × ℝ) (p : ℝ × ℝ →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) :
    |(p x)^2 - (p y)^2| ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have hh (a : ℝ × ℝ) : |p a| ≤ ‖a‖ := by
    rw [← Real.norm_eq_abs]
    exact (p.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hp (norm_nonneg a)).trans (one_mul _).le)
  rw [sq_sub_sq, abs_mul, ← map_sub]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hh x) (hh y))) (hh (x-y))
    (abs_nonneg _) (by positivity)

theorem quad_est (r : ℝ) (x y : ℝ × ℝ) :
    ‖quad r x - quad r y‖ ≤ 2 * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have ha : |x.1^2 - y.1^2| ≤ (‖x‖ + ‖y‖) * ‖x-y‖ :=
    sq_est x y _ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
  have hb : |x.2^2 - y.2^2| ≤ (‖x‖ + ‖y‖) * ‖x-y‖ :=
    sq_est x y _ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
  rw [Real.norm_eq_abs, show quad r x - quad r y =
    -(Real.sqrt r * ((x.1^2 - y.1^2) + (x.2^2 - y.2^2))) by unfold quad; ring,
    abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb))
    (Real.sqrt_nonneg r)).trans (by ring_nf; exact le_rfl)

def obstruction (t : ℝ) {r : ℝ} (hr : 0 < r) : Obstruction t r 2 (lin t r) 1 where
  test := 1
  metric := 0
  second := (r^2 * t) • ContinuousLinearMap.fst ℝ ℝ ℝ + r^3 • ContinuousLinearMap.snd ℝ ℝ ℝ
  norm_test := by norm_num
  detects := by norm_num
  pairing x := by
    change (r^3 * t) * x.1 + r^4 * x.2 = r^2 * 0 + r * (r^2 * t * x.1 + r^3 * x.2)
    ring
  norm_metric := by rw [norm_zero]; positivity
  norm_second := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < r^2), abs_of_pos (by positivity : 0 < r^3)]
    simp only [ContinuousLinearMap.norm_fst, ContinuousLinearMap.norm_snd, mul_one]
    nlinarith only [mul_nonneg (sq_nonneg r) (abs_nonneg t), pow_pos hr 3]

theorem model_cost {t r : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    CostBounds t r 2 4 (model t r) 1 := by
  let T : ℝ →L[ℝ] ℝ × ℝ := (1 : ℝ →L[ℝ] ℝ).prod 0
  let J : ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ →L[ℝ] ℝ).prod 1
  refine cost_of_modes (K := 1) ht hr hr' (by norm_num) (by norm_num)
    (lin t r) 0 0 (1 : ℝ →L[ℝ] ℝ) 1 T J (by simp) (by simp) ?_ ?_ ?_ ?_ (by norm_num)
    (quad r) (by simp [quad]) (fun x y _ _ => quad_est r x y) _ norm_one (obstruction t hr)
  · intro z
    change r^3 * t * z + r^4 * 0 = r^3 * t * z
    ring
  · intro z
    change r^3 * t * 0 + r^4 * z = r^4 * z
    ring
  · simp [T]
  · simp [J]

theorem model_ceiling (t r : ℝ) (x : ℝ × ℝ) :
    4 * Real.sqrt r * model t r x ≤ r^6 * (t^2 + r^2) := by
  rw [model, lin_apply, quad]
  nlinarith only [sq_nonneg (r^3*t - 2*Real.sqrt r*x.1),
    sq_nonneg (r^4 - 2*Real.sqrt r*x.2)]

theorem model_attains (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x, 4 * Real.sqrt r * model t r x = r^6 * (t^2 + r^2) := by
  have hn := Real.sqrt_pos.mpr hr
  refine ⟨(r^3*t/(2*Real.sqrt r), r^4/(2*Real.sqrt r)), ?_⟩
  rw [model, lin_apply, quad]
  dsimp only
  field_simp
  ring

end Gromov.Physics.Einstein.SharpCost.Example
