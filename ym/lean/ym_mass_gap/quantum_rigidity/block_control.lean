module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controls from stress-block.md §§3–4

The estimates start from the three scales of the Gaussian integrals.
The final obstruction is an explicit family of equivalent two-leg tensors.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter Matrix
open scoped Topology
namespace YMMassGap.BlockControl

def fraction (B response variance : ℝ → ℝ) (t : ℝ) :=
  response t ^ 2 / (B t * variance t)

/-- With the stated lower and upper scales, the captured fraction is
bounded by a constant times 1/(t³ √t). -/
theorem massless {B response variance : ℝ → ℝ} {b v C : ℝ} (hb : 0 < b) (hv : 0 < v)
    (bounds : ∀ᶠ t in atTop, b/t^8 ≤ B t ∧ |response t| ≤ C/t^5 ∧
      v*(√t)^3 ≤ variance t) :
    ∀ᶠ t in atTop, |fraction B response variance t| ≤ C^2/(b*v)/(t^3*√t) := by
  filter_upwards [bounds,eventually_gt_atTop 0] with t h ht
  have hd := mul_le_mul h.1 h.2.2 (by positivity) (by linarith [show 0 < b/t^8 by positivity])
  have ha : 0 < B t * variance t := lt_of_lt_of_le (by positivity) hd
  rw [fraction,abs_of_nonneg (div_nonneg (sq_nonneg _) ha.le)]
  have he := pow_le_pow_left₀ (abs_nonneg _) h.2.1 2
  rw [sq_abs] at he
  apply (div_le_div₀ (sq_nonneg _) he (by positivity) hd).trans_eq
  rw [pow_succ (√t) 2,Real.sq_sqrt ht.le]
  field_simp

theorem vanishes {B response variance : ℝ → ℝ} {b v C : ℝ} (hb : 0 < b) (hv : 0 < v)
    (bounds : ∀ᶠ t in atTop, b/t^8 ≤ B t ∧ |response t| ≤ C/t^5 ∧
      v*(√t)^3 ≤ variance t) :
    Tendsto (fraction B response variance) atTop (𝓝 0) := by
  have grow : Tendsto (fun t : ℝ => t^3 * √t) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
  have h : Tendsto (fun t : ℝ => C^2/(b*v)/(t^3*√t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
    (fun t : ℝ => -(C^2/(b*v)/(t^3*√t))) atTop (𝓝 0) by simpa using h.neg) h
  · exact (massless hb hv bounds).mono fun _ e => (abs_le.mp e).1
  · exact (massless hb hv bounds).mono fun _ e => (abs_le.mp e).2

theorem massive {B response variance : ℝ → ℝ} {b r v μ : ℝ}
    (hb : 0 < b) (hv : 0 < v)
    (size : Tendsto (fun t => B t * exp (μ*t) * (√t)^9) atTop (𝓝 b))
    (mixed : Tendsto (fun t => response t * exp (μ*t/2) * (√t)^3) atTop (𝓝 r))
    (cost : Tendsto (fun t => variance t / (√t)^3) atTop (𝓝 v)) :
    Tendsto (fraction B response variance) atTop (𝓝 (r^2/(b*v))) := by
  apply ((mixed.pow 2).div (size.mul cost) (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Pi.div_apply,fraction,mul_pow,show exp (μ*t/2)^2 = exp (μ*t) by
    rw [sq,← exp_add,add_halves]]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

def tensor (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i => if i = 0 then 1 else r

theorem equivalent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, (U : Matrix (Fin 2) (Fin 2) ℝ) * tensor r = tensor s := by
  have mul (x y : ℝ) : tensor x * tensor y = tensor (x*y) := by
    unfold tensor
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have unit : tensor 1 = 1 := by simp [tensor]
  refine ⟨⟨tensor (s/r),tensor (r/s),?_,?_⟩,?_⟩
  · rw [mul,show s/r*(r/s) = 1 by field_simp,unit]
  · rw [mul,show r/s*(s/r) = 1 by field_simp,unit]
  · exact (mul _ _).trans (congrArg tensor (div_mul_cancel₀ _ hr.ne'))

theorem no_invariant_rate :
    ¬ ∃ I : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      (∀ U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, ∀ A, I ((U : Matrix (Fin 2) (Fin 2) ℝ) * A) = I A) ∧
      ∀ r ∈ Set.Ioo (0:ℝ) 1, I (tensor r) = -log r := by
  rintro ⟨I,inv,rate⟩
  obtain ⟨U,h⟩ := equivalent (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/3)
  have e := inv U (tensor (1/2))
  rw [h,rate _ (by norm_num),rate _ (by norm_num),neg_inj] at e
  exact (Real.log_lt_log (by norm_num : (0:ℝ) < 1/3) (by norm_num : (1:ℝ)/3 < 1/2)).ne e

end YMMassGap.BlockControl
