module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
stress-boost-bound.md (6) and (7). In each phase μ already includes
the weight (2 - 2 cos p₁) exp(-tE). A common supporting line for the
logarithm avoids dividing by a zero phase mass or making a measurable
choice of phase spectra.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
namespace YMMassGap.StressBoost

def gap (x : ℝ) := 2 - 2*cos x

theorem gap_bound (x : ℝ) : 0 ≤ gap x ∧ gap x ≤ x^2 := by
  have e : gap x = 4 * sin (x/2)^2 := by
    have h := cos_two_mul_eq_one_sub (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    unfold gap
    rw [h]
    ring
  rw [e]
  exact ⟨by positivity,by linarith only [sin_sq_le_sq (x := x/2)]⟩

def part (x y z : ℝ) := y^2/(x^2+y^2+z^2)

theorem transverse (x y z : ℝ) : part x y z + part x z y ≤ 1 := by
  unfold part
  rw [show x^2+z^2+y^2 = x^2+y^2+z^2 by ring, ← add_div]
  rcases (show 0 ≤ x^2+y^2+z^2 by positivity).eq_or_lt with h|h
  · rw [← h]; simp
  rw [div_le_iff₀ h]
  linarith only [sq_nonneg x]

theorem supporting (e : ℝ) {r : ℝ} (hr : 0 < r) :
    e ≤ (log r - 1) + exp e / r := by
  have a := add_one_le_exp (e - log r)
  rw [exp_sub, exp_log hr] at a
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem factor_three (x y z E : X → ℝ) {t : ℝ} (he : ∀ q, 0 ≤ E q)
    (ie : Integrable E μ)
    (iy : Integrable (fun q => part (x q) (y q) (z q) * E q) μ)
    (iz : Integrable (fun q => part (x q) (z q) (y q) * E q) μ)
    (sym : (∫ q, part (x q) (y q) (z q) * E q ∂μ) =
      ∫ q, part (x q) (z q) (y q) * E q ∂μ)
    (ward : t * (∫ q, y q ^ 2 ∂μ) =
      (∫ q, E q ∂μ) + 4*(∫ q, part (x q) (y q) (z q)*E q ∂μ)) :
    t * (∫ q, y q ^ 2 ∂μ) ≤ 3 * ∫ q, E q ∂μ := by
  have h := integral_mono (iy.add iz) ie (by
    intro q
    simp only [Pi.add_apply, ← add_mul]
    exact mul_le_of_le_one_left (he q) (transverse _ _ _))
  simp only [Pi.add_apply] at h
  rw [integral_add iy iz] at h
  linarith only [sym,ward,h]

theorem tangent [IsFiniteMeasure μ] (E : X → ℝ) (ie : Integrable E μ)
    (ix : Integrable (fun q => exp (E q)) μ) {r : ℝ} (hr : 0 < r) :
    (∫ q, E q ∂μ) ≤ (log r - 1)*μ.real Set.univ + (∫ q, exp (E q) ∂μ)/r := by
  have h := integral_mono ie ((integrable_const (log r - 1)).add (ix.div_const r))
    (fun q => supporting (E q) hr)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (ix.div_const r), integral_div, integral_const,
    smul_eq_mul, mul_comm (μ.real Set.univ)] at h
  exact h

theorem shift (y : X → ℝ) (h : ℝ) (my : Measurable y)
    (iy : Integrable (fun q => y q ^ 2) μ) :
    (∫ q, gap (h*y q) ∂μ) ≤ h^2 * ∫ q, y q ^ 2 ∂μ := by
  have g (q) : gap (h*y q) ≤ h^2 * y q ^ 2 := by
    rw [← mul_pow]
    exact (gap_bound _).2
  have i : Integrable (fun q => gap (h*y q)) μ := by
    apply (iy.const_mul (h^2)).mono' (by unfold gap; fun_prop)
    filter_upwards with q
    rw [Real.norm_of_nonneg (gap_bound _).1]
    exact g q
  rw [← integral_const_mul]
  exact integral_mono i (iy.const_mul _) g

/-- A phase may use its own spectral space and its own measure. The
first moment and transverse integrals are needed only within the phase. -/
inductive Phase (t h d prev loss : ℝ) : Prop
  | of_spectrum {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
      (x y z E : Y → ℝ) (he : ∀ q, 0 ≤ E q) (my : Measurable y)
      (ie : Integrable E ν) (iexp : Integrable (fun q => exp (E q)) ν)
      (i2 : Integrable (fun q => y q ^ 2) ν)
      (iy : Integrable (fun q => part (x q) (y q) (z q) * E q) ν)
      (iz : Integrable (fun q => part (x q) (z q) (y q) * E q) ν)
      (sym : (∫ q, part (x q) (y q) (z q) * E q ∂ν) =
        ∫ q, part (x q) (z q) (y q) * E q ∂ν)
      (ward : t * (∫ q, y q ^ 2 ∂ν) =
        (∫ q, E q ∂ν) + 4*(∫ q, part (x q) (y q) (z q)*E q ∂ν))
      (mass : d = ν.real Set.univ) (earlier : prev = ∫ q, exp (E q) ∂ν)
      (difference : loss = ∫ q, gap (h*y q) ∂ν)

theorem phase {t h d prev loss r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (data : Phase t h d prev loss) :
    loss ≤ 3*h^2/t * ((log r-1)*d + prev/r) := by
  cases data with
  | of_spectrum ν x y z E he my ie iexp i2 iy iz sym ward mass earlier difference =>
    rw [mass,earlier,difference]
    apply (shift y h my i2).trans
    have e := (factor_three x y z E he ie iy iz sym ward).trans
      (mul_le_mul_of_nonneg_left (tangent E ie iexp hr) (by norm_num))
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg h)]

theorem zero {t h prev loss : ℝ} (data : Phase t h 0 prev loss) :
    prev = 0 ∧ loss = 0 := by
  cases data with
  | of_spectrum ν x y z E he my ie iexp i2 iy iz sym ward mass earlier difference =>
    have a : ν = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff).mp mass.symm)
    simp [earlier,difference,a]

theorem mixture {t h : ℝ} (ht : 0 < t) (d prev loss : X → ℝ)
    (id' : Integrable d μ) (ip : Integrable prev μ) (il : Integrable loss μ)
    (data : ∀ᵐ q ∂μ, Phase t h (d q) (prev q) (loss q))
    (pd : 0 < ∫ q, d q ∂μ) (pp : 0 < ∫ q, prev q ∂μ) :
    (∫ q, loss q ∂μ) ≤ 3*h^2/t * (∫ q, d q ∂μ) *
      log ((∫ q, prev q ∂μ)/(∫ q, d q ∂μ)) := by
  let r := (∫ q, prev q ∂μ)/(∫ q, d q ∂μ)
  have hr : 0 < r := div_pos pp pd
  have b := integral_mono_ae il (((id'.const_mul (log r-1)).add (ip.div_const r)).const_mul
    (3*h^2/t)) (data.mono fun _ a => phase ht hr a)
  simp only [Pi.add_apply] at b
  rw [integral_const_mul, integral_add (id'.const_mul _) (ip.div_const _), integral_const_mul,
    integral_div, show (∫ q, prev q ∂μ)/r = ∫ q, d q ∂μ by unfold r; field_simp] at b
  apply b.trans_eq
  unfold r
  ring

theorem linear {t h d prev loss : ℝ} (ht : 0 < t) (hd : 0 < d) (hp : 0 < prev)
    (hlog : loss ≤ 3*h^2/t * d * log (prev/d)) :
    loss ≤ 3*h^2/t * (prev-d) := by
  have b := log_le_sub_one_of_pos (div_pos hp hd)
  apply (hlog.trans (mul_le_mul_of_nonneg_left b (by positivity))).trans_eq
  field_simp

theorem drop {t b d prev loss δ : ℝ} (ht : 0 < t) (hb : 0 < b) (hd : 0 < d)
    (hp : 0 < prev) (bound : loss ≤ 3*(b*√t)^2/t * d * log (prev/d))
    (hit : δ*d ≤ loss) : exp (δ/(3*b^2))*d ≤ prev := by
  rw [mul_pow,sq_sqrt ht.le, ← mul_assoc, mul_div_cancel_right₀ _ ht.ne'] at bound
  apply (le_div_iff₀ hd).mp
  rw [← log_le_log_iff (exp_pos _) (div_pos hp hd), log_exp, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [hit,bound]

end YMMassGap.StressBoost
