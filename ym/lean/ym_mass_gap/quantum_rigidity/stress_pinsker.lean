module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Pinsker for the conditional stress estimate

The first line of (5) in ym/notes/wightman/stress-innovation.md uses
two positive normalized densities on the same slice. We prove the
pointwise-in-the-pins estimate here. A rational minorant for relative
entropy gives the constant 2 with natural logarithms.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set
namespace YMMassGap.StressPinsker

private def gap (x : ℝ) := 2 * (x * log x - x + 1) - 3 * (x-1)^2 / (x+2)
private def slope (x : ℝ) := 2 * log x - 3 + 27 / (x+2)^2

private theorem first (x : ℝ) (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have i := hasDerivAt_id' x
  have h := ((((i.mul (hasDerivAt_log hx.ne')).sub i).add_const 1).const_mul 2).sub
    ((((i.sub_const 1).pow 2).const_mul 3).fun_div (i.add_const 2) (by dsimp; positivity))
  convert h using 1
  · rfl
  unfold slope
  dsimp
  field_simp
  ring

private theorem increasing : MonotoneOn slope (Ioi 0) := by
  have h (x : ℝ) (hx : 0 < x) :
      HasDerivAt slope (2*x⁻¹ - 54/(x+2)^3) x := by
    have d := (((hasDerivAt_log hx.ne').const_mul 2).sub_const 3).add
      ((hasDerivAt_const x (27:ℝ)).fun_div (((hasDerivAt_id' x).add_const 2).pow 2)
        (by dsimp; positivity))
    convert d using 1
    · rfl
    dsimp
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(h x hx').deriv]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+8 by linarith)]

private theorem minorant {x : ℝ} (hx : 0 < x) :
    3 * (x-1)^2 / (x+2) ≤ 2 * (x * log x - x + 1) := by
  have g : gap 1 = 0 := by norm_num [gap]
  have s : slope 1 = 0 := by norm_num [slope]
  change 3 * (x-1)^2 / (x+2) ≤ _
  apply sub_nonneg.mp
  change 0 ≤ gap x
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope gap slope h
      (fun y hy => (first y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => first y (hx.trans hy.1))
    have l := increasing (show c ∈ Ioi 0 from hx.trans hc.1) (show (1:ℝ) ∈ Ioi 0 from zero_lt_one) hc.2.le
    rw [s, e, g, div_nonpos_iff] at l
    rcases l with l | l <;> linarith
  · exact h.symm ▸ g.ge
  · obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope gap slope h
      (fun y hy => (first y (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => first y (zero_lt_one.trans hy.1))
    have l := increasing (show (1:ℝ) ∈ Ioi 0 from zero_lt_one) (show c ∈ Ioi 0 from zero_lt_one.trans hc.1) hc.1.le
    rw [s, e, g, sub_zero, le_div_iff₀ (by linarith)] at l
    simpa using l

private theorem tangent {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    2*t * |p-q| - t^2/3 * (p+2*q) ≤ 2 * (p * log (p/q) - p + q) := by
  calc
    _ ≤ 3 * (p-q)^2 / (p+2*q) := by
      rw [le_div_iff₀ (by positivity)]
      have e := sq_nonneg (3*|p-q| - t*(p+2*q))
      nlinarith [sq_abs (p-q)]
    _ = q * (3 * (p/q-1)^2 / (p/q+2)) := by field_simp
    _ ≤ q * (2 * (p/q * log (p/q) - p/q + 1)) :=
      mul_le_mul_of_nonneg_left (minorant (div_pos hp hq)) hq.le
    _ = _ := by field_simp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {p q : X → ℝ}

private theorem finite {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (h.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

/-- Total variation estimate in the convention using the full L¹ distance. -/
theorem l1_sq (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (np : ∫ z, p z ∂μ = 1) (nq : ∫ z, q z ∂μ = 1) :
    (∫ z, |p z - q z| ∂μ)^2 ≤ 2 * ∫ z, p z * log (p z / q z) ∂μ := by
  let t := ∫ z, |p z - q z| ∂μ
  have ip : Integrable p μ := finite cp
  have iq : Integrable q μ := finite cq
  have ia : Integrable (fun z => |p z - q z|) μ := (ip.sub iq).abs
  have ib : Integrable (fun z => p z + 2*q z) μ := ip.add (iq.const_mul 2)
  have ic : Integrable (fun z => p z * log (p z / q z)) μ :=
    finite (cp.mul ((cp.div cq (fun z => (hq z).ne')).log
      (fun z => (div_pos (hp z) (hq z)).ne')))
  have h := integral_mono ((ia.const_mul (2*t)).sub (ib.const_mul (t^2/3)))
    (((ic.sub ip).add iq).const_mul 2) (fun z => tangent (hp z) (hq z) t)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub (ia.const_mul _) (ib.const_mul _), integral_const_mul, integral_const_mul,
    integral_add ip (iq.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (show Integrable (fun z => p z * log (p z / q z) - p z) μ from ic.sub ip) iq, integral_sub ic ip, np, nq] at h
  unfold t at h
  linarith

/-- The conditional-law estimate before averaging over the two pins. -/
theorem pinsker {U : X → ℂ} {b : ℝ} (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (np : ∫ z, p z ∂μ = 1) (nq : ∫ z, q z ∂μ = 1) (hU : ∀ z, ‖U z‖ ≤ b) :
    ‖∫ z, (p z - q z) • U z ∂μ‖^2 ≤ 2*b^2 * ∫ z, p z * log (p z / q z) ∂μ := by
  have ia : Integrable (fun z => |p z - q z|) μ := finite (cp.sub cq).abs
  have h : ‖∫ z, (p z - q z) • U z ∂μ‖ ≤ ∫ z, |p z - q z| * b ∂μ := by
    apply norm_integral_le_of_norm_le (ia.mul_const b)
    exact Filter.Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hU z) (abs_nonneg _)
  rw [integral_mul_const] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (l1_sq cp cq hp hq np nq) (sq_nonneg b)).trans_eq (by ring)

end YMMassGap.StressPinsker
