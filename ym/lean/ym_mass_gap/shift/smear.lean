module

public import ym_mass_gap.shift.analytic_integral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Real translations and imaginary derivatives of a joint Schwartz test
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Set Filter MeasureTheory Metric LineDeriv
open scoped Topology SchwartzMap

namespace YMMassGap.Shift.Wave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [μ.HasTemperateGrowth]

/-- One integrable bound for all translates on a line segment. -/
theorem translates (f : SchwartzMap E ℂ) (h : E) :
    ∃ B : E → ℝ, Integrable B μ ∧ ∀ x : E, ∀ t : ℝ, |t| < 1 → ‖f (x+t • h)‖ ≤ B x := by
  let k := μ.integrablePower
  let C := (2:ℝ)^k * ((Finset.Iic (k,0)).sup fun p =>
    SchwartzMap.seminorm ℝ p.1 p.2) f
  have high (x : E) : (1+‖x‖)^k * ‖f x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(k,0)) le_rfl le_rfl f x)
  refine ⟨_,(μ.integrable_pow_neg_integrablePower).const_mul ((1+‖h‖)^k*C),?_⟩
  intro x t ht
  have dist : ‖t • h‖ ≤ ‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.le
  have low : 1+‖x‖ ≤ (1+‖h‖)*(1+‖x+t • h‖) := by
    have q := norm_sub_le (x+t • h) (t • h)
    rw [add_sub_cancel_right] at q
    linarith only [q,dist,mul_nonneg (norm_nonneg h) (norm_nonneg (x+t • h))]
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) low k)
    (norm_nonneg _))
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (high _) (by positivity)

variable [BorelSpace E] [SecondCountableTopology E]

theorem translate_deriv {W : E → ℂ} {M : ℝ} (m : AEStronglyMeasurable W μ)
    (b : ∀ x, ‖W x‖ ≤ M) (f : SchwartzMap E ℂ) (h : E) :
    HasDerivAt (fun t : ℝ => ∫ x, W x * f (x+t • h) ∂μ)
      (∫ x, W x * lineDerivOp h f x ∂μ) 0 := by
  let g : SchwartzMap E ℂ := lineDerivOp h f
  obtain ⟨B,hB,hb⟩ := translates (μ:=μ) g h
  let A := fun (t : ℝ) (x : E) => W x * f (x+t • h)
  let D := fun (t : ℝ) (x : E) => W x * g (x+t • h)
  have diff (x) (t : ℝ) : HasDerivAt (fun u => A u x) (D t x) t := by
    have dh : HasDerivAt (fun s : ℝ => x+s • h) h t := by
      simpa using ((hasDerivAt_id' t).smul_const h).const_add x
    exact ((f.hasFDerivAt _).comp_hasDerivAt _ dh).const_mul _
  have bound (x) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : ‖D t x‖ ≤ M*B x := by
    unfold D
    rw [norm_mul]
    exact mul_le_mul (b x) (hb _ _ (abs_lt.mpr ht)) (norm_nonneg _)
      ((norm_nonneg _).trans (b x))
  have dm : AEStronglyMeasurable (D 0) μ := m.mul (by fun_prop)
  have am (t) : AEStronglyMeasurable (A t) μ :=
    m.mul ((f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
  have ai : Integrable (A 0) μ := by
    simpa [A] using (f.integrable (μ:=μ)).bdd_mul m (Eventually.of_forall b)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=D)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one) (Eventually.of_forall am) ai dm
    (Eventually.of_forall bound) (hB.const_mul M)
    (Eventually.of_forall fun x t _ => diff x t)).2
  simpa [A,D,g] using d

def normal (h : E) (f : SchwartzMap E ℂ) : SchwartzMap E ℂ := (-I) • lineDerivOp h f

/-- Move a real increment of the wave onto the test. The complex
derivative in the height parameter then contributes a factor -i. -/
theorem normal_deriv [μ.IsAddRightInvariant] {W : ℂ → E → ℂ}
    {r : ℝ} {M : ℝ} (f : SchwartzMap E ℂ) (h : E)
    (m : AEStronglyMeasurable (W r) μ) (b : ∀ x, ‖W r x‖ ≤ M)
    (slide : ∀ t : ℝ, ∀ x, W (r+t*I) x = W r (x-t • h))
    (d : DifferentiableAt ℂ (fun z => ∫ x, W z x * f x ∂μ) r) :
    HasDerivAt (fun s : ℝ => ∫ x, W s x * f x ∂μ)
      (∫ x, W r x * normal h f x ∂μ) r := by
  let L := fun z => ∫ x, W z x * f x ∂μ
  have eq (s : ℝ) : L (r+s*I) = ∫ x, W r x * f (x+s • h) ∂μ := by
    unfold L
    rw [← integral_add_right_eq_self (μ:=μ) (fun x => W (r+s*I) x * f x) (s • h)]
    simp only [slide,add_sub_cancel_right]
  have v : HasDerivAt (fun s : ℝ => (r:ℂ)+s*I) I 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).const_add (r:ℂ))
  have e := d.hasDerivAt.comp_of_eq 0 v (by simp)
  change HasDerivAt (fun s : ℝ => L (r+s*I)) (deriv L r * I) 0 at e
  simp_rw [eq] at e
  have rel := e.unique (translate_deriv m b f h)
  refine d.hasDerivAt.comp_ofReal.congr_deriv ?_
  have aux (x) : W r x * normal h f x = -I * (W r x * lineDerivOp h f x) := by
    change W r x * (-I * lineDerivOp h f x) = _
    ring
  simp_rw [aux]
  rw [integral_const_mul,← rel,← mul_assoc, mul_comm (-I),mul_assoc,neg_mul,I_mul_I,neg_neg,mul_one]

end YMMassGap.Shift.Wave
