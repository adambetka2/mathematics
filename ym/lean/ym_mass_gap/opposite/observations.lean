module

public import ym_mass_gap.opposite.kernel

/-! A finite measurement splits dependence into a visible term and a
nonnegative unresolved term. Bound the latter by an arbitrary predictor
of the square root likelihood ratio on each outcome. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
variable {X I : Type} [TopologicalSpace X] [Fintype I]

structure Observation (X I : Type) [TopologicalSpace X] [Fintype I] where
  mask : I → X → ℝ
  cont : ∀ i, Continuous (mask i)
  nn : ∀ i x, 0 ≤ mask i x
  total : ∀ x, ∑ i, mask i x = 1

namespace Observation
variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (M : Observation X I)
  {f g : X → ℝ}

/-- The overlap contributed by a measurement outcome. -/
def mix (μ : Measure X) (f g : X → ℝ) (i : I) :=
  ∫ x, M.mask i x * (f x * g x) ∂μ

def visible (μ : Measure X) (f g : X → ℝ) :=
  1 - ∑ i, √(M.mix μ f f i) * √(M.mix μ g g i)

def hidden (μ : Measure X) (f g : X → ℝ) (i : I) :=
  √(M.mix μ f f i) * √(M.mix μ g g i) - M.mix μ f g i

def error (μ : Measure X) (f g : X → ℝ) (a : ℝ) (i : I) :=
  (∫ x, M.mask i x * (f x - a*g x)^2 ∂μ) / (2*a)

omit [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem nn_mix (μ : Measure X) (f : X → ℝ) (i : I) : 0 ≤ M.mix μ f f i :=
  integral_nonneg fun x => mul_nonneg (M.nn i x) (mul_self_nonneg _)

theorem sum_mix (μ : Measure X) [IsProbabilityMeasure μ] (cf : Continuous f)
    (cg : Continuous g) : ∑ i, M.mix μ f g i = dot μ f g := by
  unfold mix dot
  have hi (i : I) : Integrable (fun x => M.mask i x * (f x * g x)) μ :=
    ci ((M.cont i).mul (cf.mul cg))
  rw [← integral_finsetSum _ fun i _ => hi i]
  simp only [← Finset.sum_mul, M.total, one_mul]

theorem split (cf : Continuous f) (cg : Continuous g) :
    1 - dot μ f g = M.visible μ f g + ∑ i, M.hidden μ f g i := by
  unfold visible hidden
  rw [Finset.sum_sub_distrib, M.sum_mix μ cf cg]
  ring

theorem error_eq (cf : Continuous f) (cg : Continuous g) {a : ℝ} (ha : 0 < a) (i : I) :
    M.error μ f g a i = M.hidden μ f g i +
      (√(M.mix μ f f i) - a * √(M.mix μ g g i))^2 / (2*a) := by
  have int {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Integrable (fun x => M.mask i x * (u x * v x)) μ := ci ((M.cont i).mul (hu.mul hv))
  have eq : (∫ x, M.mask i x * (f x - a*g x)^2 ∂μ) =
      M.mix μ f f i - (2*a)*M.mix μ f g i + a^2*M.mix μ g g i := by
    have hi : Integrable (fun x => M.mask i x * (f x * f x) -
        2*a*(M.mask i x * (f x * g x))) μ := (int cf cf).sub ((int cf cg).const_mul _)
    unfold mix
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (int cf cf) ((int cf cg).const_mul _),
      ← integral_add hi ((int cg cg).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  unfold error hidden
  rw [eq, sub_sq, mul_pow, Real.sq_sqrt (M.nn_mix μ f i), Real.sq_sqrt (M.nn_mix μ g i)]
  field_simp
  ring

theorem hidden_nn [μ.IsOpenPosMeasure] (cf : Continuous f) (cg : Continuous g)
    (i : I) : 0 ≤ M.hidden μ f g i := by
  let r := fun x => √(M.mask i x)
  have hc : Continuous r := (M.cont i).sqrt
  have e (u v : X → ℝ) :
      dot μ (r*u) (r*v) = M.mix μ u v i := by
    unfold dot mix
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply,r]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (M.nn i x)]
  have b := schwarz (μ := μ) (hc.mul cf) (hc.mul cg)
  rw [e,e,e] at b
  apply sub_nonneg.mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (M.nn_mix μ f i),Real.sq_sqrt (M.nn_mix μ g i)]
  exact b

theorem budget (cf : Continuous f) (cg : Continuous g) (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    1 - dot μ f g ≤ M.visible μ f g + ∑ i, M.error μ f g (a i) i := by
  rw [M.split cf cg]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [M.error_eq cf cg (ha i)]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by have := ha i; positivity))

end Observation
end YMMassGap.Opposite
