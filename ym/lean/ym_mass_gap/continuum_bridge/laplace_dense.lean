module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Integer-time Laplace polynomials approximate spectral windows in mean square. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter

namespace YMMassGap.ContinuumBridge

/-- After compactifying energy by `y = exp (-r)`, first approximate the
window by a continuous function in L², then approximate it uniformly by
a polynomial. The measure can have atoms at the window boundary. -/
theorem laplace_approx {μ : Measure ℝ} [IsFiniteMeasure μ] (hn : ∀ᵐ r ∂μ, 0 ≤ r)
    {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ Submodule.span ℝ (Set.range (fun n : ℕ => fun r : ℝ => Real.exp (-(n : ℝ) * r))),
      (∫ r, (f r - A.indicator (fun _ => (1 : ℝ)) r)^2 ∂μ) < ε := by
  let φ := fun r : ℝ => Real.exp (-r)
  have hφ : Measurable φ := (show Continuous φ by unfold φ; fun_prop).measurable
  let ν := μ.map φ
  have hs : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hφ.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hn] with r hr
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩
  let w := ((fun y : ℝ => -Real.log y) ⁻¹' A).indicator (fun _ => (1 : ℝ))
  have hw : MemLp w (ENNReal.ofReal 2) ν :=
    (memLp_const (1 : ℝ)).indicator (hA.preimage Real.measurable_log.neg).nullMeasurableSet
  obtain ⟨g, hg, hgm⟩ := hw.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num) (show 0 < ε / 4 by positivity)
  have hi : Integrable (fun y => (w y - g y)^2) ν :=
    MemLp.integrable_sq (by simpa using! hw.sub hgm)
  have hg' : (∫ y, (w y - g y)^2 ∂ν) ≤ ε / 4 := by
    simpa [Real.rpow_two, Real.norm_eq_abs] using hg
  let δ := Real.sqrt (ε / (4 * (ν.real univ + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn δ hδ
  refine ⟨fun r => p.eval (φ r), ?_, ?_⟩
  · clear hp
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      simp only [Polynomial.eval_add]
      exact Submodule.add_mem _ ip iq
    | monomial n a =>
      simp only [Polynomial.eval_monomial, φ, ← Real.exp_natCast_mul, mul_neg, ← neg_mul]
      exact Submodule.smul_mem _ a (Submodule.subset_span (mem_range_self n))
  calc
    _ = ∫ y, (p.eval y - w y)^2 ∂ν := by
      have hm : Measurable (fun y => (p.eval y - w y)^2) :=
        (p.continuous.measurable.sub (measurable_const.indicator
          (hA.preimage Real.measurable_log.neg))).pow_const _
      rw [show ν = μ.map φ from rfl, integral_map hφ.aemeasurable hm.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      by_cases hr : r ∈ A
      · rw [indicator_of_mem hr, show w (φ r) = 1 from indicator_of_mem
          (by simpa [φ, mem_preimage] using hr) _]
      · rw [indicator_of_notMem hr, show w (φ r) = 0 from indicator_of_notMem
          (by simpa [φ, mem_preimage] using hr) _]
    _ ≤ ∫ y, 2 * (w y - g y)^2 + 2 * δ^2 ∂ν := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hi.const_mul 2).add (integrable_const _)) ?_
      filter_upwards [hs] with y hy
      have h := pow_le_pow_left₀ (abs_nonneg _) (hp y hy).le 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (p.eval y + w y - 2 * g y)]
    _ < ε := by
      rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
        smul_eq_mul, show δ ^ 2 = ε / (4 * (ν.real univ + 1)) from Real.sq_sqrt (by positivity)]
      have hm : ν.real univ * (2 * (ε / (4 * (ν.real univ + 1)))) < ε / 2 := by
        field_simp
        linarith
      linarith

end YMMassGap.ContinuumBridge
