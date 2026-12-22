module

public import Gromov.Physics.Sobolev.Basics

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Physics.Dilation (insert)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def size : ℝ := ((μB Set.univ) ^ ((3:ℝ)/4)).toReal
theorem size_nonneg : 0 ≤ size := ENNReal.toReal_nonneg

omit [NormedSpace ℝ V] in
theorem integral_norm (f : E → V) (hf : MemLp f 4 volume) :
    (∫ x, ‖f x‖ ∂μB) ≤ lpNorm f 4 volume * size := by
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 4) (by norm_num)
    (hf.mono_measure (show μB ≤ volume from Measure.restrict_le_self)).aestronglyMeasurable
  rw [show (1/(1 : ℝ≥0∞).toReal-1/(4 : ℝ≥0∞).toReal) = (3:ℝ)/4 by norm_num] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f
    (show μB ≤ volume from Measure.restrict_le_self)) bot_le)
  have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μB Set.univ))) he
  rw [ENNReal.toReal_mul,toReal_eLpNorm,lpNorm_one_eq_integral_norm
    (hf.mono_measure (show μB ≤ volume from Measure.restrict_le_self)).aestronglyMeasurable] at hc
  exact hc

def radial (f : E → V) (x c : E) (s : ℝ) (y : E) := s^3 • f (x + s^4 • (c+y))

theorem radial_norm (f : E → V) (hf : Continuous f) (x c : E) {s : ℝ} (hs : s ≠ 0) :
    lpNorm (radial f x c s) 4 volume = lpNorm f 4 volume := by
  have hg : Continuous (radial f x c s) := by unfold radial; fun_prop
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  congr 1
  have h4 : (4 : ℝ≥0∞).toReal = ((4:ℕ):ℝ) := by norm_num
  let g (y : E) := ‖f y‖ ^ (4:ℕ)
  simp_rw [h4,Real.rpow_natCast]
  change (∫ y : E, ‖s^3 • f (x+s^4 • (c+y))‖ ^ (4:ℕ)) = ∫ y, g y
  simp_rw [norm_smul,mul_pow,Real.norm_eq_abs]
  rw [integral_const_mul,
    integral_add_left_eq_self (fun z : E => g (x+s^4 • z)) c,
    Measure.integral_comp_smul_of_nonneg volume (fun z => g (x+z)) (s^4)
      (hR := by positivity),dim,integral_add_left_eq_self g x,smul_eq_mul,
    ← mul_assoc, ← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (s^3)^4),
    show (s^3)^4 = (s^4)^3 by ring,mul_inv_cancel₀ (by positivity),one_mul]

theorem radial_bound (f : CcInfB V) (x c : E) (s : ℝ) :
    (∫ y, ‖radial f.1 x c s y‖ ∂μB) ≤ lpNorm f.1 4 volume * size := by
  by_cases hs : s = 0
  · simp [hs,radial]
    exact mul_nonneg lpNorm_nonneg size_nonneg
  let A : E ≃ₜ E := ((Homeomorph.addLeft c).trans (Homeomorph.smulOfNeZero (s^4)
    (by positivity))).trans (Homeomorph.addLeft x)
  have hh : MemLp (f.1 ∘ A) 4 volume :=
    ((CcInfB.contDiff f).continuous.comp A.continuous).memLp_of_hasCompactSupport
      ((CcInfB.hasCompactSupport f).comp_homeomorph A)
  have he := integral_norm (radial f.1 x c s) (hh.const_smul (s^3))
  rw [radial_norm _ (CcInfB.contDiff f).continuous x c hs] at he
  exact he

end Gromov.Physics.Sobolev
