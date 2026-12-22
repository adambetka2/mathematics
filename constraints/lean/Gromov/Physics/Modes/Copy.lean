module

public import Gromov.Physics.Modes.Signal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology ENNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_scale (a : ℝ) (x : E) : euclNorm (a^2 • x) = a^2 * euclNorm x := by
  rw [← norm_toE3,← norm_toE3,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

variable {a : ℝ}

def copy (ha : 1 ≤ a) (c : ℝ) (f : CcInfB V) : CcInfB V := by
  have hp := lt_of_lt_of_le one_pos ha
  let T : E ≃ₜ E := Homeomorph.smulOfNeZero (a^2) (by positivity)
  have he : ContDiff ℝ ∞ (fun x : E => c • f.1 (a^2 • x)) :=
    ((CcInfB.contDiff f).comp (by fun_prop : ContDiff ℝ ∞ (fun x : E => a^2 • x))).const_smul c
  have hc : HasCompactSupport (fun x : E => c • f.1 (a^2 • x)) :=
    ((CcInfB.hasCompactSupport f).comp_homeomorph T).comp_left (g := fun z => c • z) (by simp)
  refine ⟨_,he,hc,fun x hx => ?_⟩
  have ht : tsupport (fun y : E => c • f.1 (a^2 • y)) ⊆ T ⁻¹' tsupport f.1 := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage T.continuous)
    intro y hy
    change T y ∈ tsupport f.1
    refine subset_tsupport _ (fun h => hy ?_)
    change c • f.1 (T y) = 0
    rw [show f.1 (T y) = 0 from h,smul_zero]
  have hv := (mem_unitBall_iff_euclNorm _).mp (CcInfB.tsupport_subset f (ht hx))
  change euclNorm (a^2 • x) < 1 at hv
  rw [norm_scale] at hv
  exact (mem_unitBall_iff_euclNorm _).mpr
    (lt_of_le_of_lt (le_mul_of_one_le_left (euclNorm_nonneg _) (one_le_pow₀ ha)) hv)

theorem copy_apply (ha : 1 ≤ a) (c : ℝ) (f : CcInfB V) (x : E) :
    (copy ha c f).1 x = c • f.1 (a^2 • x) := rfl

theorem copy_derivative (ha : 1 ≤ a) (c : ℝ) (f : CcInfB V) (i : Fin 3) :
    pderivCcInfB i (copy ha c f) = copy ha (c*a^2) (pderivCcInfB i f) := by
  apply Subtype.ext
  funext x
  let T : E →L[ℝ] E := a^2 • ContinuousLinearMap.id ℝ _
  have hf := ((CcInfB.contDiff f).differentiable (by simp) (T x)).hasFDerivAt
  have hu := (hf.comp x T.hasFDerivAt).const_smul c
  change fderiv ℝ (c • (f.1 ∘ T)) x (eVec i) =
    (c*a^2) • fderiv ℝ f.1 (T x) (eVec i)
  rw [hu.fderiv]
  change c • fderiv ℝ f.1 (T x) (a^2 • eVec i) = _
  rw [map_smul,smul_smul]

theorem squared (f : CcInfB V) :
    ‖embedL2R3 f‖^2 = ∫ x, ‖f.1 x‖ ^ 2 := by
  rw [Sobolev.embed_norm,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (CcInfB.contDiff f).continuous.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = ((2:ℕ):ℝ) := by norm_num
  simp_rw [h2,Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem norm_copy (ha : 1 ≤ a) {c : ℝ} (hc : 0 ≤ c) (f : CcInfB V) :
    ‖embedL2R3 (copy ha c f)‖ = (c/a^3) * ‖embedL2R3 f‖ := by
  have hp := lt_of_lt_of_le one_pos ha
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [squared,mul_pow,squared]
  simp_rw [copy_apply,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun z => ‖f.1 z‖^2) (a^2) (hR := by positivity),
    Sobolev.dim,smul_eq_mul]
  ring

end Gromov.Physics.Modes
