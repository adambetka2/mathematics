module

public import Gromov.Physics.Dilation
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology

abbrev E := Vec 3
abbrev M := SMat 3
abbrev D := E →L[ℝ] M

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem dim : Module.finrank ℝ E = 3 := by simp [E,Vec]

theorem embed_norm (f : CcInfB V) :
    ‖embedL2R3 f‖ = lpNorm f.1 2 volume := by
  rw [Lp.norm_def,eLpNorm_congr_ae (embedL2R3_coeFn f),toReal_eLpNorm]

def jac (f : CcInfB V) : CcInfB (E →L[ℝ] V) :=
  ⟨fderiv ℝ f.1,(CcInfB.contDiff f).fderiv_right (by simp),
    (CcInfB.hasCompactSupport f).fderiv ℝ, by
      exact (tsupport_fderiv_subset ℝ).trans (CcInfB.tsupport_subset f)⟩

def mat (f : Test) : CcInfB M :=
  ⟨field f,smooth_field f,(CcInfB.hasCompactSupport f).comp_left
      (show Sym2Tensor.toSMatCLM 0 = 0 from map_zero _), by
    refine Set.Subset.trans ?_ (CcInfB.tsupport_subset f)
    apply closure_mono
    intro x hx h
    apply hx
    change Sym2Tensor.toSMatCLM (f.1 x) = 0
    rw [show f.1 x = 0 from h,map_zero]⟩

theorem mat_part (f : Test) (i : Fin 3) :
    pderivCcInfB i (mat f) = mat (pderivCcInfB i f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (Sym2Tensor.toSMatCLM ∘ f.1) x (eVec i) =
    Sym2Tensor.toSMatCLM (fderiv ℝ f.1 x (eVec i))
  rw [(Sym2Tensor.toSMatCLM.hasFDerivAt.comp x
    ((CcInfB.contDiff f).differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem mat_bound (f : Test) :
    lpNorm (mat f).1 2 volume ≤ ‖embedL2R3 f‖ := by
  rw [embed_norm,← lpNorm_norm (CcInfB.memLp_R3 f).aestronglyMeasurable]
  apply lpNorm_mono_real (CcInfB.memLp_R3 f).norm
  intro x
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    (f.1 x).entry_abs_le_norm i j

theorem op_bound (A : E →L[ℝ] V) : ‖A‖ ≤ ∑ i, ‖A (eVec i)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  have he : ∑ i, x i • (eVec i : E) = x := by
    ext j
    simp [eVec,Pi.single_apply]
  calc
    ‖A x‖ = ‖∑ i, x i • A (eVec i)‖ := by simp only [← map_smul,← map_sum,he]
    _ ≤ ∑ i, ‖x i • A (eVec i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)

theorem bound (f : CcInfB V) {b : ℝ} (h : ∀ i, lpNorm (pderivCcInfB i f).1 2 volume ≤ b) :
    lpNorm (jac f).1 2 volume ≤ 3*b := by
  let g (i : Fin 3) : E → ℝ := fun x => ‖(pderivCcInfB i f).1 x‖
  have hg (i) (_ : i ∈ univ) : MemLp (g i) 2 volume := (CcInfB.memLp_R3 _).norm
  calc
    _ ≤ lpNorm (∑ i, g i) 2 volume := by
      apply lpNorm_mono_real (memLp_finsetSum _ hg)
      intro x
      exact op_bound _
    _ ≤ ∑ i, lpNorm (g i) 2 volume := lpNorm_sum_le hg (by norm_num)
    _ ≤ ∑ _ : Fin 3, b := sum_le_sum fun i _ => by
      unfold g
      rw [lpNorm_norm (CcInfB.memLp_R3 _).aestronglyMeasurable]
      exact h i
    _ = _ := by simp

end Gromov.Physics.Sobolev
