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

theorem jac_part (i : Fin 3) (f : CcInfB V) :
    pderivCcInfB i (jac f) = jac (pderivCcInfB i f) := by
  apply Subtype.ext
  funext x
  apply ContinuousLinearMap.ext
  intro v
  let T : (E →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (eVec i)
  have he := (CcInfB.contDiff f).contDiffAt (x := x)
  have hd := (he.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fderiv ℝ f.1) x (eVec i) v = fderiv ℝ (T ∘ fderiv ℝ f.1) x v
  rw [(T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  exact (he.isSymmSndFDerivAt (by simp)).eq _ _

theorem k_grad (v : Tests) : lpNorm (jac (mat v.2)).1 2 volume ≤ 3 * ‖Dilation.insert v‖ := by
  apply bound
  intro i
  rw [mat_part]
  exact (mat_bound _).trans ((H1Space.norm_d1_le_norm (embedH1 v.2) i).trans
    (norm_snd_le (Dilation.insert v)))

theorem h_grad (v : Tests) : lpNorm (jac (jac (mat v.1))).1 2 volume ≤ 9 * ‖Dilation.insert v‖ := by
  rw [show (9:ℝ) = 3*3 by norm_num,mul_assoc]
  apply bound
  intro i
  rw [jac_part,mat_part]
  apply bound
  intro j
  rw [mat_part]
  exact (mat_bound _).trans ((H2Space.norm_d2_le_norm (embedH2 v.1) i j).trans
    (norm_fst_le (Dilation.insert v)))

variable [FiniteDimensional ℝ V]

def sconst (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : ℝ :=
  eLpNormLESNormFDerivOfLeConst V volume ball 2 4

theorem spos : 0 ≤ sconst V := by unfold sconst; positivity

theorem four (f : CcInfB V) : lpNorm f.1 4 volume ≤ sconst V * lpNorm (jac f).1 2 volume := by
  have he := eLpNorm_le_eLpNorm_fderiv_of_le volume (p := 2) (q := 4)
    ((CcInfB.contDiff f).of_le (by simp))
    (((subset_tsupport _).trans (CcInfB.tsupport_subset f)).trans unitBall_subset_closedBallE_one)
    (by norm_num) (by rw [dim]; norm_num) (by rw [dim]; norm_num)
    (closedBallE_isCompact 1).isBounded
  norm_num only [ENNReal.coe_ofNat] at he
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (CcInfB.memLp_R3 (jac f)).eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hh
  exact hh

theorem k_four (v : Tests) :
    lpNorm (mat v.2).1 4 volume ≤ (sconst M * 3) * ‖Dilation.insert v‖ :=
  (four _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k_grad v) spos)

theorem h_four (v : Tests) :
    lpNorm (jac (mat v.1)).1 4 volume ≤ (sconst D * 9) * ‖Dilation.insert v‖ :=
  (four _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h_grad v) spos)

end Gromov.Physics.Sobolev
