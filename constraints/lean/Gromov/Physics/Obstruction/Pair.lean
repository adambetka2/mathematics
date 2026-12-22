module

public import Gromov.Physics.Obstruction.Regular
public import Gromov.Physics.Shrinking.Support
public import Gromov.Physics.Core.Green

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem on_ball {f : Vec 3 → E} (hf : ContinuousOn f ball) : MemLp f 2 μB := by
  obtain ⟨C,h⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono unitBall_subset_closedBallE_one).aestronglyMeasurable
    unitBall_measurableSet) C ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  exact h x (unitBall_subset_closedBallE_one hx)

open Classical in
def onB (f : Vec 3 → E) : L2B E :=
  if h : ContinuousOn f ball then (on_ball h).toLp f else 0

theorem onB_ae {f : Vec 3 → E} (hf : ContinuousOn f ball) :
    (onB f : Vec 3 → E) =ᵐ[μB] f := by
  rw [onB, dite_eq_left hf]
  exact MemLp.coeFn_toLp (on_ball hf)

def volumeFactor : ℝ := (measureUnivNNReal μB : ℝ) ^ ((2 : ENNReal).toReal⁻¹)

theorem volumeFactor_nonneg : 0 ≤ volumeFactor := by unfold volumeFactor; positivity

theorem onB_bound {f : Vec 3 → E} (hf : ContinuousOn f ball)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x ∈ ball, ‖f x‖ ≤ C) : ‖onB f‖ ≤ volumeFactor*C := by
  apply Lp.norm_le_of_ae_bound hc
  filter_upwards [ae_restrict_mem unitBall_measurableSet, onB_ae hf] with x hx he
  rw [he]
  exact h x (unitBall_subset_closedBallE_one hx)

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

def paired (a : L2B E) (b : L2B F) : L2B E × L2B F →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ _ _)

lemma paired_eq (a : L2B E) (b : L2B F) (z : L2B E × L2B F) :
    paired a b z = ⟪z.1,a⟫ + ⟪z.2,b⟫ := by
  change ⟪a,z.1⟫ + ⟪b,z.2⟫ = _
  rw [real_inner_comm a,real_inner_comm b]

lemma paired_bound (a : L2B E) (b : L2B F) (z : L2B E × L2B F) :
    |paired a b z| ≤ (‖a‖+‖b‖)*‖z‖ := by
  rw [paired_eq,add_mul]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _)))

lemma paired_integral (a : L2B E) (b : L2B F) (z : L2B E × L2B F) :
    paired a b z = ∫ x in unitBall, (⟪z.1 x,a x⟫ + ⟪z.2 x,b x⟫) := by
  rw [paired_eq, L2.inner_def, L2.inner_def, integral_add (L2.integrable_inner z.1 a)
    (L2.integrable_inner z.2 b)]

def probe (t r : ℝ) : Y →L[ℝ] ℝ :=
  paired (onB (lapse t r)) (onB (fun x => toE3 (shift r x)))

theorem real_pair (v w : Vec 3) : ⟪toE3 v,toE3 w⟫ = euclInner v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, euclInner, mul_comm]

theorem probe_integral (t r : ℝ) {f : Y} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (hh : (f.1 : Vec 3 → ℝ) =ᵐ[μB] ρ)
    (hk : (f.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (J x)) :
    probe t r f = ∫ x in unitBall, (ρ x * lapse t r x + euclInner (J x) (shift r x)) := by
  rw [probe, paired_integral]
  refine integral_congr_ae ?_
  have h : ContinuousOn (fun x => toE3 (shift r x)) ball :=
    (toE3.continuous.comp (shift_smooth r).continuous).continuousOn
  filter_upwards [hh,hk,onB_ae (lapse_smooth t r).continuous.continuousOn,onB_ae h]
    with x hρ hJ ha hb
  rw [hρ,hJ,ha,hb,real_pair,RCLike.inner_apply,conj_trivial,mul_comm (lapse t r x)]

end Gromov.Physics.Obstruction
