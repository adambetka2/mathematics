module

public import Gromov.Physics.Shrinking.ClassicalResult
public import Gromov.Physics.Shrinking.Modes

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

abbrev Background := Vec 3 → SMat 3 × DK

def coeff (r : ℝ) (b : Background) (x : Vec 3) : (J →L[ℝ] ℝ) × (J →L[ℝ] EuclVec) :=
  (coeffH r (b x).1, coeffM r (b x).1 (b x).2)

def lower (r : ℝ) (b : Background) : X →L[ℝ] Y :=
  ((multiply (fun x => (coeff r b x).1)).prod (multiply (fun x => (coeff r b x).2))).comp jet

def weak (r : ℝ) (b : Background) : X →L[ℝ] Y :=
  flat + r • lower r b

variable {b : Background} {r : ℝ} {A : Vec 3 → SMat 3}

def Agrees (T : X →L[ℝ] Y) (A : Vec 3 → SMat 3) : Prop :=
  ∀ h k : Test,
    ((T (test h k)).1 : Vec 3 → ℝ) =ᵐ[μB]
      (fun x => linHamiltonian flatMetric A (field h) (field k) x) ∧
    ((T (test h k)).2 : Vec 3 → EuclVec) =ᵐ[μB]
      (fun x => toE3 (linMomentum flatMetric A (field h) (field k) x))

theorem agrees_unique {T U : X →L[ℝ] Y} (ht : Agrees T A) (hu : Agrees U A) : T = U := by
  apply ContinuousLinearMap.ext
  have hd : DenseRange (fun p : Test × Test => test p.1 p.2) :=
    (denseRange_embedH02 (V := Sym2Tensor)).prodMap (denseRange_embedH01 (V := Sym2Tensor))
  have he : T ∘ (fun p : Test × Test => test p.1 p.2) = U ∘ (fun p : Test × Test => test p.1 p.2) := by
    funext p
    have hh := ht p.1 p.2
    have hk := hu p.1 p.2
    exact Prod.ext (Lp.ext (hh.1.trans hk.1.symm)) (Lp.ext (hh.2.trans hk.2.symm))
  exact congrFun (hd.equalizer T.continuous U.continuous he)

theorem coeff_continuous (hb : ContinuousOn b ball) (r : ℝ) : ContinuousOn (coeff r b) ball :=
  (continuous_coeffH.prodMk continuous_coeffM).comp_continuousOn (continuousOn_const.prodMk hb)

theorem weak_agrees (hb : ContinuousOn b ball)
    (hK : ∀ x ∈ unitBall, ∀ i j, A x i j = r * (b x).1 i j)
    (hD : ∀ x ∈ unitBall, ∀ a i j, pderiv a (fun y => A y i j) x = r^2 * (b x).2 a i j) :
    Agrees (weak r b) A := by
  intro h k
  let u := test h k
  have hc := coeff_continuous hb r
  constructor
  · let T := multiply (fun x => (coeff r b x).1)
    change ((restrictB (weakLinH (embedH02 h)) + r • T (jet u) : L2B ℝ) : Vec 3 → ℝ) =ᵐ[μB] _
    filter_upwards [Lp.coeFn_add (restrictB (weakLinH (embedH02 h))) (r • T (jet u)),
      restrictB_coeFn (weakLinH (embedH02 h)), ae_restrict_of_ae (s := unitBall) (weakLinH_embedH02 h),
      Lp.coeFn_smul r (T (jet u)), multiply_ae hc.fst (jet u), jet_test h k,
      ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 h4 h5 h6 hx
    change (T (jet u) : Vec 3 → ℝ) x = (coeff r b x).1 (jet u x) at h5
    change (jet u : Vec 3 → J) x = _ at h6
    rw [h1,Pi.add_apply,h2,h3,h4,Pi.smul_apply,h5,h6]
    exact (classical_h h k (hK x hx)).symm
  · let T := multiply (fun x => (coeff r b x).2)
    change ((restrictB (weakLinM (embedH01 k)) + r • T (jet u) : L2B EuclVec) :
      Vec 3 → EuclVec) =ᵐ[μB] _
    filter_upwards [Lp.coeFn_add (restrictB (weakLinM (embedH01 k))) (r • T (jet u)),
      restrictB_coeFn (weakLinM (embedH01 k)), ae_restrict_of_ae (s := unitBall) (weakLinM_embedH01 k),
      Lp.coeFn_smul r (T (jet u)), multiply_ae hc.snd (jet u), jet_test h k,
      ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 h4 h5 h6 hx
    change (T (jet u) : Vec 3 → EuclVec) x = (coeff r b x).2 (jet u x) at h5
    change (jet u : Vec 3 → J) x = _ at h6
    rw [h1,Pi.add_apply,h2,h3,h4,Pi.smul_apply,h5,h6]
    exact (classical_m h k (hK x hx) (hD x hx)).symm

theorem perturb (hb : ContinuousOn b ball) {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ x ∈ ball, ‖coeff r b x‖ ≤ C) :
    ‖weak r b - flat‖ ≤ C * ‖jet‖ * |r| := by
  have hh := coeff_continuous hb r
  have h1 := multiply_le hh.fst hc fun x hx => (norm_fst_le _).trans (hC x hx)
  have h2 := multiply_le hh.snd hc fun x hx => (norm_snd_le _).trans (hC x hx)
  rw [weak, add_sub_cancel_left]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖r • lower r b x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_comm _ |r|, mul_assoc, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
  have he : ‖jet x‖ ≤ ‖jet‖ * ‖x‖ := jet.le_opNorm x
  apply max_le
  · exact ((multiply (fun y => (coeff r b y).1)).le_opNorm (jet x)).trans (mul_le_mul h1 he (norm_nonneg _) hc)
  · exact ((multiply (fun y => (coeff r b y).2)).le_opNorm (jet x)).trans (mul_le_mul h2 he (norm_nonneg _) hc)

end Gromov.Physics.Shrinking
