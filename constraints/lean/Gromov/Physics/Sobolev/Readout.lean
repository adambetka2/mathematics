module

public import Gromov.Physics.Sobolev.Agreement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Nash Einstein.Augmented

abbrev Source := E → ℝ × E
def Represents (y : Y) (f : Source) : Prop :=
  (y.1 : E → ℝ) =ᵐ[μB] (fun x => (f x).1) ∧
  (y.2 : E → EuclVec) =ᵐ[μB] (fun x => toE3 (f x).2)

def left : ℝ × E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
def right : ℝ × E →L[ℝ] EuclVec := toE3.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)

def sample (f : Source) : Y := (Obstruction.onB (left ∘ f),Obstruction.onB (right ∘ f))

def error (t r : ℝ) (v : Tests) : Y := sample (rem t r v)

theorem represents_sample {f : Source} (hf : ContinuousOn f ball) : Represents (sample f) f :=
  ⟨Obstruction.onB_ae (left.continuous.comp_continuousOn hf),
    Obstruction.onB_ae (right.continuous.comp_continuousOn hf)⟩

theorem classical {t r : ℝ} (hr : |r| ≤ 1/2) {v : Tests} (hv : Valid t r v) :
    Represents (L t r (Dilation.insert v) + error t r v) (geometric t r v) := by
  obtain ⟨hl,hm⟩ := vacuum_agrees t hr v.1 v.2
  obtain ⟨ha,hb⟩ := represents_sample (rem_continuous hr hv)
  constructor
  · filter_upwards [Lp.coeFn_add (L t r (Dilation.insert v)).1 (error t r v).1,hl,ha,
      ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 hx
    change ((L t r (Dilation.insert v)).1 + (error t r v).1) x = _
    rw [h1,Pi.add_apply,show (L t r (Dilation.insert v)).1 x = (tangent t r v x).1 from h2,
      show (error t r v).1 x = (rem t r v x).1 from h3,
      exact_remainder hr hv (unitBall_subset_closedBallE_one hx),Prod.fst_sub,add_sub_cancel]
  · filter_upwards [Lp.coeFn_add (L t r (Dilation.insert v)).2 (error t r v).2,hm,hb,
      ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 hx
    change ((L t r (Dilation.insert v)).2 + (error t r v).2) x = _
    rw [h1,Pi.add_apply,show (L t r (Dilation.insert v)).2 x = toE3 (tangent t r v x).2 from h2,
      show (error t r v).2 x = toE3 (rem t r v x).2 from h3,
      exact_remainder hr hv (unitBall_subset_closedBallE_one hx),Prod.snd_sub,map_sub,add_sub_cancel]

theorem insert_zero : Dilation.insert 0 = 0 := by
  simpa using Dilation.insert_sub 0 0

theorem error_zero (t r : ℝ) : error t r 0 = 0 := by
  have he : rem t r 0 = (0 : Source) := by
    funext x
    have hz : perturb 0 x = 0 := by simpa using perturb_sub 0 0 x
    simp [rem,Dilation.residual,hz]
  unfold error
  rw [he]
  have h := represents_sample (f := (0 : Source)) continuousOn_const
  apply Prod.ext
  · exact Lp.ext (h.1.trans (Lp.coeFn_zero ℝ 2 μB).symm)
  · apply Lp.ext
    refine h.2.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero EuclVec 2 μB).symm)
    exact Filter.Eventually.of_forall fun x => map_zero toE3

theorem sample_bound {f g : Source} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    {W : E → ℝ} (hW : Controlled W total) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ ball, ‖f x - g x‖ ≤ a * W x) :
    ‖sample f - sample g‖ ≤ max ‖left‖ ‖right‖ * total * a := by
  have hb {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (T : ℝ × E →L[ℝ] V) :
      ‖Obstruction.onB (T ∘ f) - Obstruction.onB (T ∘ g)‖ ≤ ‖T‖ * total * a := by
    let B := hW.mem.toLp W
    have hn : ‖B‖ ≤ total := by
      rw [Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp hW.mem),toReal_eLpNorm]
      exact hW.bound
    refine le_trans (b := (‖T‖*a) * ‖B‖) ?_
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring))
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (Obstruction.onB (T ∘ f)) (Obstruction.onB (T ∘ g)),
      Obstruction.onB_ae (T.continuous.comp_continuousOn hf),
      Obstruction.onB_ae (T.continuous.comp_continuousOn hg),
      MemLp.coeFn_toLp hW.mem,ae_restrict_mem unitBall_measurableSet] with x h1 h2 h3 h4 hx
    rw [h1,Pi.sub_apply,h2,h3,Function.comp_apply,Function.comp_apply,← map_sub,show B x = W x from h4,
      Real.norm_eq_abs,abs_of_nonneg (hW.pos x),mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h x (unitBall_subset_closedBallE_one hx)) (norm_nonneg _))
  have hp := total_pos
  rw [Prod.norm_def]
  exact max_le ((hb left).trans (by gcongr; exact le_max_left _ _))
    ((hb right).trans (by gcongr; exact le_max_right _ _))

theorem difference :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
      (∀ v, ‖Dilation.insert v‖ ≤ ε → Valid t r v) ∧
      ∀ v w, ‖Dilation.insert v‖ ≤ ε → ‖Dilation.insert w‖ ≤ ε →
        ‖error t r v - error t r w‖ ≤ A * max ‖Dilation.insert v‖ ‖Dilation.insert w‖ *
          ‖Dilation.insert v - Dilation.insert w‖ := by
  obtain ⟨ε,K,hε,hK,h⟩ := local_bound
  have ht := total_pos
  refine ⟨ε,(max ‖left‖ ‖right‖ * total * K)+1,hε,by positivity,fun t r hT hr => ?_⟩
  have hd (v) (hv : ‖Dilation.insert v‖ ≤ ε) : Valid t r v := (h t r hT hr v v hv hv).1
  refine ⟨hd,fun v w hv hw => ?_⟩
  obtain ⟨W,hW,he⟩ := (h t r hT hr v w hv hw).2
  refine (sample_bound (rem_continuous hr (hd _ hv)) (rem_continuous hr (hd _ hw))
    hW (by positivity) he).trans ?_
  rw [← mul_assoc,← mul_assoc]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end Gromov.Physics.Sobolev
