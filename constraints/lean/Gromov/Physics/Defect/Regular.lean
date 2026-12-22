module

public import Gromov.Physics.Defect.Factor
import all Gromov.Physics.Obstruction.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma joint {f : Frames.Field E} (h : Frames.Smooth f) :
    ContDiff ℝ ∞ (fun w : Box => f w.1 w.2.2) :=
  ContDiff.comp (f := fun z : Box => (z.1,z.2.2)) h (by fun_prop)

lemma partial_smooth {f : Frames.Field ℝ} (h : Frames.Smooth f) (i : Fin 3) :
    Frames.Smooth (fun t => pderiv i (f t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  have hh : ContDiff ℝ ∞ (fun z : ℝ × Vec 3 => f z.1 z.2) := h
  have he := hh.fderiv_right (m := ∞) (by simp)
  have he' := (he.clm_apply (contDiff_const (c := ((0:ℝ),eVec i)))).contDiffAt (x := w)
  apply he'.congr_of_eventuallyEq
  filter_upwards with z
  have ha := ((hh.differentiable (by simp) z).hasFDerivAt.comp (f := fun x => (z.1,x)) z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)))
  change fderiv ℝ ((fun z : ℝ × Vec 3 => f z.1 z.2) ∘ fun x => (z.1,x)) z.2 (eVec i) = _
  rw [ha.fderiv]
  rfl

theorem hes_smooth {f : Frames.Field ℝ} (h : Frames.Smooth f) : Frames.Smooth (hes f) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => partial_smooth (partial_smooth h j) i

theorem jac_smooth {f : Frames.Field (Vec 3)} (h : Frames.Smooth f) : Frames.Smooth (jac f) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    partial_smooth (f := fun t x => f t x j) (contDiff_pi.mp h j) i

variable {w : Box} {F : Expansion}

theorem smooth_second (hp : w.2.1 • w.2.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (fun z : Box => eK z.1 z.2.1 z.2.2) w := by
  have he : ContDiffAt ℝ ∞ (fun z : Box => z.2.1 • z.2.2) w := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun z : Box => vacW (z.2.1 • z.2.2)) w :=
    (vacW_contDiffAt hp).comp (f := fun z : Box => z.2.1 • z.2.2) w he
  have ha : ContDiffAt ℝ ∞ (fun z : Box => vacA (z.2.1 • z.2.2)) w :=
    (vacA_contDiffAt hp).comp (f := fun z : Box => z.2.1 • z.2.2) w he
  have hs : ContDiffAt ℝ ∞ (fun z : Box => s z.2.1 z.2.2) w :=
    ha.inv (vacA_pos hp).ne'
  have hds : ContDiffAt ℝ ∞ (fun z : Box => ds z.2.1 z.2.2) w := by
    unfold ds
    refine ContDiffAt.div (by fun_prop) (ha.mul (contDiffAt_const.add ha)) ?_
    have h := vacA_pos hp
    exact (by positivity : 0 < vacA (w.2.1 • w.2.2) * (1+vacA (w.2.1 • w.2.2))).ne'
  have hv : ContDiffAt ℝ ∞ (fun z : Box => ev z.2.1 z.2.2) w := by unfold ev; fun_prop
  have hw' : ContDiffAt ℝ ∞ (fun z : Box => ew z.2.1 z.2.2) w := by
    unfold ew dv
    exact ContDiffAt.div (by fun_prop) (contDiffAt_const.add hw) (one_w_pos hp).ne'
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [eK] <;> fun_prop

set_option maxHeartbeats 1300000 in
theorem smooth_at (h : Regular F) (he : w.2.1 • w.2.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (remPair F) w := by
  have hb := smooth_coeff (w := w) he
  have hb₁ : ContDiffAt ℝ ∞ (fun z : Box => (bg z.1 z.2.1 z.2.2).1) w := hb.fst
  have hb₂ : ContDiffAt ℝ ∞ (fun z : Box => (bg z.1 z.2.1 z.2.2).2) w := hb.snd
  have hd := smooth_divided (w := w) he
  have hk : ContDiffAt ℝ ∞ (fun z : Box => dK z.1 z.2.1 z.2.2) w := hd.fst
  have hj : ContDiffAt ℝ ∞ (fun z : Box => dD z.1 z.2.1 z.2.2) w := hd.snd
  have hE := smooth_second (w := w) he
  have hn : ContDiffAt ℝ ∞ (fun z : Box => F.n0 z.1) w := h.n0.contDiffAt.comp w (by fun_prop)
  have hv : ContDiffAt ℝ ∞ (fun z : Box => F.v0 z.1) w := h.v0.contDiffAt.comp w (by fun_prop)
  have hn₁ := (joint h.n1).contDiffAt (x := w)
  have hn₂ := (joint h.n2).contDiffAt (x := w)
  have hn₃ := (joint h.n3).contDiffAt (x := w)
  have hn₄ := (joint h.n4).contDiffAt (x := w)
  have hv₁ := (joint h.v1).contDiffAt (x := w)
  have hv₂ := (joint h.v2).contDiffAt (x := w)
  have hv₃ := (joint h.v3).contDiffAt (x := w)
  have hv₄ := (joint h.v4).contDiffAt (x := w)
  have hH₃ := (joint (hes_smooth h.n3)).contDiffAt (x := w)
  have hH₄ := (joint (hes_smooth h.n4)).contDiffAt (x := w)
  have hZ₁ := (joint (jac_smooth h.v1)).contDiffAt (x := w)
  have hZ₂ := (joint (jac_smooth h.v2)).contDiffAt (x := w)
  have hZ₃ := (joint (jac_smooth h.v3)).contDiffAt (x := w)
  have hZ₄ := (joint (jac_smooth h.v4)).contDiffAt (x := w)
  unfold remPair
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold metricRem rev curvature polar drift tr h₃ n₁ n₂ v₁ z₂ z₃
    fun_prop
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold stressRem stress tr n₂ z₃
    fun_prop

theorem smooth (h : Regular F) (hp : w ∈ patch) : ContDiffAt ℝ ∞ (remPair F) w :=
  smooth_at h (in_chart (r := w.2.1) (abs_le.mpr hp.2.1) hp.2.2)

theorem lead_cont (h : Regular F) : Continuous (lead F) := by
  have he : lead F = fun p => remPair F (p.1,0,p.2) := funext fun _ => (at_zero _ _ _).symm
  rw [he]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := (smooth_at (w := (p.1,0,p.2)) h (by simp [vacPatch3])).continuousAt
  exact hp.comp (f := fun z : ℝ × Vec 3 => (z.1,0,z.2)) (by fun_prop)

theorem weight_one (h : Regular F) {k : Fin 10}
    (hk : ∀ t, Projected.Channels.weights t k = 1) : Weighted F k :=
  ⟨lead F,lead_cont h,fun t x => by rw [hk,one_smul]⟩

end Gromov.Physics.Defect
