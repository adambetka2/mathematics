module

public import Gromov.Physics.Scaling.Order

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Scaling
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash

abbrev P := ℝ × ℝ
abbrev Q := P × Vec 3
def region (δ : ℝ) : Set Q := (Set.Icc (-1) 1 ×ˢ Set.Icc 0 δ) ×ˢ Shrinking.ball

theorem compact_region (δ : ℝ) : IsCompact (region δ) :=
  (isCompact_Icc.prod isCompact_Icc).prod (closedBallE_isCompact 1)

def ambient (p : ℝ × Vec 3) : SMat 3 × SMat 3 := (vacMetric3 p.2, vacK3 p.1 p.2)

theorem ambient_smooth (p : ℝ × Vec 3) (hp : p.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ ambient p := by
  have hv : ContDiffAt ℝ ∞ (fun w : ℝ × Vec 3 => vacV w.2) p :=
    (vacV_contDiffAt hp).comp p contDiffAt_snd
  have hw : ContDiffAt ℝ ∞ (fun w : ℝ × Vec 3 => vacW w.2) p :=
    (vacW_contDiffAt hp).comp p contDiffAt_snd
  unfold ambient vacMetric3
  apply ContDiffAt.prodMk contDiffAt_const
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [vacK3] <;> fun_prop

def spaceJet (p : P) (x : Vec 3) : BG := jet 7 (fun y => (vacMetric3 y,vacK3 p.1 y)) (p.2 • x)

theorem spaceJet_smooth {w : Q} (hw : w.1.2 • w.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (fun w : Q => spaceJet w.1 w.2) w := by
  let U := (fun z : ℝ × Vec 3 => z.2) ⁻¹' vacPatch3
  have hu : IsOpen U := vacPatch3_isOpen.preimage continuous_snd
  let f (z : Q) := (z.1.1,z.1.2 • z.2)
  have he : f w ∈ U := hw
  exact (spatial_smooth 7 hu ambient_smooth he).comp (f := f) w (by unfold f; fun_prop)

structure Healthy (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/2
  aug : ∀ w ∈ region δ, AugNoKIDJet vacMetric3 (vacK3 w.1.1) vacRows (w.1.2 • w.2)

theorem healthy : ∃ δ, Healthy δ := by
  obtain ⟨δ,hd,-,-,h⟩ := vacK3_common_neighborhood
  refine ⟨min δ (1/2),lt_min hd (by norm_num),min_le_right _ _, ?_⟩
  intro w hw
  apply h _ hw.1.1
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1.2.1]
  exact ((mul_le_mul_of_nonneg_left ((norm_le_euclNorm w.2).trans hw.2) hw.1.2.1).trans_eq
    (mul_one _)).trans (hw.1.2.2.trans (min_le_left _ _))

variable {δ : ℝ} {w : Q}

theorem Healthy.chart (h : Healthy δ) (hw : w ∈ region δ) : w.1.2 • w.2 ∈ vacPatch3 :=
  Shrinking.in_chart ((abs_of_nonneg hw.1.2.1).le.trans (hw.1.2.2.trans h.small)) hw.2

theorem reg_K (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) : Reg (vacK3 t) x := by
  filter_upwards [vacPatch3_isOpen.mem_nhds hx] with y hy
  exact vacK3_contDiffAt_patch t hy

def sectionMap (f : Vec 3 → F) (p : P) (x : Vec 3) : SMat 3 × SMat 3 :=
  let A := augEinsteinMachineCoeff vacRows (spaceJet p x)
  ((A (weighted 2 p.2 f x)).1, (A (weighted 3 p.2 f x)).2)

set_option maxHeartbeats 1400000 in
theorem section_smooth (h : Healthy δ) (hw : w ∈ region δ)
    {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (fun z : Q => sectionMap f z.1 z.2) w := by
  have hmem : spaceJet w.1 w.2 ∈ augNoKIDJetDomain7 vacRows :=
    jet_mem_augNoKIDJetDomain7 vacRows (vacMetric3_isMetric.atPt _) (reg_K _ (h.chart hw)) (h.aug w hw)
  have hc := ((augEinsteinMachineCoeff_contDiffOn vacRows).contDiffAt
    ((isOpen_augNoKIDJetDomain7 vacRows).mem_nhds hmem)).comp w (spaceJet_smooth (w := w) (h.chart hw))
  exact (hc.clm_apply (weighted_smooth 2 hf).contDiffAt).fst.prodMk
    (hc.clm_apply (weighted_smooth 3 hf).contDiffAt).snd

end Gromov.Physics.Scaling
