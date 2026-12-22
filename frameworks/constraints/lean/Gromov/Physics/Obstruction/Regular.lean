module

public import Gromov.Physics.Obstruction.Factor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def remTest (w : Box) : SMat 3 × SMat 3 :=
  (alpha w.1 w.2.1 w.2.2, beta w.1 w.2.1 w.2.2)

variable {w : Box}

private theorem smooth_divided (hp : w.2.1 • w.2.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (fun z : Box => (dK z.1 z.2.1 z.2.2, dD z.1 z.2.1 z.2.2)) w := by
  have he : ContDiffAt ℝ ∞ (fun z : Box => z.2.1 • z.2.2) w := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun z : Box => vacV (z.2.1 • z.2.2)) w :=
    (vacV_contDiffAt hp).comp (f := fun z : Box => z.2.1 • z.2.2) w he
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
  have hdv : ContDiffAt ℝ ∞ (fun z : Box => dv z.2.1 z.2.2) w := by unfold dv; fun_prop
  have hdw : ContDiffAt ℝ ∞ (fun z : Box => dw z.2.1 z.2.2) w := by unfold dw; fun_prop
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [dK] <;> fun_prop
  · refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [dD] <;> fun_prop

private theorem smooth_coeff (hp : w.2.1 • w.2.2 ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (fun z : Box => bg z.1 z.2.1 z.2.2) w := by
  have he : ContDiffAt ℝ ∞ (fun z : Box => z.2.1 • z.2.2) w := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun z : Box => vacV (z.2.1 • z.2.2)) w :=
    (vacV_contDiffAt hp).comp (f := fun z : Box => z.2.1 • z.2.2) w he
  have hw : ContDiffAt ℝ ∞ (fun z : Box => vacW (z.2.1 • z.2.2)) w :=
    (vacW_contDiffAt hp).comp (f := fun z : Box => z.2.1 • z.2.2) w he
  have hs : ContDiffAt ℝ ∞ (fun z : Box => (vacA (z.2.1 • z.2.2))⁻¹) w :=
    ((vacA_contDiffAt hp).inv (vacA_pos hp).ne').comp (f := fun z : Box => z.2.1 • z.2.2) w he
  unfold bg frame
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [vacK3] <;> fun_prop
  · refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [vacDKFormula] <;> fun_prop

theorem regular (hp : w ∈ patch) : ContDiffAt ℝ ∞ remTest w := by
  have he := in_chart (r := w.2.1) (abs_le.mpr hp.2.1) hp.2.2
  have hb := smooth_coeff (w := w) he
  have hb₁ : ContDiffAt ℝ ∞ (fun z : Box => (bg z.1 z.2.1 z.2.2).1) w := hb.fst
  have hb₂ : ContDiffAt ℝ ∞ (fun z : Box => (bg z.1 z.2.1 z.2.2).2) w := hb.snd
  have hd := smooth_divided (w := w) he
  have hk : ContDiffAt ℝ ∞ (fun z : Box => dK z.1 z.2.1 z.2.2) w := hd.fst
  have hj : ContDiffAt ℝ ∞ (fun z : Box => dD z.1 z.2.1 z.2.2) w := hd.snd
  have hh : ContDiffAt ℝ ∞ (fun z : Box => h1 z.2.2) w := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [h1] <;> fun_prop
  have hg : ContDiffAt ℝ ∞ (fun z : Box => gradient z.2.2) w := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [gradient, u] <;> fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z : Box => remainder z.2.1 z.2.2) w := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i <;> simp [remainder, rot, cubic, u] <;> fun_prop
  have hn : ContDiffAt ℝ ∞ (fun z : Box => n z.1 z.2.1 z.2.2) w := by
    unfold n u quad; fun_prop
  unfold remTest
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold alpha rev drift curvature tr
    fun_prop
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    unfold beta stress tr
    fun_prop

theorem rem_zero (x : Vec 3) : remTest (0,0,x) = 0 := by
  change (alpha 0 0 x, beta 0 0 x) = _
  rw [alpha_zero, beta_zero]
  apply Prod.ext
  · funext i j
    change leadH 0 x i j = 0
    rw [lead_h, zero_mul, zero_mul]
  · funext i j
    change leadK 0 x i j = 0
    simp [lead_k]

def slice (x : Vec 3) : Set Box :=
  Set.Icc (-1) 1 ×ˢ (Set.Icc (-(1/2)) (1/2) ×ˢ {x})

theorem residual_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
    ∀ x ∈ ball, ‖(alpha t r x, beta t r x)‖ ≤ C * (|t| + |r|) := by
  have hc : ContinuousOn (fderiv ℝ remTest) patch := fun _ h =>
    ((regular h).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := patch_compact.exists_bound_of_continuousOn hc
  refine ⟨max 1 C, le_max_left _ _, fun t r ht hr x hx => ?_⟩
  have hsub : slice x ⊆ patch := by
    rintro ⟨a,b,c⟩ ⟨ha,hb,hc'⟩
    change c = x at hc'
    subst c
    exact ⟨ha,hb,hx⟩
  have hcv : Convex ℝ (slice x) := (convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_singleton _))
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (regular (hsub hp)).differentiableAt (by simp))
    (fun p hp => (hC p (hsub hp)).trans (le_max_right 1 _))
    (show (0,0,x) ∈ slice x by norm_num [slice])
    (show (t,r,x) ∈ slice x from ⟨abs_le.mp ht,abs_le.mp hr,rfl⟩)
  rw [rem_zero, sub_zero] at h
  have hd : ‖((t,r,x) : Box) - (0,0,x)‖ ≤ |t| + |r| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left hd (by positivity))

end Gromov.Physics.Obstruction
