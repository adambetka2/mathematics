module

public import Gromov.Physics.Shrinking.Weak
public import Gromov.Physics.Einstein.Augmented.VacuumExample

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

open Einstein.Augmented

def frame (t : ℝ) (x : Vec 3) : SMat 3 × DK :=
  (vacK3 t x, vacDKFormula t (vacV x) (vacW x) (vacA x)⁻¹ (x 2))

def bg (t r : ℝ) (x : Vec 3) : SMat 3 × DK := frame t (r • x)

def second (t r : ℝ) (x : Vec 3) : SMat 3 := r • vacK3 t (r • x)

def L (t r : ℝ) : X →L[ℝ] Y := weak r (bg t r)

theorem in_chart {r : ℝ} (hr : |r| ≤ 1/2) {x : Vec 3} (hx : x ∈ ball) :
    r • x ∈ vacPatch3 := by
  have hh : |r*x 0| ≤ 1/2 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hr ((coord_abs_le_euclNorm x 0).trans hx) (abs_nonneg _) (by norm_num)
  change -1 < r*x 0
  linarith [(abs_le.mp hh).1]

theorem pderiv_dilate {x : Vec 3} {r : ℝ} {f : Vec 3 → ℝ}
    (hf : DifferentiableAt ℝ f (r • x)) (a : Fin 3) :
    pderiv a (fun y => f (r • y)) x = r * pderiv a f (r • x) := by
  let T : Vec 3 →L[ℝ] Vec 3 := r • ContinuousLinearMap.id ℝ _
  have hd := hf.hasFDerivAt.comp x T.hasFDerivAt
  change fderiv ℝ (f ∘ (fun y : Vec 3 => r • y)) x (eVec a) = r * fderiv ℝ f (r • x) (eVec a)
  rw [hd.fderiv]
  change fderiv ℝ f (r • x) (r • eVec a) = _
  rw [map_smul, smul_eq_mul]

theorem second_pderiv (t : ℝ) {r : ℝ} (hr : |r| ≤ 1/2) {x : Vec 3} (hx : x ∈ ball)
    (a i j : Fin 3) :
    pderiv a (fun y => second t r y i j) x = r^2 * (bg t r x).2 a i j := by
  have h := in_chart hr hx
  have hd : DifferentiableAt ℝ (fun y => vacK3 t y i j) (r • x) :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp (vacK3_contDiffAt_patch t h) i) j).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun y => vacK3 t (r • y) i j) x :=
    hd.comp x (show DifferentiableAt ℝ (fun y : Vec 3 => r • y) x by fun_prop)
  change pderiv a (fun y => r * vacK3 t (r • y) i j) x = _
  rw [pderiv_const_mul a r he, pderiv_dilate hd, pderiv_vacK3 t h, sq, mul_assoc]
  rfl

theorem frame_continuous (p : ℝ × Vec 3) (hp : p.2 ∈ vacPatch3) :
    ContinuousAt (fun w : ℝ × Vec 3 => frame w.1 w.2) p := by
  have hv : ContinuousAt (fun w : ℝ × Vec 3 => vacV w.2) p :=
    (vacV_contDiffAt hp).continuousAt.comp continuousAt_snd
  have hw : ContinuousAt (fun w : ℝ × Vec 3 => vacW w.2) p :=
    (vacW_contDiffAt hp).continuousAt.comp continuousAt_snd
  have ha : ContinuousAt (fun w : ℝ × Vec 3 => (vacA w.2)⁻¹) p :=
    ((vacA_contDiffAt hp).continuousAt.inv₀ (vacA_pos hp).ne').comp continuousAt_snd
  unfold frame
  apply ContinuousAt.prodMk
  · refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [vacK3] <;> fun_prop
  · refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun i =>
      continuousAt_pi.mpr fun j => ?_
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [vacDKFormula] <;> fun_prop

theorem bg_continuous (t : ℝ) {r : ℝ} (hr : |r| ≤ 1/2) : ContinuousOn (bg t r) ball :=
  fun x hx => ((frame_continuous (t,r • x) (in_chart hr hx)).comp (f := fun y : Vec 3 => (t,r • y))
    (show ContinuousAt (fun y : Vec 3 => (t,r • y)) x by fun_prop)).continuousWithinAt

theorem vacuum_agrees (t : ℝ) {r : ℝ} (hr : |r| ≤ 1/2) :
    Agrees (L t r) (second t r) :=
  weak_agrees (bg_continuous t hr) (fun _ _ _ _ => rfl)
    (fun _ hx => second_pderiv t hr (unitBall_subset_closedBallE_one hx))

theorem vacuum_unique (t : ℝ) {r : ℝ} (hr : |r| ≤ 1/2) :
    ∃! T, Agrees T (second t r) := by
  exact ⟨L t r, vacuum_agrees t hr, fun _ h => agrees_unique h (vacuum_agrees t hr)⟩

theorem zero_radius (t : ℝ) : L t 0 = flat := by
  simp [L, weak]

end Gromov.Physics.Shrinking
