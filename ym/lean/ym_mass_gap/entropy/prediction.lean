module

public import ym_mass_gap.entropy.commutator

/-! A color deformation can adapt to the selected link. Its cost is measured
by both the resulting commutator and its error of prediction from other links. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

theorem torque_le (p : SU2) (v : Fin 4 → ℝ) : torque p v ≤ sizeSq v := by
  have h : 0 ≤ sizeSq v := by unfold sizeSq; positivity
  have e := congrArg (fun z => z * sizeSq v) p.2
  have g := mul_nonneg (sq_nonneg (p.1 0)) h
  unfold torque sizeSq at *
  linarith only [e,g,sq_nonneg (p.1 1*v 1 + p.1 2*v 2 + p.1 3*v 3)]

theorem trade (p : SU2) (v a : Fin 4 → ℝ) {D : ℝ} (hd : 0 ≤ D) :
    sizeSq v + D*torque p a ≤ 2*sizeSq a +
      (2*D*torque p v + (2*D+2)*sizeSq (v-a)) := by
  have u : sizeSq v ≤ 2*sizeSq a + 2*sizeSq (v-a) := by
    have h : 0 ≤ sizeSq (v-a-a) := by unfold sizeSq; positivity
    simp only [sizeSq,Pi.sub_apply] at h ⊢
    linarith only [h]
  have t : torque p a ≤ 2*torque p v + 2*torque p (v-a) := by
    have h : 0 ≤ torque p (v+(v-a)) := by unfold torque; positivity
    simp only [torque,Pi.sub_apply,Pi.add_apply] at h ⊢
    linarith only [h]
  linarith only [u,mul_le_mul_of_nonneg_left t hd,
    mul_le_mul_of_nonneg_left (torque_le p (v-a)) hd]

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- Every continuous color deformation, compared with any continuous
predictor independent of one link. Component zero is ignored. -/
theorem prediction (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (x : Site4 L T) (v a : Config4 L T → Fin 4 → ℝ)
    (cv : Continuous v) (ca : Continuous a)
    (blind : ∀ h U, a (singleLinkMul (x,0) h U) = a U) :
    wilsonExpect4 L T b (fun U => sizeSq (v U)) ≤
      wilsonExpect4 L T b (fun U =>
        2*loss b*torque (plaquetteHol4 U x 0 1) (v U) +
        (2*loss b+2)*sizeSq (v U - a U)) := by
  let P := fun U : Config4 L T => plaquetteHol4 U x 0 1
  have pc (i) : Continuous (fun U => (P U).1 i) :=
    (continuous_su2_coord i).comp (continuous_plaquetteHol4 x 0 1)
  have pe (h U) : P (singleLinkMul (x,0) h U) = h*P U := by
    simp [P,plaquetteHol4,singleLinkMul,stepSite4_ne_self hL hT,mul_assoc]
  have tq {u : Config4 L T → Fin 4 → ℝ} (cu : Continuous u) :
      Continuous (fun U => torque (P U) (u U)) := by
    have m (i j) := (((pc i).mul ((continuous_apply j).comp cu)).sub
      ((pc j).mul ((continuous_apply i).comp cu))).pow 2
    exact ((m 1 2).add (m 2 3)).add (m 3 1)
  have sz {u : Config4 L T → Fin 4 → ℝ} (cu : Continuous u) :
      Continuous (fun U => sizeSq (u U)) := by
    have m (i) := ((continuous_apply i).comp cu).pow 2
    exact ((m 1).add (m 2)).add (m 3)
  have bound := average hL hT hb (x,0) (tq ca) (G := fun U => 2*sizeSq (a U))
    (by intro; unfold torque; positivity)
    (by intro i U s; simp only [blind,pe]; exact torque_quad _ _ _ _)
    (by intro U; simp only [blind,pe,torque_sum])
  let cost := fun U => 2*loss b*torque (P U) (v U) + (2*loss b+2)*sizeSq (v U-a U)
  have cc : Continuous cost := (continuous_const.mul (tq cv)).add
    (continuous_const.mul (sz (cv.sub ca)))
  let w := fun U : Config4 L T => wilsonWeight4 b U
  have iw {f : Config4 L T → ℝ} (c : Continuous f) :
      Integrable (fun U => f U*w U) (configHaar4 L T) :=
    (c.mul (continuous_wilsonAction4 b).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ine : (∫ U, sizeSq (v U)*w U + loss b*(torque (P U) (a U)*w U) ∂configHaar4 L T) ≤
      ∫ U, 2*sizeSq (a U)*w U + cost U*w U ∂configHaar4 L T := by
    refine integral_mono ((iw (sz cv)).add ((iw (tq ca)).const_mul _))
      ((iw (continuous_const.mul (sz ca))).add (iw cc)) fun U => ?_
    have h := mul_le_mul_of_nonneg_right (trade (P U) (v U) (a U)
      (D := loss b) (by unfold loss; positivity)) (show 0 ≤ w U from (exp_pos _).le)
    unfold cost
    linarith only [h]
  have j : Integrable (fun U => 2*sizeSq (a U)*w U) (configHaar4 L T) :=
    iw (continuous_const.mul (sz ca))
  rw [integral_add (iw (sz cv)) ((iw (tq ca)).const_mul _),integral_const_mul,
    integral_add j (iw cc)] at ine
  have z := mul_le_mul_of_nonneg_left ine (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  change wilsonExpect4 L T b _ ≤ wilsonExpect4 L T b cost
  unfold wilsonExpect4 at bound ⊢
  unfold w at z
  linarith only [z,bound]

end YMMassGap.LinkRotation
