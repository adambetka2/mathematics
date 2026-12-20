module

public import ym_mass_gap.entropy.commutator

/-! A spatial commutator tested on an arbitrary amplitude, with an explicit
penalty for moving the amplitude off the two links. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- Two spatial faces sharing a side, with distinct leading links. -/
def spatial (x : Site4 L T) (U : Config4 L T) :=
  let p := plaquetteHol4 U x 0 1
  let q := plaquetteHol4 U x 2 1
  1 - SU2.normTrace (p*q*p⁻¹*q⁻¹)

theorem spatial_range (x : Site4 L T) (U : Config4 L T) :
    0 ≤ spatial x U ∧ spatial x U ≤ 2 := by
  dsimp only [spatial]
  have h := abs_le.mp (SU2.abs_normTrace_le_one
    (plaquetteHol4 U x 0 1 * plaquetteHol4 U x 2 1 *
      (plaquetteHol4 U x 0 1)⁻¹ * (plaquetteHol4 U x 2 1)⁻¹))
  constructor <;> linarith

/-- F may depend on every link. H may be its value on the previous time
slice. For a time translate the two second moments agree by stationarity. -/
theorem spatial_form (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (x : Site4 L T) (F H : Config4 L T → ℝ) (cf : Continuous F) (ch : Continuous H)
    (he : ∀ h U, H (singleLinkMul (x,0) h U) = H U)
    (hf : ∀ h U, H (singleLinkMul (x,2) h U) = H U) :
    6 * wilsonExpect4 L T b (fun U => H U ^ 2) ≤ loss b ^ 2 *
      wilsonExpect4 L T b (fun U => spatial x U * F U ^ 2 + 2 * (H U - F U)^2) := by
  have bound : 12 * wilsonExpect4 L T b (fun U => H U ^ 2) ≤ loss b ^ 2 *
      wilsonExpect4 L T b (fun U => H U ^ 2 * spatial x U) := by
    refine weighted_loop_floor hL hT hb (x,0) (x,2) (fun U => plaquetteHol4 U x 0 1)
      (fun U => plaquetteHol4 U x 2 1) (continuous_plaquetteHol4 _ _ _)
      (continuous_plaquetteHol4 _ _ _) ?_ ?_ ?_ _ (ch.pow 2) (fun _ => sq_nonneg _)
      (fun h U => by rw [he]) (fun h U => by rw [hf])
    · intro h U
      simp [plaquetteHol4,singleLinkMul,stepSite4_ne_self hL hT,mul_assoc]
    · intro h U
      simp [plaquetteHol4,singleLinkMul]
    · intro h U
      simp [plaquetteHol4,singleLinkMul,stepSite4_ne_self hL hT,mul_assoc]
  let J := fun U => spatial x U * F U ^ 2 + 2 * (H U - F U)^2
  have cm : Continuous (spatial x) := by
    have := SU2.continuous_normTrace
    have p := continuous_plaquetteHol4 x 0 1
    have q := continuous_plaquetteHol4 x 2 1
    exact continuous_const.sub (SU2.continuous_normTrace.comp
      ((((p.mul q).mul p.inv).mul q.inv)))
  have cj : Continuous J := (cm.mul (cf.pow 2)).add (continuous_const.mul ((ch.sub cf).pow 2))
  have iw {f : Config4 L T → ℝ} (c : Continuous f) :
      Integrable (fun U => f U*wilsonWeight4 b U) (configHaar4 L T) :=
    (c.mul (continuous_wilsonAction4 b).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have comp : wilsonExpect4 L T b (fun U => H U ^ 2 * spatial x U) ≤
      2 * wilsonExpect4 L T b J := by
    unfold wilsonExpect4
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
    rw [← integral_const_mul]
    refine integral_mono (iw ((ch.pow 2).mul cm)) ((iw cj).const_mul _) fun U => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    obtain ⟨p,q⟩ := spatial_range x U
    unfold J
    linarith only [mul_nonneg p (sq_nonneg (H U-2*F U)),
      mul_le_mul_of_nonneg_right q (sq_nonneg (H U-F U))]
  change _ ≤ loss b ^ 2 * wilsonExpect4 L T b J
  linarith only [bound,mul_le_mul_of_nonneg_left comp (sq_nonneg (loss b))]

end YMMassGap.LinkRotation
