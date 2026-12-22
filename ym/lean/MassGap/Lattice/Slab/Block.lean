module

public import MassGap.Lattice.Slab.Step

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

def evenSite (z : SiteZ4) : SiteZ4 := (z.1,z.2.1,z.2.2.1,2*z.2.2.2)

def decimate (U : ConfigZ4) : ConfigZ4 :=
  fun e => if e.2.val < 3 then U (evenSite e.1,e.2)
           else U (evenSite e.1,3) * U (stepSiteZ4 (evenSite e.1) 3,3)

theorem measurable_decimate : Measurable decimate := by
  apply Measurable.of_eval
  intro e
  unfold decimate
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).mul (measurable_pi_apply _)

theorem gauge_block (g : SiteZ4 → SU2) (U : ConfigZ4) :
    decimate (gaugeTransformZ4 g U) = gaugeTransformZ4 (g ∘ evenSite) (decimate U) := by
  funext ⟨⟨x,y,z,t⟩,i⟩
  fin_cases i <;> norm_num [decimate, gaugeTransformZ4, evenSite, stepSiteZ4]
  rw [show 2*(t+1) = 2*t+1+1 by ring]
  group

theorem reflection_block (U : ConfigZ4) :
    decimate (thetaSiteZ4 U) = thetaSiteZ4 (decimate U) := by
  funext ⟨⟨x,y,z,t⟩,i⟩
  fin_cases i <;> norm_num [decimate, thetaSiteZ4, evenSite, stepSiteZ4, mul_inv_rev]
  ring_nf

theorem translate_block (k : ℤ) (U : ConfigZ4) :
    decimate (timeShiftZ4 (2*k) U) = timeShiftZ4 k (decimate U) := by
  funext ⟨⟨x,y,z,t⟩,i⟩
  fin_cases i <;> norm_num [decimate, timeShiftZ4, evenSite, stepSiteZ4, mul_add]
  ring_nf

theorem spatial_block (U : ConfigZ4) :
    spatialPlaqObs (decimate U) = spatialPlaqObs U := by
  norm_num [decimate, spatialPlaqObs, originZ4, plaquetteHolZ4, evenSite, stepSiteZ4]

lemma block_dep {R : ℕ} (U V : ConfigZ4)
    (h : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ 2*R+1 → U e = V e) (l : LinkZ4)
    (hl : siteZ4Norm l.1 ≤ R) : decimate U l = decimate V l := by
  rcases l with ⟨⟨x,y,z,t⟩,i⟩
  simp only [siteZ4Norm_le_iff] at hl
  unfold decimate
  split_ifs
  · apply h; simp only [evenSite,siteZ4Norm_le_iff]; omega
  · congr 1
    · apply h; simp only [evenSite,siteZ4Norm_le_iff]; omega
    · apply h; simp only [evenSite,stepSiteZ4,siteZ4Norm_le_iff]; omega

theorem local_block {F : ConfigZ4 → ℝ} (hf : IsLocalObs4 F) :
    IsLocalObs4 (F ∘ decimate) := by
  obtain ⟨R,M,hm,hM,hd⟩ := hf
  exact ⟨2*R+1,M,hm.comp measurable_decimate,fun U => hM _,fun U V h => hd _ _ (block_dep U V h)⟩

def lift : PosLocalGaugeObs4 →ₗ[ℝ] PosLocalGaugeObs4 where
  toFun F := ⟨F.1 ∘ decimate,local_block F.2.1,fun U V h => F.2.2.1 _ _ (by
    rintro ⟨⟨x,y,z,t⟩,i⟩ ht
    dsimp only at ht
    unfold decimate
    split_ifs
    · exact h _ (by simp only [evenSite]; omega)
    · congr 1
      · exact h _ (by simp only [evenSite]; omega)
      · exact h _ (by simp only [evenSite, stepSiteZ4]; omega)),
    fun g U => by simp only [Function.comp_apply, gauge_block, F.2.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_translate (k : ℕ) (F : PosLocalGaugeObs4) :
    lift (posLocalGaugeShift4^[k] F) = posLocalGaugeShift4^[2*k] (lift F) := by
  apply Subtype.ext
  change (posLocalGaugeShift4^[k] F).1 ∘ decimate = _
  rw [posLocalGaugeShift4_iterate, posLocalGaugeShift4_iterate]
  funext U
  change F.1 _ = F.1 (decimate (timeShiftZ4 ((2*k : ℕ) : ℤ) U))
  rw [Nat.cast_mul, Nat.cast_ofNat, translate_block]

theorem lift_plaquette : lift spatialPlaqPosObs = spatialPlaqPosObs :=
  Subtype.ext (funext spatial_block)

def blocked (F : ConfigZ4 → ℝ) (b : ℝ) := mean (F ∘ decimate) b

theorem blocked_limit {b : ℝ} (hb : Window b) {F : ConfigZ4 → ℝ} (hf : IsLocalObs4 F) :
    Tendsto (fun N => wilsonPeriodicBoxExpect N b (F ∘ decimate)) atTop (𝓝 (blocked F b)) := by
  rw [blocked, mean_eq _ hb]
  exact (wilson4D_infinite_volume_exists hb (local_block hf)).1

theorem blocked_signal (b : ℝ) (n : ℕ) :
    (blocked (fun U => spatialPlaqObs U * spatialPlaqObs (timeShiftZ4 (n : ℤ) U)) b -
      blocked spatialPlaqObs b ^ 2) / covariance b 0 = signal b (2*n) := by
  have eq : spatialPlaqObs ∘ decimate = spatialPlaqObs := funext spatial_block
  have pair : (fun U => spatialPlaqObs U * spatialPlaqObs (timeShiftZ4 (n : ℤ) U)) ∘ decimate =
      (fun U => spatialPlaqObs U * spatialPlaqObs (timeShiftZ4 ((2*n : ℕ) : ℤ) U)) := by
    funext U
    simp only [Function.comp_apply, spatial_block, Nat.cast_mul, Nat.cast_ofNat,
      ← translate_block]
  unfold blocked signal
  rw [eq, pair]
  rfl

end YMMassGap.Slab
end
