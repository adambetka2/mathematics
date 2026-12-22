module

public import MassGap.Lattice.Wilson4D

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology

namespace YMMassGap.Excitation

lemma osEmbed_center_orth_vac (S : DiscreteOSSystem) (F : S.Obs) :
    inner ℝ (osEmbed S (osCenter S F)) (osVac S) = 0 := by
  unfold osVac osCenter
  rw [osEmbed_inner]
  have hsub := psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left
    F (S.osForm F S.vac • S.vac) S.vac
  rw [hsub, S.osForm_smul_left, S.osForm_vac]
  ring

lemma osEmbed_center_one_step_eq (S : DiscreteOSSystem) (F : S.Obs) :
    inner ℝ (osEmbed S (osCenter S F)) (osTransfer S (osEmbed S (osCenter S F))) =
      OSConnectedTwoPoint S F F 1 := by
  unfold osCenter OSConnectedTwoPoint
  rw [osTransfer_embed, osEmbed_inner, Function.iterate_one, map_sub, map_smul, S.shift_vac]
  have h1 := psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left
    F (S.osForm F S.vac • S.vac) (S.shift F - S.osForm F S.vac • S.vac)
  have h2 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    F (S.shift F) (S.osForm F S.vac • S.vac)
  have h3 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    (S.osForm F S.vac • S.vac) (S.shift F) (S.osForm F S.vac • S.vac)
  rw [h1, h2, h3, S.osForm_smul_left, S.osForm_smul_left,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    ← S.shift_symm S.vac F, S.shift_vac, S.osForm_vac, S.osForm_symm S.vac F]
  ring

def originZ4 : SiteZ4 := (0, 0, 0, 0)

def timeOneOriginZ4 : SiteZ4 := (0, 0, 0, 1)

def spatialPlaqObs (U : ConfigZ4) : ℝ :=
  SU2.normTrace (plaquetteHolZ4 U originZ4 0 1)

def spatialPlaqObsShift1 (U : ConfigZ4) : ℝ :=
  spatialPlaqObs (timeShiftZ4 1 U)

lemma plaquetteHolZ4_gaugeTransformZ4 (g : SiteZ4 → SU2) (U : ConfigZ4) (z : SiteZ4)
    (μ ν : Fin 4) :
    plaquetteHolZ4 (gaugeTransformZ4 g U) z μ ν =
      g z * plaquetteHolZ4 U z μ ν * (g z)⁻¹ := by
  have hcomm : stepSiteZ4 (stepSiteZ4 z μ) ν = stepSiteZ4 (stepSiteZ4 z ν) μ := by
    fin_cases μ <;> fin_cases ν <;> simp [stepSiteZ4]
  simp only [plaquetteHolZ4, gaugeTransformZ4, hcomm]
  group

lemma spatialPlaqObs_gauge_invariant (g : SiteZ4 → SU2) (U : ConfigZ4) :
    spatialPlaqObs (gaugeTransformZ4 g U) = spatialPlaqObs U := by
  unfold spatialPlaqObs
  rw [plaquetteHolZ4_gaugeTransformZ4, SU2.normTrace_conj]

lemma spatialPlaqObs_thetaSiteZ4 (U : ConfigZ4) :
    spatialPlaqObs (thetaSiteZ4 U) = spatialPlaqObs U := by
  unfold spatialPlaqObs plaquetteHolZ4 originZ4 thetaSiteZ4
  simp [stepSiteZ4]

lemma spatialPlaqObsShift1_eq (U : ConfigZ4) :
    spatialPlaqObsShift1 U = SU2.normTrace (plaquetteHolZ4 U timeOneOriginZ4 0 1) := by
  unfold spatialPlaqObsShift1 spatialPlaqObs plaquetteHolZ4 originZ4 timeOneOriginZ4 timeShiftZ4
  simp [stepSiteZ4]

lemma spatialPlaqObs_abs_le_one (U : ConfigZ4) : |spatialPlaqObs U| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma spatialPlaqObsShift1_abs_le_one (U : ConfigZ4) : |spatialPlaqObsShift1 U| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma measurable_plaquetteHolZ4 (z : SiteZ4) (μ ν : Fin 4) :
    Measurable (fun U : ConfigZ4 => plaquetteHolZ4 U z μ ν) := by
  unfold plaquetteHolZ4
  have hinv : Measurable (fun g : SU2 => g⁻¹) := (continuous_inv (G := SU2)).measurable
  have hm : ∀ e : LinkZ4, Measurable (fun U : ConfigZ4 => U e) := fun e => measurable_pi_apply e
  exact (((hm _).mul (hm _)).mul (hinv.comp (hm _))).mul (hinv.comp (hm _))

lemma spatialPlaqObs_measurable : Measurable spatialPlaqObs :=
  SU2.continuous_normTrace.measurable.comp (measurable_plaquetteHolZ4 originZ4 0 1)

lemma spatialPlaqObsShift1_measurable : Measurable spatialPlaqObsShift1 :=
  spatialPlaqObs_measurable.comp (measurable_timeShiftZ4 1)

lemma spatialPlaqObs_dep_radius_one (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ 1 → U e = V e) :
    spatialPlaqObs U = spatialPlaqObs V := by
  unfold spatialPlaqObs plaquetteHolZ4 originZ4
  have h1 : U ((0, 0, 0, 0), (0 : Fin 4)) = V ((0, 0, 0, 0), 0) :=
    hUV _ (by simp [siteZ4Norm])
  have h2 : U (stepSiteZ4 (0, 0, 0, 0) 0, (1 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 0) 0, 1) :=
    hUV _ (by simp [stepSiteZ4, siteZ4Norm])
  have h3 : U (stepSiteZ4 (0, 0, 0, 0) 1, (0 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 0) 1, 0) :=
    hUV _ (by simp [stepSiteZ4, siteZ4Norm])
  have h4 : U ((0, 0, 0, 0), (1 : Fin 4)) = V ((0, 0, 0, 0), 1) :=
    hUV _ (by simp [siteZ4Norm])
  rw [h1, h2, h3, h4]

lemma spatialPlaqObsShift1_dep_radius_one (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ 1 → U e = V e) :
    spatialPlaqObsShift1 U = spatialPlaqObsShift1 V := by
  rw [spatialPlaqObsShift1_eq, spatialPlaqObsShift1_eq]
  unfold plaquetteHolZ4 timeOneOriginZ4
  have h1 : U ((0, 0, 0, 1), (0 : Fin 4)) = V ((0, 0, 0, 1), 0) :=
    hUV _ (by simp [siteZ4Norm])
  have h2 : U (stepSiteZ4 (0, 0, 0, 1) 0, (1 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 1) 0, 1) :=
    hUV _ (by simp [stepSiteZ4, siteZ4Norm])
  have h3 : U (stepSiteZ4 (0, 0, 0, 1) 1, (0 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 1) 1, 0) :=
    hUV _ (by simp [stepSiteZ4, siteZ4Norm])
  have h4 : U ((0, 0, 0, 1), (1 : Fin 4)) = V ((0, 0, 0, 1), 1) :=
    hUV _ (by simp [siteZ4Norm])
  rw [h1, h2, h3, h4]

lemma spatialPlaqObs_isLocalObs4 : IsLocalObs4 spatialPlaqObs :=
  ⟨1, 1, spatialPlaqObs_measurable, spatialPlaqObs_abs_le_one, spatialPlaqObs_dep_radius_one⟩

lemma spatialPlaqObsShift1_isLocalObs4 : IsLocalObs4 spatialPlaqObsShift1 :=
  ⟨1, 1, spatialPlaqObsShift1_measurable, spatialPlaqObsShift1_abs_le_one,
    spatialPlaqObsShift1_dep_radius_one⟩

lemma spatialPlaqObs_pos_time (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) :
    spatialPlaqObs U = spatialPlaqObs V := by
  unfold spatialPlaqObs plaquetteHolZ4 originZ4
  have h1 : U ((0, 0, 0, 0), (0 : Fin 4)) = V ((0, 0, 0, 0), 0) := hUV _ le_rfl
  have h2 : U (stepSiteZ4 (0, 0, 0, 0) 0, (1 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 0) 0, 1) :=
    hUV _ (by simp [stepSiteZ4])
  have h3 : U (stepSiteZ4 (0, 0, 0, 0) 1, (0 : Fin 4)) = V (stepSiteZ4 (0, 0, 0, 0) 1, 0) :=
    hUV _ (by simp [stepSiteZ4])
  have h4 : U ((0, 0, 0, 0), (1 : Fin 4)) = V ((0, 0, 0, 0), 1) := hUV _ le_rfl
  rw [h1, h2, h3, h4]

def spatialPlaqPosObs : PosLocalGaugeObs4 :=
  ⟨spatialPlaqObs, spatialPlaqObs_isLocalObs4, spatialPlaqObs_pos_time,
    spatialPlaqObs_gauge_invariant⟩

@[simp]
lemma spatialPlaqPosObs_val : spatialPlaqPosObs.1 = spatialPlaqObs := rfl

def centeredPlaqObs (β : ℝ) (hβ : 0 < β ∧ β < 1 / 72) : PosLocalGaugeObs4 :=
  osCenter (wilson4DInfiniteOS β hβ) spatialPlaqPosObs

def plaqExcitedVec (β : ℝ) (hβ : 0 < β ∧ β < 1 / 72) :
    OSHilbert (wilson4DInfiniteOS β hβ) :=
  osEmbed (wilson4DInfiniteOS β hβ) (centeredPlaqObs β hβ)

lemma osForm_spatialPlaqPosObs_vac {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs posLocalGaugeVac4 =
      wilson4DInfExpect β hβ spatialPlaqObs := by
  change wilson4DInfExpect β hβ
      (fun U => spatialPlaqObs (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) = _
  have hfun : (fun U => spatialPlaqObs (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
      spatialPlaqObs := by
    funext U
    rw [spatialPlaqObs_thetaSiteZ4]
    simp [posLocalGaugeVac4]
  rw [hfun]

lemma centeredPlaqObs_eq {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    centeredPlaqObs β hβ =
      spatialPlaqPosObs - wilson4DInfExpect β hβ spatialPlaqObs • posLocalGaugeVac4 := by
  unfold centeredPlaqObs osCenter
  change spatialPlaqPosObs -
      ((wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs posLocalGaugeVac4) • posLocalGaugeVac4 = _
  rw [osForm_spatialPlaqPosObs_vac hβ]

theorem plaqExcitedVec_orth_vac {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    inner ℝ (plaqExcitedVec β hβ) (osVac (wilson4DInfiniteOS β hβ)) = 0 :=
  osEmbed_center_orth_vac (wilson4DInfiniteOS β hβ) spatialPlaqPosObs

theorem plaqExcitedVec_norm_sq_eq {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    ‖plaqExcitedVec β hβ‖ ^ 2 =
      wilson4DInfExpect β hβ (fun U => spatialPlaqObs U ^ 2) -
        (wilson4DInfExpect β hβ spatialPlaqObs) ^ 2 := by
  unfold plaqExcitedVec centeredPlaqObs
  rw [osEmbed_norm_sq, (wilson4DInfiniteOS β hβ).osForm_center_self spatialPlaqPosObs]
  have hvac : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs (wilson4DInfiniteOS β hβ).vac =
      wilson4DInfExpect β hβ spatialPlaqObs := osForm_spatialPlaqPosObs_vac hβ
  have hsq : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs spatialPlaqPosObs =
      wilson4DInfExpect β hβ (fun U => spatialPlaqObs U ^ 2) := by
    change wilson4DInfExpect β hβ (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObs U) = _
    congr 1; funext U
    rw [spatialPlaqObs_thetaSiteZ4, sq]
  rw [hvac, hsq]

theorem plaqExcitedVec_one_step_eq {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    inner ℝ (plaqExcitedVec β hβ)
        (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) =
      wilson4DInfExpect β hβ (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) -
        (wilson4DInfExpect β hβ spatialPlaqObs) ^ 2 := by
  rw [plaqExcitedVec, centeredPlaqObs,
    osEmbed_center_one_step_eq (wilson4DInfiniteOS β hβ) spatialPlaqPosObs]
  unfold OSConnectedTwoPoint
  have hprod : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs
      ((wilson4DInfiniteOS β hβ).shift^[1] spatialPlaqPosObs) =
      wilson4DInfExpect β hβ (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) := by
    rw [Function.iterate_one]
    change wilson4DInfExpect β hβ
      (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObsShift1 U) = _
    have hfun : (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObsShift1 U) =
        fun U => spatialPlaqObs U * spatialPlaqObsShift1 U := by
      funext U; rw [spatialPlaqObs_thetaSiteZ4]
    rw [hfun]
  have hvacR : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs (wilson4DInfiniteOS β hβ).vac =
      wilson4DInfExpect β hβ spatialPlaqObs := osForm_spatialPlaqPosObs_vac hβ
  have hvacL : (wilson4DInfiniteOS β hβ).osForm (wilson4DInfiniteOS β hβ).vac spatialPlaqPosObs =
      wilson4DInfExpect β hβ spatialPlaqObs :=
    ((wilson4DInfiniteOS β hβ).osForm_symm _ _).trans hvacR
  rw [hprod, hvacR, hvacL, sq]

def cubeLinkEmb {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : CubeLink K₁ ↪ CubeLink K₂ where
  toFun e := (z4ToCube K₂ (cubeToZ4 K₁ e.1) ((siteZ4Norm_cubeToZ4_le K₁ e.1).trans hK), e.2)
  inj' e₁ e₂ h := by
    have h1 : z4ToCube K₂ (cubeToZ4 K₁ e₁.1) ((siteZ4Norm_cubeToZ4_le K₁ e₁.1).trans hK) =
        z4ToCube K₂ (cubeToZ4 K₁ e₂.1) ((siteZ4Norm_cubeToZ4_le K₁ e₂.1).trans hK) :=
      congrArg Prod.fst h
    have h2 : e₁.2 = e₂.2 := by simpa using congrArg Prod.snd h
    have hz : cubeToZ4 K₁ e₁.1 = cubeToZ4 K₁ e₂.1 := by
      have hc1 := cubeToZ4_z4ToCube K₂ (cubeToZ4 K₁ e₁.1) ((siteZ4Norm_cubeToZ4_le K₁ e₁.1).trans hK)
      have hc2 := cubeToZ4_z4ToCube K₂ (cubeToZ4 K₁ e₂.1) ((siteZ4Norm_cubeToZ4_le K₁ e₂.1).trans hK)
      rw [← hc1, ← hc2, h1]
    exact Prod.ext (cubeToZ4_injective K₁ hz) h2

lemma wilsonCubeAction_zero (K : ℕ) (W : CubeLink K → SU2) :
    wilsonCubeAction K 0 W = 0 := by
  unfold wilsonCubeAction
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun p _ => ?_
  split_ifs <;> simp

lemma wilsonCubeExpect_zero_eq_integral (K : ℕ) (F : ConfigZ4 → ℝ) :
    wilsonCubeExpect K 0 F = ∫ W : CubeLink K → SU2, F (extendCubeConfig K W) ∂piHaar (CubeLink K) := by
  unfold wilsonCubeExpect gibbsExpect gibbsPartition gibbsWeight
  simp [wilsonCubeAction_zero, integral_const]

lemma wilsonCubeExpect_zero_eq_of_le {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {F : ConfigZ4 → ℝ} (hFm : Measurable F) {M : ℝ} (hFb : ∀ U, |F U| ≤ M)
    (hFd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ K₁ → U e = V e) → F U = F V) :
    wilsonCubeExpect K₂ 0 F = wilsonCubeExpect K₁ 0 F := by
  rw [wilsonCubeExpect_zero_eq_integral, wilsonCubeExpect_zero_eq_integral]
  have hcomp : ∀ W : CubeLink K₂ → SU2,
      F (extendCubeConfig K₂ W) =
        F (extendCubeConfig K₁ (fun e => W (cubeLinkEmb hK e))) := fun W => by
    refine hFd _ _ fun e he => ?_
    have he2 : siteZ4Norm e.1 ≤ K₂ := he.trans hK
    simp only [extendCubeConfig, he, he2, ↓reduceDIte]
    change W (z4ToCube K₂ e.1 he2, e.2) =
      W (z4ToCube K₂ (cubeToZ4 K₁ (z4ToCube K₁ e.1 he)) _, e.2)
    congr 1
    apply Prod.ext
    · simp only [cubeToZ4_z4ToCube K₁ e.1 he]
    · rfl
  simp_rw [hcomp]
  exact integral_piHaar_comp_emb (cubeLinkEmb hK)
    (hFm.comp (measurable_extendCubeConfig K₁)) ⟨M, fun W => hFb _⟩

lemma wilsonPeriodicBoxExpect_zero_eq_cube (N K : ℕ) (hKN : K ≤ N)
    {F : ConfigZ4 → ℝ} (hFm : Measurable F) {M : ℝ} (hFb : ∀ U, |F U| ≤ M)
    (hFd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ K → U e = V e) → F U = F V) :
    wilsonPeriodicBoxExpect N 0 F = wilsonCubeExpect K 0 F := by
  let L : ℕ := 2 * N + 3
  let T : ℕ := 2 * (N + 2)
  have : NeZero L := ⟨by dsimp only [L]; omega⟩
  have : NeZero T := ⟨by dsimp only [T]; omega⟩
  have hKL : 2 * K + 1 ≤ L := by dsimp only [L]; omega
  have hKT : 2 * K + 1 ≤ T := by dsimp only [T]; omega
  have hact0 : ∀ U : Config4 L T, wilsonAction4 (0 : ℝ) U = 0 := fun U => by
    simp [wilsonAction4]
  change wilsonExpect4 L T 0 (fun U => F (pullbackConfig (projPeriodic L T) U)) = _
  rw [wilsonExpect4_eq_gibbsExpect, wilsonCubeExpect_zero_eq_integral]
  unfold gibbsExpect gibbsPartition gibbsWeight
  simp only [hact0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, inv_one,
    one_mul]
  let ι : CubeLink K ↪ Link4 L T :=
    ⟨fun e => (projPeriodic L T (cubeToZ4 K e.1), e.2), fun e₁ e₂ h => by
      have h1 : projPeriodic L T (cubeToZ4 K e₁.1) = projPeriodic L T (cubeToZ4 K e₂.1) :=
        congrArg Prod.fst h
      have h2 : e₁.2 = e₂.2 := by simpa using congrArg Prod.snd h
      have hz₁ := (siteZ4Norm_le_iff (cubeToZ4 K e₁.1) K).mp (siteZ4Norm_cubeToZ4_le K e₁.1)
      have hz₂ := (siteZ4Norm_le_iff (cubeToZ4 K e₂.1) K).mp (siteZ4Norm_cubeToZ4_le K e₂.1)
      simp only [projPeriodic, Prod.mk.injEq] at h1
      have heq : cubeToZ4 K e₁.1 = cubeToZ4 K e₂.1 :=
        Prod.ext (intModFin_inj_on_ball hKL hz₁.1 hz₂.1 h1.1)
          (Prod.ext (intModFin_inj_on_ball hKL hz₁.2.1 hz₂.2.1 h1.2.1)
            (Prod.ext (intModFin_inj_on_ball hKL hz₁.2.2.1 hz₂.2.2.1 h1.2.2.1)
              (intModFin_inj_on_ball hKT hz₁.2.2.2 hz₂.2.2.2 h1.2.2.2)))
      exact Prod.ext (cubeToZ4_injective K heq) h2⟩
  have hcomp : ∀ U : Config4 L T,
      F (pullbackConfig (projPeriodic L T) U) =
        F (extendCubeConfig K (fun e => U (ι e))) := fun U => by
    refine hFd _ _ fun e he => ?_
    simp only [pullbackConfig, extendCubeConfig, he, ↓reduceDIte]
    change U (projPeriodic L T e.1, e.2) =
      U (projPeriodic L T (cubeToZ4 K (z4ToCube K e.1 he)), e.2)
    rw [cubeToZ4_z4ToCube K e.1 he]
  simp_rw [hcomp]
  exact integral_piHaar_comp_emb ι (hFm.comp (measurable_extendCubeConfig K)) ⟨M, fun W => hFb _⟩

lemma wilsonOpenBoxExpect_zero_eq_cube (N K : ℕ) (hKN : K ≤ N)
    {F : ConfigZ4 → ℝ} (hFm : Measurable F) {M : ℝ} (hFb : ∀ U, |F U| ≤ M)
    (hFd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ K → U e = V e) → F U = F V) :
    wilsonOpenBoxExpect N 0 F = wilsonCubeExpect K 0 F := by
  let L : ℕ := 2 * N + 3
  let M_t : ℕ := N + 2
  have : NeZero L := ⟨by dsimp only [L]; omega⟩
  have : NeZero (2 * M_t) := ⟨by dsimp only [M_t]; omega⟩
  have hKL : 2 * K + 1 ≤ L := by dsimp only [L]; omega
  have hKM : K + 1 ≤ M_t := by dsimp only [M_t]; omega
  have hact0 : ∀ U : Config4 L (2 * M_t), wilsonOpenAction4 (0 : ℝ) U = 0 := fun U => by
    unfold wilsonOpenAction4
    simp
  change wilsonOpenExpect4 L M_t 0 (fun U => F (pullbackConfig (projShifted L M_t) U)) = _
  rw [wilsonOpenExpect4_eq_gibbsExpect, wilsonCubeExpect_zero_eq_integral]
  unfold gibbsExpect gibbsPartition gibbsWeight
  simp only [hact0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, inv_one,
    one_mul]
  let ι : CubeLink K ↪ Link4 L (2 * M_t) :=
    ⟨fun e => (projShifted L M_t (cubeToZ4 K e.1), e.2), fun e₁ e₂ h => by
      have h1 : projShifted L M_t (cubeToZ4 K e₁.1) = projShifted L M_t (cubeToZ4 K e₂.1) :=
        congrArg Prod.fst h
      have h2 : e₁.2 = e₂.2 := by simpa using congrArg Prod.snd h
      have hz₁ := (siteZ4Norm_le_iff (cubeToZ4 K e₁.1) K).mp (siteZ4Norm_cubeToZ4_le K e₁.1)
      have hz₂ := (siteZ4Norm_le_iff (cubeToZ4 K e₂.1) K).mp (siteZ4Norm_cubeToZ4_le K e₂.1)
      simp only [projShifted, Prod.mk.injEq] at h1
      have heq : cubeToZ4 K e₁.1 = cubeToZ4 K e₂.1 :=
        Prod.ext (intModFin_inj_on_ball hKL hz₁.1 hz₂.1 h1.1)
          (Prod.ext (intModFin_inj_on_ball hKL hz₁.2.1 hz₂.2.1 h1.2.1)
            (Prod.ext (intModFin_inj_on_ball hKL hz₁.2.2.1 hz₂.2.2.1 h1.2.2.1)
              (intModFin_shift_inj_on_ball hKM hz₁.2.2.2 hz₂.2.2.2 h1.2.2.2)))
      exact Prod.ext (cubeToZ4_injective K heq) h2⟩
  have hcomp : ∀ U : Config4 L (2 * M_t),
      F (pullbackConfig (projShifted L M_t) U) =
        F (extendCubeConfig K (fun e => U (ι e))) := fun U => by
    refine hFd _ _ fun e he => ?_
    simp only [pullbackConfig, extendCubeConfig, he, ↓reduceDIte]
    change U (projShifted L M_t e.1, e.2) =
      U (projShifted L M_t (cubeToZ4 K (z4ToCube K e.1 he)), e.2)
    rw [cubeToZ4_z4ToCube K e.1 he]
  simp_rw [hcomp]
  exact integral_piHaar_comp_emb ι (hFm.comp (measurable_extendCubeConfig K)) ⟨M, fun W => hFb _⟩

def wilson4DZeroExpect (F : ConfigZ4 → ℝ) : ℝ := by
  classical
  exact if hF : IsLocalObs4 F then wilsonCubeExpect (Classical.choose hF) 0 F else 0

lemma wilson4DZeroExpect_eq_cube {F : ConfigZ4 → ℝ} {K : ℕ}
    (hFm : Measurable F) {M : ℝ} (hFb : ∀ U, |F U| ≤ M)
    (hFd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ K → U e = V e) → F U = F V) :
    wilson4DZeroExpect F = wilsonCubeExpect K 0 F := by
  classical
  have hF : IsLocalObs4 F := ⟨K, M, hFm, hFb, hFd⟩
  unfold wilson4DZeroExpect
  simp only [hF, ↓reduceDIte]
  set R₀ := Classical.choose hF
  rcases Classical.choose_spec hF with ⟨M₀, hFm₀, hFb₀, hFd₀⟩
  have h1 := wilsonCubeExpect_zero_eq_of_le (le_max_left R₀ K) hFm₀ hFb₀ hFd₀
  have h2 := wilsonCubeExpect_zero_eq_of_le (le_max_right R₀ K) hFm hFb hFd
  linarith

lemma wilson4DZeroExpect_eq_periodic {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    ∀ᶠ N in atTop, wilsonPeriodicBoxExpect N 0 F = wilson4DZeroExpect F := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  filter_upwards [eventually_ge_atTop R] with N hN
  rw [wilsonPeriodicBoxExpect_zero_eq_cube N R hN hFm hFb hFd,
    wilson4DZeroExpect_eq_cube hFm hFb hFd]

lemma wilson4DZeroExpect_eq_open {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    ∀ᶠ N in atTop, wilsonOpenBoxExpect N 0 F = wilson4DZeroExpect F := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  filter_upwards [eventually_ge_atTop R] with N hN
  rw [wilsonOpenBoxExpect_zero_eq_cube N R hN hFm hFb hFd,
    wilson4DZeroExpect_eq_cube hFm hFb hFd]

lemma wilson4DZeroExpect_const (c : ℝ) : wilson4DZeroExpect (fun _ => c) = c := by
  rw [wilson4DZeroExpect_eq_cube (K := 0) measurable_const (M := |c|) (fun _ => le_rfl)
    (fun _ _ _ => rfl), wilsonCubeExpect_zero_eq_integral]
  simp [integral_const]

lemma wilson4DZeroExpect_add {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    wilson4DZeroExpect (fun U => F U + G U) = wilson4DZeroExpect F + wilson4DZeroExpect G := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  let R := max RF RG
  have hFd' : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V :=
    fun U V h => hFd U V fun e he => h e (he.trans (le_max_left _ _))
  have hGd' : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → G U = G V :=
    fun U V h => hGd U V fun e he => h e (he.trans (le_max_right _ _))
  have hFGm : Measurable (fun U => F U + G U) := hFm.add hGm
  have hFGd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U + G U = F V + G V :=
    fun U V h => by rw [hFd' U V h, hGd' U V h]
  have hFGb : ∀ U, |F U + G U| ≤ MF + MG := fun U => (abs_add_le _ _).trans (add_le_add (hFb U) (hGb U))
  rw [wilson4DZeroExpect_eq_cube hFGm hFGb hFGd,
    wilson4DZeroExpect_eq_cube hFm hFb hFd', wilson4DZeroExpect_eq_cube hGm hGb hGd',
    wilsonCubeExpect_zero_eq_integral, wilsonCubeExpect_zero_eq_integral,
    wilsonCubeExpect_zero_eq_integral]
  refine integral_add ?_ ?_
  · exact Integrable.of_bound (hFm.comp (measurable_extendCubeConfig R)).aestronglyMeasurable
      (max MF 0) (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs]; exact (hFb _).trans (le_max_left _ _))
  · exact Integrable.of_bound (hGm.comp (measurable_extendCubeConfig R)).aestronglyMeasurable
      (max MG 0) (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs]; exact (hGb _).trans (le_max_left _ _))

lemma wilson4DZeroExpect_const_mul (c : ℝ) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DZeroExpect (fun U => c * F U) = c * wilson4DZeroExpect F := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  have hcm : Measurable (fun U => c * F U) := measurable_const.mul hFm
  have hcb : ∀ U, |c * F U| ≤ |c| * max M 0 := fun U => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hFb U).trans (le_max_left _ _)) (abs_nonneg _)
  rw [wilson4DZeroExpect_eq_cube hcm hcb (fun U V h => by rw [hFd U V h]),
    wilson4DZeroExpect_eq_cube hFm hFb hFd,
    wilsonCubeExpect_zero_eq_integral, wilsonCubeExpect_zero_eq_integral]
  exact integral_const_mul c _

lemma abs_wilson4DZeroExpect_le {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) {M : ℝ}
    (hFb : ∀ U, |F U| ≤ M) : |wilson4DZeroExpect F| ≤ M := by
  rcases hF with ⟨R, _, hFm, _, hFd⟩
  rw [wilson4DZeroExpect_eq_cube hFm hFb hFd, wilsonCubeExpect_zero_eq_integral]
  calc
    |∫ W, F (extendCubeConfig R W) ∂piHaar (CubeLink R)|
        ≤ ∫ W, |F (extendCubeConfig R W)| ∂piHaar (CubeLink R) := abs_integral_le_integral_abs
    _ ≤ ∫ _W, M ∂piHaar (CubeLink R) := by
          refine integral_mono ?_ (integrable_const M) fun W => hFb _
          exact Integrable.of_bound
            (continuous_abs.measurable.comp
              (hFm.comp (measurable_extendCubeConfig R))).aestronglyMeasurable
            (max M 0) (Filter.Eventually.of_forall fun W => by
              rw [Real.norm_eq_abs, abs_abs]; exact (hFb _).trans (le_max_left _ _))
    _ = M := by simp [integral_const]

lemma wilson4DZeroExpect_timeShift (k : ℤ) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DZeroExpect (fun U => F (timeShiftZ4 k U)) = wilson4DZeroExpect F := by
  have h1 := wilson4DZeroExpect_eq_periodic (isLocalObs4_timeShiftZ4 k hF)
  have h2 := wilson4DZeroExpect_eq_periodic hF
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  rw [← hN1, ← hN2]
  let L : ℕ := 2 * N + 3
  let T : ℕ := 2 * (N + 2)
  have : NeZero L := ⟨by dsimp only [L]; omega⟩
  have : NeZero T := ⟨by dsimp only [T]; omega⟩
  change wilsonExpect4 L T 0 (fun U => F (timeShiftZ4 k (pullbackConfig (projPeriodic L T) U))) =
    wilsonExpect4 L T 0 (fun U => F (pullbackConfig (projPeriodic L T) U))
  have hpull : ∀ U : Config4 L T,
      timeShiftZ4 k (pullbackConfig (projPeriodic L T) U) =
        pullbackConfig (projPeriodic L T) (timeShift4 k U) := fun U =>
    (pullbackConfig_timeShift4 k U).symm
  simp_rw [hpull]
  exact wilsonExpect4_timeShift4 L T 0 k (fun U => F (pullbackConfig (projPeriodic L T) U))

lemma wilson4DZeroExpect_thetaSite {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DZeroExpect (fun U => F (thetaSiteZ4 U)) = wilson4DZeroExpect F := by
  have h1 := wilson4DZeroExpect_eq_periodic (isLocalObs4_thetaSiteZ4 hF)
  have h2 := wilson4DZeroExpect_eq_periodic hF
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  rw [← hN1, ← hN2]
  let L : ℕ := 2 * N + 3
  let M_t : ℕ := N + 2
  have : NeZero L := ⟨by dsimp only [L]; omega⟩
  have : NeZero (2 * M_t) := ⟨by dsimp only [M_t]; omega⟩
  have hM : 1 ≤ M_t := by dsimp only [M_t]; omega
  change wilsonExpect4 L (2 * M_t) 0
      (fun U => F (thetaSiteZ4 (pullbackConfig (projPeriodic L (2 * M_t)) U))) =
    wilsonExpect4 L (2 * M_t) 0 (fun U => F (pullbackConfig (projPeriodic L (2 * M_t)) U))
  have hpull : ∀ U : Config4 L (2 * M_t),
      thetaSiteZ4 (pullbackConfig (projPeriodic L (2 * M_t)) U) =
        pullbackConfig (projPeriodic L (2 * M_t)) (thetaLinkSite hM U) := fun U =>
    (pullbackConfig_thetaLinkSite hM U).symm
  simp_rw [hpull]
  have hact0 : ∀ U : Config4 L (2 * M_t), wilsonAction4 (0 : ℝ) U = 0 := fun U => by
    simp [wilsonAction4]
  rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
  unfold gibbsExpect gibbsPartition gibbsWeight
  simp only [hact0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, inv_one,
    one_mul]
  exact (measurePreserving_linkTimeReflect (L := L) (T := 2 * M_t)
    (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)).integral_comp'
    (g := fun U => F (pullbackConfig (projPeriodic L (2 * M_t)) U))

lemma wilson4DZeroExpect_site_rp {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hFpos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) :
    0 ≤ wilson4DZeroExpect (fun U => F (thetaSiteZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaSiteZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaSiteZ4 hF) hF
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  obtain ⟨N, hEq, hNR⟩ := ((wilson4DZeroExpect_eq_periodic hprod).and (eventually_ge_atTop R)).exists
  rw [← hEq]
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projPeriodic (2 * N + 3) (2 * (N + 2))
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaSiteZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkSite hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkSite hM, mul_comm]
  rw [hfun]
  refine wilson4D_site_reflection_positive (2 * N + 3) (N + 2) hM 0
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_
  intro U V hUV
  dsimp only [Fbox]
  let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
  have h1 : F (pullbackConfig π U) = F W :=
    hFpos _ _ fun e he => by simp [W, he]
  have h2 : F W = F (pullbackConfig π V) := by
    refine hFd _ _ fun ⟨z, α⟩ hz => ?_
    dsimp only at hz
    by_cases ht : 0 ≤ z.2.2.2
    · simp only [W, ht, ↓reduceIte, pullbackConfig]
      refine hUV (π z, α) ?_
      have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
      have ht_val : (π z).2.2.2.val < N + 2 := by
        dsimp only [π, projPeriodic, intModFin]
        have hlt : z.2.2.2 < ((2 * (N + 2) : ℕ) : ℤ) := by omega
        rw [Int.emod_eq_of_lt ht hlt]
        omega
      dsimp only [isSiteNegLink]
      omega
    · simp only [W, ht, ↓reduceIte]
  exact h1.trans h2

lemma wilson4DZeroExpect_link_rp {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hFpos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hFginv : ∀ g U, F (gaugeTransformZ4 g U) = F U) :
    0 ≤ wilson4DZeroExpect (fun U => F (thetaLinkZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaLinkZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaLinkZ4 hF) hF
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  obtain ⟨N, hEq, hNR⟩ := ((wilson4DZeroExpect_eq_open hprod).and (eventually_ge_atTop R)).exists
  rw [← hEq]
  unfold wilsonOpenBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projShifted (2 * N + 3) (N + 2)
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaLinkZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkPlane hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkPlane hM, mul_comm]
  rw [hfun]
  refine wilson4D_link_reflection_positive (2 * N + 3) (N + 2) hM le_rfl
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_ ?_
  · intro U V hUV
    dsimp only [Fbox]
    let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
    have h1 : F (pullbackConfig π U) = F W :=
      hFpos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (pullbackConfig π V) := by
      refine hFd _ _ fun ⟨z, α⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ z.2.2.2
      · simp only [W, ht, ↓reduceIte, pullbackConfig]
        refine hUV (π z, α) ?_
        have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
        have ht_val : N + 2 ≤ (π z).2.2.2.val ∧ (π z).2.2.2.val < 2 * (N + 2) - 1 := by
          dsimp only [π, projShifted, intModFin]
          have hnn : 0 ≤ z.2.2.2 + ((N + 2 : ℕ) : ℤ) := by omega
          have hlt : z.2.2.2 + ((N + 2 : ℕ) : ℤ) < ((2 * (N + 2) : ℕ) : ℤ) := by omega
          rw [Int.emod_eq_of_lt hnn hlt]
          omega
        by_cases hα : α.val < 3
        · exact Or.inl ⟨hα, ht_val.1⟩
        · exact Or.inr ⟨hα, ht_val.1, ht_val.2⟩
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  · intro g U
    dsimp only [Fbox]
    rw [pullbackConfig_gaugeTransform4 (stepSite4_projShifted (2 * N + 3) (N + 2)), hFginv]

def wilson4DZeroCouplingOS : DiscreteOSSystem where
  Obs := PosLocalGaugeObs4
  vac := posLocalGaugeVac4
  osForm F G := wilson4DZeroExpect (fun U => F.1 (thetaSiteZ4 U) * G.1 U)
  osForm_add_left F G H := by
    have hfun : (fun U => (F + G).1 (thetaSiteZ4 U) * H.1 U) =
        fun U => F.1 (thetaSiteZ4 U) * H.1 U + G.1 (thetaSiteZ4 U) * H.1 U := by
      funext U; change (F.1 (thetaSiteZ4 U) + G.1 (thetaSiteZ4 U)) * H.1 U = _; ring
    rw [hfun]
    exact wilson4DZeroExpect_add
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) H.2.1)
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 G.2.1) H.2.1)
  osForm_smul_left c F G := by
    have hfun : (fun U => (c • F).1 (thetaSiteZ4 U) * G.1 U) =
        fun U => c * (F.1 (thetaSiteZ4 U) * G.1 U) := by
      funext U; change (c * F.1 (thetaSiteZ4 U)) * G.1 U = _; ring
    rw [hfun]
    exact wilson4DZeroExpect_const_mul c
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
  osForm_symm F G := by
    have h1 := wilson4DZeroExpect_thetaSite
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
    have hfun : (fun U => F.1 (thetaSiteZ4 (thetaSiteZ4 U)) * G.1 (thetaSiteZ4 U)) =
        fun U => G.1 (thetaSiteZ4 U) * F.1 U := by
      funext U; rw [thetaSiteZ4_involutive, mul_comm]
    rw [hfun] at h1
    exact h1.symm
  osForm_nonneg F := wilson4DZeroExpect_site_rp F.2.1 F.2.2.1
  osForm_vac := by
    have hfun : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        fun _ => (1 : ℝ) := by funext U; simp [posLocalGaugeVac4]
    rw [hfun]
    exact wilson4DZeroExpect_const 1
  shift := posLocalGaugeShift4
  shift_vac := by
    apply Subtype.ext; funext U; rfl
  shift_symm F G := by
    have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 U) * G.1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 F).2.1) G.2.1
    have h1 := wilson4DZeroExpect_timeShift 1 hloc
    have hfun : (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
          G.1 (timeShiftZ4 1 U)) =
        fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 G).1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    exact h1.symm
  shift_nonneg F := by
    have hloc : IsLocalObs4 (fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 F).1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (posLocalGaugeShift4 F).2.1
    have h1 := wilson4DZeroExpect_timeShift (-1) hloc
    have hfun : (fun U => F.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
          (posLocalGaugeShift4 F).1 (timeShiftZ4 (-1) U)) =
        fun U => F.1 (thetaLinkZ4 U) * F.1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
      have h0 : (1 : ℤ) + (-1) = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    rw [← h1]
    exact wilson4DZeroExpect_link_rp F.2.1 F.2.2.1 F.2.2.2
  shift_le F := by
    let B : PosLocalGaugeObs4 → PosLocalGaugeObs4 → ℝ :=
      fun X Y => wilson4DZeroExpect (fun U => X.1 (thetaSiteZ4 U) * Y.1 U)
    have hB_add : ∀ X Y Z, B (X + Y) Z = B X Z + B Y Z := fun X Y Z => by
      dsimp only [B]
      have hfun : (fun U => (X + Y).1 (thetaSiteZ4 U) * Z.1 U) =
          fun U => X.1 (thetaSiteZ4 U) * Z.1 U + Y.1 (thetaSiteZ4 U) * Z.1 U := by
        funext U; change (X.1 (thetaSiteZ4 U) + Y.1 (thetaSiteZ4 U)) * Z.1 U = _; ring
      rw [hfun]
      exact wilson4DZeroExpect_add
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Z.2.1)
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 Y.2.1) Z.2.1)
    have hB_smul : ∀ (c : ℝ) X Y, B (c • X) Y = c * B X Y := fun c X Y => by
      dsimp only [B]
      have hfun : (fun U => (c • X).1 (thetaSiteZ4 U) * Y.1 U) =
          fun U => c * (X.1 (thetaSiteZ4 U) * Y.1 U) := by
        funext U; change (c * X.1 (thetaSiteZ4 U)) * Y.1 U = _; ring
      rw [hfun]
      exact wilson4DZeroExpect_const_mul c
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
    have hB_symm : ∀ X Y, B X Y = B Y X := fun X Y => by
      dsimp only [B]
      have h1 := wilson4DZeroExpect_thetaSite
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
      have hfun : (fun U => X.1 (thetaSiteZ4 (thetaSiteZ4 U)) * Y.1 (thetaSiteZ4 U)) =
          fun U => Y.1 (thetaSiteZ4 U) * X.1 U := by
        funext U; rw [thetaSiteZ4_involutive, mul_comm]
      rw [hfun] at h1
      exact h1.symm
    have hB_nn : ∀ X, 0 ≤ B X X := fun X => wilson4DZeroExpect_site_rp X.2.1 X.2.2.1
    have hB_shift_symm : ∀ X Y, B (posLocalGaugeShift4 X) Y = B X (posLocalGaugeShift4 Y) := by
      intro X Y
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 U) * Y.1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 X).2.1) Y.2.1
      have h1 := wilson4DZeroExpect_timeShift 1 hloc
      have hfun : (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
            Y.1 (timeShiftZ4 1 U)) =
          fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 Y).1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
        have h0 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      exact h1.symm
    have hB_shift_nn : ∀ X, 0 ≤ B X (posLocalGaugeShift4 X) := by
      intro X
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 X).1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) (posLocalGaugeShift4 X).2.1
      have h1 := wilson4DZeroExpect_timeShift (-1) hloc
      have hfun : (fun U => X.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
            (posLocalGaugeShift4 X).1 (timeShiftZ4 (-1) U)) =
          fun U => X.1 (thetaLinkZ4 U) * X.1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
        have h0 : (1 : ℤ) + (-1) = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      rw [← h1]
      exact wilson4DZeroExpect_link_rp X.2.1 X.2.2.1 X.2.2.2
    have hiter_symm : ∀ (m n : ℕ) (X Y : PosLocalGaugeObs4),
        B (posLocalGaugeShift4^[m] X) (posLocalGaugeShift4^[n] Y) =
          B X (posLocalGaugeShift4^[m + n] Y) := by
      intro m
      induction m with
      | zero => intro n X Y; simp
      | succ m ih =>
        intro n X Y
        rw [Function.iterate_succ_apply', hB_shift_symm]
        have h1 : posLocalGaugeShift4 (posLocalGaugeShift4^[n] Y) =
            posLocalGaugeShift4^[n + 1] Y := (Function.iterate_succ_apply' _ _ _).symm
        rw [h1, ih (n + 1) X Y]
        have h2 : m + (n + 1) = m + 1 + n := by omega
        rw [h2]
    let a : ℕ → ℝ := fun k => B F (posLocalGaugeShift4^[k] F)
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[q + q] F)
        rw [← hiter_symm q q F F]
        exact hB_nn _
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[2 * q + 1] F)
        have h2q : 2 * q + 1 = q + (q + 1) := by omega
        rw [h2q, ← hiter_symm q (q + 1) F F, Function.iterate_succ_apply']
        exact hB_shift_nn _
    have hcs : ∀ m : ℕ, (a m) ^ 2 ≤ a 0 * a (2 * m) := by
      intro m
      dsimp only [a]
      rw [Function.iterate_zero_apply]
      have h := psdBilin_cauchy_schwarz B hB_add hB_smul hB_symm hB_nn F (posLocalGaugeShift4^[m] F)
      rw [hiter_symm m m F F, ← two_mul] at h
      exact h
    rcases F.2.1 with ⟨_, MF, _, hFb, _⟩
    have hbd : ∀ k : ℕ, a k ≤ (max MF 0) ^ 2 * Real.exp (-0 * (k : ℝ)) := by
      intro k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      dsimp only [a, B]
      rw [posLocalGaugeShift4_iterate]
      refine (le_abs_self _).trans ?_
      refine abs_wilson4DZeroExpect_le
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (isLocalObs4_timeShiftZ4 (k : ℤ) F.2.1))
        fun U => ?_
      rw [abs_mul, sq]
      exact mul_le_mul ((hFb _).trans (le_max_left _ _)) ((hFb _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    have hle := psd_one_le_exp_of_exp_decay ha_nn hcs hbd
    simpa only [a, Function.iterate_one, Function.iterate_zero_apply, neg_zero, Real.exp_zero,
      one_mul] using hle

end YMMassGap.Excitation
end
