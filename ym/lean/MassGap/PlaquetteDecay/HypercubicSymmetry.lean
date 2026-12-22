module

public import MassGap.PlaquetteDecay.ChatterjeeSetup

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology YMMassGap.Excitation

namespace YMMassGap.PlaquetteDecay

def siteZ4OfCoords (f : Fin 4 → ℤ) : SiteZ4 :=
  (f 0, f 1, f 2, f 3)

lemma siteCoordZ4_siteZ4OfCoords (f : Fin 4 → ℤ) (i : Fin 4) :
    siteCoordZ4 (siteZ4OfCoords f) i = f i := by
  fin_cases i <;> rfl

lemma siteZ4OfCoords_siteCoordZ4 (z : SiteZ4) :
    siteZ4OfCoords (siteCoordZ4 z) = z := by
  rcases z with ⟨z0, z1, z2, z3⟩; rfl

lemma siteCoordZ4_stepSiteZ4 (z : SiteZ4) (μ i : Fin 4) :
    siteCoordZ4 (stepSiteZ4 z μ) i = siteCoordZ4 z i + if i = μ then 1 else 0 := by
  rcases z with ⟨z0, z1, z2, z3⟩
  fin_cases μ <;> fin_cases i <;> simp [stepSiteZ4, siteCoordZ4]

lemma siteZ4Norm_le_iff_coord (z : SiteZ4) (R : ℕ) :
    siteZ4Norm z ≤ R ↔ ∀ i : Fin 4, (siteCoordZ4 z i).natAbs ≤ R := by
  rw [siteZ4Norm_le_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

def permSiteZ4 (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) : SiteZ4 :=
  siteZ4OfCoords (fun i => siteCoordZ4 z (σ.symm i))

lemma siteCoordZ4_permSiteZ4 (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) (i : Fin 4) :
    siteCoordZ4 (permSiteZ4 σ z) i = siteCoordZ4 z (σ.symm i) :=
  siteCoordZ4_siteZ4OfCoords _ i

lemma permSiteZ4_stepSiteZ4 (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) (μ : Fin 4) :
    permSiteZ4 σ (stepSiteZ4 z μ) = stepSiteZ4 (permSiteZ4 σ z) (σ μ) := by
  refine siteCoordZ4_ext fun i => ?_
  rw [siteCoordZ4_permSiteZ4, siteCoordZ4_stepSiteZ4, siteCoordZ4_stepSiteZ4,
    siteCoordZ4_permSiteZ4]
  have hiff : σ.symm i = μ ↔ i = σ μ := σ.symm_apply_eq
  simp [hiff]

lemma permSiteZ4_comp (σ τ : Equiv.Perm (Fin 4)) (z : SiteZ4) :
    permSiteZ4 σ (permSiteZ4 τ z) = permSiteZ4 (σ * τ) z := by
  refine siteCoordZ4_ext fun i => ?_
  simp only [siteCoordZ4_permSiteZ4]
  rfl

lemma permSiteZ4_one (z : SiteZ4) : permSiteZ4 1 z = z := by
  refine siteCoordZ4_ext fun i => ?_
  simp only [siteCoordZ4_permSiteZ4]
  rfl

lemma permSiteZ4_symm_apply (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) :
    permSiteZ4 σ.symm (permSiteZ4 σ z) = z := by
  refine siteCoordZ4_ext fun i => ?_
  simp only [siteCoordZ4_permSiteZ4, Equiv.symm_symm, Equiv.symm_apply_apply]

lemma permSiteZ4_apply_symm (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) :
    permSiteZ4 σ (permSiteZ4 σ.symm z) = z := by
  refine siteCoordZ4_ext fun i => ?_
  simp only [siteCoordZ4_permSiteZ4, Equiv.symm_symm, Equiv.apply_symm_apply]

lemma siteZ4Norm_permSiteZ4 (σ : Equiv.Perm (Fin 4)) (z : SiteZ4) :
    siteZ4Norm (permSiteZ4 σ z) = siteZ4Norm z := by
  apply le_antisymm
  · rw [siteZ4Norm_le_iff_coord]
    intro i
    rw [siteCoordZ4_permSiteZ4]
    exact (siteZ4Norm_le_iff_coord z (siteZ4Norm z)).mp le_rfl (σ.symm i)
  · rw [siteZ4Norm_le_iff_coord]
    intro i
    have h := (siteZ4Norm_le_iff_coord (permSiteZ4 σ z) (siteZ4Norm (permSiteZ4 σ z))).mp le_rfl (σ i)
    rwa [siteCoordZ4_permSiteZ4, Equiv.symm_apply_apply] at h

def permConfigZ4 (σ : Equiv.Perm (Fin 4)) (U : ConfigZ4) : ConfigZ4 :=
  fun e => U (permSiteZ4 σ e.1, σ e.2)

lemma measurable_permConfigZ4 (σ : Equiv.Perm (Fin 4)) : Measurable (permConfigZ4 σ) :=
  measurable_pi_iff.mpr fun e => measurable_pi_apply (permSiteZ4 σ e.1, σ e.2)

lemma isLocalObs4_permConfigZ4 (σ : Equiv.Perm (Fin 4)) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => F (permConfigZ4 σ U)) := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  refine ⟨R, M, hFm.comp (measurable_permConfigZ4 σ), fun U => hFb _, fun U V hUV => ?_⟩
  refine hFd _ _ fun e he => ?_
  refine hUV (permSiteZ4 σ e.1, σ e.2) ?_
  rwa [siteZ4Norm_permSiteZ4]

lemma plaquetteHolZ4_permConfigZ4 (σ : Equiv.Perm (Fin 4)) (U : ConfigZ4) (z : SiteZ4)
    (μ ν : Fin 4) :
    plaquetteHolZ4 (permConfigZ4 σ U) z μ ν =
      plaquetteHolZ4 U (permSiteZ4 σ z) (σ μ) (σ ν) := by
  simp only [plaquetteHolZ4, permConfigZ4, permSiteZ4_stepSiteZ4]

lemma plaquetteHolZ4_swap (U : ConfigZ4) (z : SiteZ4) (μ ν : Fin 4) :
    plaquetteHolZ4 U z ν μ = (plaquetteHolZ4 U z μ ν)⁻¹ := by
  unfold plaquetteHolZ4; group

lemma normTrace_plaquetteHolZ4_swap (U : ConfigZ4) (z : SiteZ4) (μ ν : Fin 4) :
    SU2.normTrace (plaquetteHolZ4 U z ν μ) = SU2.normTrace (plaquetteHolZ4 U z μ ν) := by
  rw [plaquetteHolZ4_swap, SU2.normTrace_inv]

def permCubeSiteEquiv (K : ℕ) (σ : Equiv.Perm (Fin 4)) : CubeSite K ≃ CubeSite K where
  toFun c := z4ToCube K (permSiteZ4 σ (cubeToZ4 K c))
    (by rw [siteZ4Norm_permSiteZ4]; exact siteZ4Norm_cubeToZ4_le K c)
  invFun c := z4ToCube K (permSiteZ4 σ.symm (cubeToZ4 K c))
    (by rw [siteZ4Norm_permSiteZ4]; exact siteZ4Norm_cubeToZ4_le K c)
  left_inv c := by
    apply cubeToZ4_injective K
    rw [cubeToZ4_z4ToCube, cubeToZ4_z4ToCube, permSiteZ4_symm_apply]
  right_inv c := by
    apply cubeToZ4_injective K
    rw [cubeToZ4_z4ToCube, cubeToZ4_z4ToCube, permSiteZ4_apply_symm]

def permCubeLinkEquiv (K : ℕ) (σ : Equiv.Perm (Fin 4)) : CubeLink K ≃ CubeLink K :=
  (permCubeSiteEquiv K σ).prodCongr σ

lemma extendCubeConfig_piPermEquiv (K : ℕ) (σ : Equiv.Perm (Fin 4)) (W : CubeLink K → SU2) :
    extendCubeConfig K (piPermEquiv (permCubeLinkEquiv K σ) W) =
      permConfigZ4 σ (extendCubeConfig K W) := by
  funext ⟨z, μ⟩
  unfold extendCubeConfig permConfigZ4
  have hnorm : siteZ4Norm (permSiteZ4 σ z) ≤ K ↔ siteZ4Norm z ≤ K := by
    rw [siteZ4Norm_permSiteZ4]
  by_cases hz : siteZ4Norm z ≤ K
  · have hz' : siteZ4Norm (permSiteZ4 σ z) ≤ K := hnorm.mpr hz
    simp only [hz, hz', ↓reduceDIte, piPermEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      permCubeLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply]
    congr 1
    apply Prod.ext
    · apply cubeToZ4_injective K
      simp only [permCubeSiteEquiv, Equiv.coe_fn_mk, cubeToZ4_z4ToCube]
    · rfl
  · have hz' : ¬ siteZ4Norm (permSiteZ4 σ z) ≤ K := mt hnorm.mp hz
    simp only [hz, hz', ↓reduceDIte]

private def permPlaqPair (σ : Equiv.Perm (Fin 4)) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

private lemma permPlaqPair_mem {σ : Equiv.Perm (Fin 4)} {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4) :
    permPlaqPair σ p ∈ plaqPairs4 := by
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hne : σ p.1 ≠ σ p.2 := fun h => (ne_of_lt hlt) (σ.injective h)
  unfold permPlaqPair
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

private lemma permPlaqPair_inv {σ : Equiv.Perm (Fin 4)} {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4) :
    permPlaqPair σ.symm (permPlaqPair σ p) = p := by
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  unfold permPlaqPair
  split_ifs with h1 h2 h3
  · simp
  · simp [hlt] at h2
  · simp [lt_asymm hlt] at h3
  · simp

lemma wilsonCubeAction_piPermEquiv (K : ℕ) (β : ℝ) (σ : Equiv.Perm (Fin 4))
    (W : CubeLink K → SU2) :
    wilsonCubeAction K β (piPermEquiv (permCubeLinkEquiv K σ) W) = wilsonCubeAction K β W := by
  unfold wilsonCubeAction
  rw [extendCubeConfig_piPermEquiv]

  conv_rhs => rw [← (permCubeSiteEquiv K σ).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_

  refine Finset.sum_bij (fun p _ => permPlaqPair σ p)
    (fun p hp => permPlaqPair_mem hp)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have := congrArg (permPlaqPair σ.symm) heq
      rwa [permPlaqPair_inv hp₁, permPlaqPair_inv hp₂] at this)
    (fun q hq => ⟨permPlaqPair σ.symm q, permPlaqPair_mem hq, by
      have h := permPlaqPair_inv (σ := σ.symm) hq
      simpa using h⟩)
    fun p hp => ?_
  have hc_eq : cubeToZ4 K (permCubeSiteEquiv K σ c) = permSiteZ4 σ (cubeToZ4 K c) :=
    cubeToZ4_z4ToCube K (permSiteZ4 σ (cubeToZ4 K c))
      (by rw [siteZ4Norm_permSiteZ4]; exact siteZ4Norm_cubeToZ4_le K c)
  rw [hc_eq, plaquetteHolZ4_permConfigZ4]
  unfold permPlaqPair isCubePlaq
  by_cases hlt : σ p.1 < σ p.2
  · simp only [hlt, ↓reduceIte]
    have hiff :
        (siteZ4Norm (cubeToZ4 K c) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (cubeToZ4 K c) p.1) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (cubeToZ4 K c) p.2) ≤ K) ↔
        (siteZ4Norm (permSiteZ4 σ (cubeToZ4 K c)) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (permSiteZ4 σ (cubeToZ4 K c)) (σ p.1)) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (permSiteZ4 σ (cubeToZ4 K c)) (σ p.2)) ≤ K) := by
      rw [← permSiteZ4_stepSiteZ4, ← permSiteZ4_stepSiteZ4,
        siteZ4Norm_permSiteZ4, siteZ4Norm_permSiteZ4, siteZ4Norm_permSiteZ4]
    exact if_congr hiff rfl rfl
  · simp only [hlt, ↓reduceIte]
    have hiff :
        (siteZ4Norm (cubeToZ4 K c) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (cubeToZ4 K c) p.1) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (cubeToZ4 K c) p.2) ≤ K) ↔
        (siteZ4Norm (permSiteZ4 σ (cubeToZ4 K c)) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (permSiteZ4 σ (cubeToZ4 K c)) (σ p.2)) ≤ K ∧
          siteZ4Norm (stepSiteZ4 (permSiteZ4 σ (cubeToZ4 K c)) (σ p.1)) ≤ K) := by
      rw [← permSiteZ4_stepSiteZ4, ← permSiteZ4_stepSiteZ4,
        siteZ4Norm_permSiteZ4, siteZ4Norm_permSiteZ4, siteZ4Norm_permSiteZ4]
      tauto
    refine if_congr hiff ?_ rfl
    rw [normTrace_plaquetteHolZ4_swap]

theorem wilsonCubeExpect_perm (K : ℕ) (β : ℝ) (σ : Equiv.Perm (Fin 4)) (F : ConfigZ4 → ℝ) :
    wilsonCubeExpect K β (fun U => F (permConfigZ4 σ U)) = wilsonCubeExpect K β F := by
  unfold wilsonCubeExpect gibbsExpect gibbsPartition gibbsWeight
  have hmp := measurePreserving_piHaar_perm (permCubeLinkEquiv K σ)
  congr 1
  have hnum := hmp.integral_comp'
    (fun W : CubeLink K → SU2 => F (extendCubeConfig K W) * Real.exp (wilsonCubeAction K β W))
  have hrew : (fun W : CubeLink K → SU2 =>
        F (extendCubeConfig K (piPermEquiv (permCubeLinkEquiv K σ) W)) *
          Real.exp (wilsonCubeAction K β (piPermEquiv (permCubeLinkEquiv K σ) W))) =
      fun W => F (permConfigZ4 σ (extendCubeConfig K W)) * Real.exp (wilsonCubeAction K β W) := by
    funext W
    rw [extendCubeConfig_piPermEquiv, wilsonCubeAction_piPermEquiv]
  rwa [hrew] at hnum

theorem wilson4DInfExpect_perm {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (σ : Equiv.Perm (Fin 4))
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (permConfigZ4 σ U)) = wilson4DInfExpect β hβ F := by
  have h1 := wilson4DInfExpect_tendsto_cube hβ (isLocalObs4_permConfigZ4 σ hF)
  have h2 := wilson4DInfExpect_tendsto_cube hβ hF
  simp_rw [wilsonCubeExpect_perm] at h1
  exact tendsto_nhds_unique h1 h2

def addSiteZ4 (z v : SiteZ4) : SiteZ4 :=
  (z.1 + v.1, z.2.1 + v.2.1, z.2.2.1 + v.2.2.1, z.2.2.2 + v.2.2.2)

def siteShiftZ4 (v : SiteZ4) (U : ConfigZ4) : ConfigZ4 :=
  fun e => U (addSiteZ4 e.1 v, e.2)

def axisShiftSiteZ4 (α : Fin 4) (k : ℤ) (z : SiteZ4) : SiteZ4 :=
  siteZ4OfCoords (fun i => siteCoordZ4 z i + if i = α then k else 0)

def axisShiftZ4 (α : Fin 4) (k : ℤ) (U : ConfigZ4) : ConfigZ4 :=
  fun e => U (axisShiftSiteZ4 α k e.1, e.2)

lemma axisShiftZ4_eq_conj_timeShift (α : Fin 4) (k : ℤ) (U : ConfigZ4) :
    axisShiftZ4 α k U =
      permConfigZ4 (Equiv.swap α 3) (timeShiftZ4 k (permConfigZ4 (Equiv.swap α 3) U)) := by
  funext ⟨z, μ⟩
  unfold axisShiftZ4 permConfigZ4 timeShiftZ4
  simp only [Equiv.swap_apply_self]
  congr 1
  apply Prod.ext
  · refine siteCoordZ4_ext fun i => ?_
    rw [siteCoordZ4_permSiteZ4]
    have hsw : (Equiv.swap α 3).symm = Equiv.swap α 3 := Equiv.symm_swap α 3
    rw [hsw]
    have ht : ∀ (w : SiteZ4) (j : Fin 4),
        siteCoordZ4 (w.1, w.2.1, w.2.2.1, w.2.2.2 + k) j =
          siteCoordZ4 w j + if j = 3 then k else 0 := by
      intro ⟨a, b, c, d⟩ j; fin_cases j <;> simp [siteCoordZ4]
    rw [ht, siteCoordZ4_permSiteZ4, hsw, Equiv.swap_apply_self]
    unfold axisShiftSiteZ4
    rw [siteCoordZ4_siteZ4OfCoords]
    have hiff : Equiv.swap α 3 i = 3 ↔ i = α := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp [hiff]
  · simp

lemma isLocalObs4_axisShiftZ4 (α : Fin 4) (k : ℤ) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => F (axisShiftZ4 α k U)) := by
  have hfun : (fun U => F (axisShiftZ4 α k U)) =
      fun U => F (permConfigZ4 (Equiv.swap α 3) (timeShiftZ4 k (permConfigZ4 (Equiv.swap α 3) U))) := by
    funext U; rw [axisShiftZ4_eq_conj_timeShift]
  rw [hfun]
  exact isLocalObs4_permConfigZ4 _ (isLocalObs4_timeShiftZ4 k (isLocalObs4_permConfigZ4 _ hF))

lemma wilson4DInfExpect_axisShift {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (α : Fin 4) (k : ℤ)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (axisShiftZ4 α k U)) = wilson4DInfExpect β hβ F := by
  have hfun : (fun U => F (axisShiftZ4 α k U)) =
      fun U => F (permConfigZ4 (Equiv.swap α 3) (timeShiftZ4 k (permConfigZ4 (Equiv.swap α 3) U))) := by
    funext U; rw [axisShiftZ4_eq_conj_timeShift]
  rw [hfun,
    wilson4DInfExpect_perm hβ (Equiv.swap α 3)
      (isLocalObs4_timeShiftZ4 k (isLocalObs4_permConfigZ4 (Equiv.swap α 3) hF)),
    wilson4DInfExpect_timeShift hβ k (isLocalObs4_permConfigZ4 (Equiv.swap α 3) hF),
    wilson4DInfExpect_perm hβ (Equiv.swap α 3) hF]

lemma siteShiftZ4_eq_comp (v : SiteZ4) (U : ConfigZ4) :
    siteShiftZ4 v U =
      axisShiftZ4 0 v.1 (axisShiftZ4 1 v.2.1 (axisShiftZ4 2 v.2.2.1 (axisShiftZ4 3 v.2.2.2 U))) := by
  funext ⟨⟨z0, z1, z2, z3⟩, μ⟩
  simp [siteShiftZ4, addSiteZ4, axisShiftZ4, axisShiftSiteZ4, siteZ4OfCoords, siteCoordZ4]

theorem wilson4DInfExpect_siteShift {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (v : SiteZ4)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (siteShiftZ4 v U)) = wilson4DInfExpect β hβ F := by
  have hfun : (fun U => F (siteShiftZ4 v U)) =
      fun U => F (axisShiftZ4 0 v.1 (axisShiftZ4 1 v.2.1 (axisShiftZ4 2 v.2.2.1
        (axisShiftZ4 3 v.2.2.2 U)))) := by
    funext U; rw [siteShiftZ4_eq_comp]
  rw [hfun]
  have h0 := isLocalObs4_axisShiftZ4 0 v.1 hF
  have h1 := isLocalObs4_axisShiftZ4 1 v.2.1 h0
  have h2 := isLocalObs4_axisShiftZ4 2 v.2.2.1 h1
  rw [wilson4DInfExpect_axisShift hβ 3 v.2.2.2 h2,
    wilson4DInfExpect_axisShift hβ 2 v.2.2.1 h1,
    wilson4DInfExpect_axisShift hβ 1 v.2.1 h0,
    wilson4DInfExpect_axisShift hβ 0 v.1 hF]

def shiftPlaq (p : PlaqZ4) (α : Fin 4) (k : ℤ) : PlaqZ4 :=
  ⟨axisShiftSiteZ4 α k p.site, p.μ, p.ν, p.hlt⟩

theorem exists_ortho_axes (p₀ : PlaqZ4) :
    ∃ (α γ : Fin 4), α ≠ p₀.μ ∧ α ≠ p₀.ν ∧ γ ≠ p₀.μ ∧ γ ≠ p₀.ν ∧ α ≠ γ := by
  rcases p₀ with ⟨_, μ, ν, hlt⟩
  dsimp only
  fin_cases μ <;> fin_cases ν
  all_goals first
    | (exfalso; revert hlt; decide)
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem exists_perm_for_plaq_axes (p₀ : PlaqZ4) {α γ : Fin 4}
    (hαμ : α ≠ p₀.μ) (hαν : α ≠ p₀.ν) (hγμ : γ ≠ p₀.μ) (hγν : γ ≠ p₀.ν) (hαγ : α ≠ γ) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = p₀.μ ∧ σ 1 = p₀.ν ∧ σ 2 = γ ∧ σ 3 = α := by
  let f : Fin 4 → Fin 4 := ![p₀.μ, p₀.ν, γ, α]
  have hμν : p₀.μ ≠ p₀.ν := ne_of_lt p₀.hlt
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij hμν | exact absurd hij hμν.symm |
      exact absurd hij hγμ.symm | exact absurd hij hγμ | exact absurd hij hαμ.symm |
      exact absurd hij hαμ | exact absurd hij hγν.symm | exact absurd hij hγν |
      exact absurd hij hαν.symm | exact absurd hij hαν | exact absurd hij hαγ.symm |
      exact absurd hij hαγ
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

private lemma plaqNormTraceZ4_siteShiftZ4 (v : SiteZ4) (p : PlaqZ4) (U : ConfigZ4) :
    plaqNormTraceZ4 p (siteShiftZ4 v U) =
      plaqNormTraceZ4 ⟨addSiteZ4 p.site v, p.μ, p.ν, p.hlt⟩ U := by
  unfold plaqNormTraceZ4 plaquetteHolZ4 siteShiftZ4 addSiteZ4
  have hst : ∀ (z : SiteZ4) (α : Fin 4),
      ((stepSiteZ4 z α).1 + v.1, (stepSiteZ4 z α).2.1 + v.2.1,
        (stepSiteZ4 z α).2.2.1 + v.2.2.1, (stepSiteZ4 z α).2.2.2 + v.2.2.2) =
      stepSiteZ4 (z.1 + v.1, z.2.1 + v.2.1, z.2.2.1 + v.2.2.1, z.2.2.2 + v.2.2.2) α := by
    intro ⟨a, b, c, d⟩ α; fin_cases α <;> simp [stepSiteZ4] <;> ring
  simp only [hst]

theorem wilson4DInfCov_axis_ray_eq_osTransfer {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (p₀ : PlaqZ4) {α : Fin 4} (hαμ : α ≠ p₀.μ) (hαν : α ≠ p₀.ν) (L : ℕ) :
    wilson4DInfCov β hβ p₀ (shiftPlaq p₀ α (L : ℤ)) =
      inner ℝ (plaqExcitedVec β hβ)
        ((osTransfer (wilson4DInfiniteOS β hβ))^[L] (plaqExcitedVec β hβ)) := by
  rw [wilson4DInfOS_spatial_offset_zero hβ L]

  obtain ⟨α', γ', hα'μ, hα'ν, hγ'μ, hγ'ν, hα'γ'⟩ := exists_ortho_axes p₀
  have hγ_exists : ∃ γ : Fin 4, γ ≠ p₀.μ ∧ γ ≠ p₀.ν ∧ α ≠ γ := by
    by_cases h1 : α = α'
    · exact ⟨γ', hγ'μ, hγ'ν, h1 ▸ hα'γ'⟩
    · exact ⟨α', hα'μ, hα'ν, h1⟩
  obtain ⟨γ, hγμ, hγν, hαγ⟩ := hγ_exists
  obtain ⟨σ, hσ0, hσ1, _, hσ3⟩ := exists_perm_for_plaq_axes p₀ hαμ hαν hγμ hγν hαγ
  have h0 : ∀ U, plaqNormTraceZ4 originSpatialPlaq (permConfigZ4 σ (siteShiftZ4 p₀.site U)) =
      plaqNormTraceZ4 p₀ U := by
    intro U
    unfold plaqNormTraceZ4 originSpatialPlaq
    rw [plaquetteHolZ4_permConfigZ4, hσ0, hσ1]
    have hperm0 : permSiteZ4 σ (0, 0, 0, 0) = (0, 0, 0, 0) := by
      have hz0 : ∀ k : Fin 4, siteCoordZ4 (0, 0, 0, 0) k = 0 := fun k => by fin_cases k <;> rfl
      refine siteCoordZ4_ext fun i => ?_
      rw [siteCoordZ4_permSiteZ4, hz0, hz0]
    rw [hperm0]
    have hsh := plaqNormTraceZ4_siteShiftZ4 p₀.site ⟨(0, 0, 0, 0), p₀.μ, p₀.ν, p₀.hlt⟩ U
    have hadd : addSiteZ4 (0, 0, 0, 0) p₀.site = p₀.site := by
      rcases p₀.site with ⟨a, b, c, d⟩; simp [addSiteZ4]
    simpa only [plaqNormTraceZ4, hadd] using hsh
  have hL : ∀ U, plaqNormTraceZ4 (timeShiftPlaq (L : ℤ) originSpatialPlaq)
        (permConfigZ4 σ (siteShiftZ4 p₀.site U)) =
      plaqNormTraceZ4 (shiftPlaq p₀ α (L : ℤ)) U := by
    intro U
    unfold plaqNormTraceZ4 timeShiftPlaq originSpatialPlaq shiftPlaq
    dsimp only
    rw [zero_add, plaquetteHolZ4_permConfigZ4, hσ0, hσ1]
    have hpermL : permSiteZ4 σ (0, 0, 0, (L : ℤ)) =
        siteZ4OfCoords (fun i => if i = α then (L : ℤ) else 0) := by
      refine siteCoordZ4_ext fun i => ?_
      rw [siteCoordZ4_permSiteZ4, siteCoordZ4_siteZ4OfCoords]
      have hiff : σ.symm i = 3 ↔ i = α := by rw [σ.symm_apply_eq, hσ3]
      by_cases hi : i = α
      · have hs : σ.symm i = 3 := hiff.mpr hi
        rw [hs]; simp [hi, siteCoordZ4]
      · have hs : σ.symm i ≠ 3 := mt hiff.mp hi
        simp only [hi, ↓reduceIte]
        generalize hj : σ.symm i = j at hs ⊢
        fin_cases j
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hs
    rw [hpermL]
    have hsh := plaqNormTraceZ4_siteShiftZ4 p₀.site
      ⟨siteZ4OfCoords (fun i => if i = α then (L : ℤ) else 0), p₀.μ, p₀.ν, p₀.hlt⟩ U
    have hadd : addSiteZ4 (siteZ4OfCoords (fun i => if i = α then (L : ℤ) else 0)) p₀.site =
        axisShiftSiteZ4 α (L : ℤ) p₀.site := by
      refine siteCoordZ4_ext fun i => ?_
      unfold addSiteZ4 axisShiftSiteZ4 siteZ4OfCoords
      rcases p₀.site with ⟨a, b, c, d⟩
      fin_cases i <;> simp [siteCoordZ4] <;> ring
    simpa only [plaqNormTraceZ4, hadd] using hsh
  unfold wilson4DInfCov
  have hE1 : wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 p₀ U *
        plaqNormTraceZ4 (shiftPlaq p₀ α (L : ℤ)) U) =
      wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 (timeShiftPlaq (L : ℤ) originSpatialPlaq) U) := by
    have hloc := isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
      (plaqNormTraceZ4_isLocalObs4 (timeShiftPlaq (L : ℤ) originSpatialPlaq))
    have hfun : (fun U => plaqNormTraceZ4 p₀ U * plaqNormTraceZ4 (shiftPlaq p₀ α (L : ℤ)) U) =
        fun U => (fun V => plaqNormTraceZ4 originSpatialPlaq V *
          plaqNormTraceZ4 (timeShiftPlaq (L : ℤ) originSpatialPlaq) V)
          (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; dsimp only; rw [h0 U, hL U]
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  have hE2 : wilson4DInfExpect β hβ (plaqNormTraceZ4 p₀) =
      wilson4DInfExpect β hβ (plaqNormTraceZ4 originSpatialPlaq) := by
    have hloc := plaqNormTraceZ4_isLocalObs4 originSpatialPlaq
    have hfun : plaqNormTraceZ4 p₀ =
        fun U => plaqNormTraceZ4 originSpatialPlaq (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; exact (h0 U).symm
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  have hE3 : wilson4DInfExpect β hβ (plaqNormTraceZ4 (shiftPlaq p₀ α (L : ℤ))) =
      wilson4DInfExpect β hβ (plaqNormTraceZ4 (timeShiftPlaq (L : ℤ) originSpatialPlaq)) := by
    have hloc := plaqNormTraceZ4_isLocalObs4 (timeShiftPlaq (L : ℤ) originSpatialPlaq)
    have hfun : plaqNormTraceZ4 (shiftPlaq p₀ α (L : ℤ)) =
        fun U => plaqNormTraceZ4 (timeShiftPlaq (L : ℤ) originSpatialPlaq)
          (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; exact (hL U).symm
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  rw [hE1, hE2, hE3]

def diagSpatialPlaq (k : ℕ) : PlaqZ4 :=
  ⟨(0, 0, (k : ℤ), (k : ℤ)), 0, 1, by decide⟩

theorem wilson4DInfCov_diag_ray_eq_canonical {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (p₀ : PlaqZ4) {α γ : Fin 4}
    (hαμ : α ≠ p₀.μ) (hαν : α ≠ p₀.ν) (hγμ : γ ≠ p₀.μ) (hγν : γ ≠ p₀.ν) (hαγ : α ≠ γ)
    (k : ℕ) :
    wilson4DInfCov β hβ p₀ (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) =
      wilson4DInfCov β hβ originSpatialPlaq (diagSpatialPlaq k) := by
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := exists_perm_for_plaq_axes p₀ hαμ hαν hγμ hγν hαγ
  have h0 : ∀ U, plaqNormTraceZ4 originSpatialPlaq (permConfigZ4 σ (siteShiftZ4 p₀.site U)) =
      plaqNormTraceZ4 p₀ U := by
    intro U
    unfold plaqNormTraceZ4 originSpatialPlaq
    rw [plaquetteHolZ4_permConfigZ4, hσ0, hσ1]
    have hperm0 : permSiteZ4 σ (0, 0, 0, 0) = (0, 0, 0, 0) := by
      have hz0 : ∀ k : Fin 4, siteCoordZ4 (0, 0, 0, 0) k = 0 := fun k => by fin_cases k <;> rfl
      refine siteCoordZ4_ext fun i => ?_
      rw [siteCoordZ4_permSiteZ4, hz0, hz0]
    rw [hperm0]
    have hsh := plaqNormTraceZ4_siteShiftZ4 p₀.site ⟨(0, 0, 0, 0), p₀.μ, p₀.ν, p₀.hlt⟩ U
    have hadd : addSiteZ4 (0, 0, 0, 0) p₀.site = p₀.site := by
      rcases p₀.site with ⟨a, b, c, d⟩; simp [addSiteZ4]
    simpa only [plaqNormTraceZ4, hadd] using hsh
  have hk : ∀ U, plaqNormTraceZ4 (diagSpatialPlaq k) (permConfigZ4 σ (siteShiftZ4 p₀.site U)) =
      plaqNormTraceZ4 (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) U := by
    intro U
    unfold plaqNormTraceZ4 diagSpatialPlaq shiftPlaq
    dsimp only
    rw [plaquetteHolZ4_permConfigZ4, hσ0, hσ1]
    have hpermk : permSiteZ4 σ (0, 0, (k : ℤ), (k : ℤ)) =
        siteZ4OfCoords (fun i => (if i = α then (k : ℤ) else 0) + (if i = γ then (k : ℤ) else 0)) := by
      refine siteCoordZ4_ext fun i => ?_
      rw [siteCoordZ4_permSiteZ4, siteCoordZ4_siteZ4OfCoords]
      have hiff3 : σ.symm i = 3 ↔ i = α := by rw [σ.symm_apply_eq, hσ3]
      have hiff2 : σ.symm i = 2 ↔ i = γ := by rw [σ.symm_apply_eq, hσ2]
      by_cases hiα : i = α
      · have hs : σ.symm i = 3 := hiff3.mpr hiα
        rw [hs, hiα]; simp [hαγ, siteCoordZ4]
      · by_cases hiγ : i = γ
        · have hs : σ.symm i = 2 := hiff2.mpr hiγ
          rw [hs, hiγ]; simp [hαγ.symm, siteCoordZ4]
        · have hs3 : σ.symm i ≠ 3 := mt hiff3.mp hiα
          have hs2 : σ.symm i ≠ 2 := mt hiff2.mp hiγ
          simp only [hiα, hiγ, ↓reduceIte, add_zero]
          generalize hj : σ.symm i = j at hs3 hs2 ⊢
          fin_cases j
          · rfl
          · rfl
          · exact absurd rfl hs2
          · exact absurd rfl hs3
    rw [hpermk]
    have hsh := plaqNormTraceZ4_siteShiftZ4 p₀.site
      ⟨siteZ4OfCoords (fun i => (if i = α then (k : ℤ) else 0) + (if i = γ then (k : ℤ) else 0)),
        p₀.μ, p₀.ν, p₀.hlt⟩ U
    have hadd : addSiteZ4
          (siteZ4OfCoords (fun i => (if i = α then (k : ℤ) else 0) + (if i = γ then (k : ℤ) else 0)))
          p₀.site =
        axisShiftSiteZ4 γ (k : ℤ) (axisShiftSiteZ4 α (k : ℤ) p₀.site) := by
      refine siteCoordZ4_ext fun i => ?_
      unfold addSiteZ4 axisShiftSiteZ4 siteZ4OfCoords
      rcases p₀.site with ⟨a, b, c, d⟩
      fin_cases i <;> simp [siteCoordZ4] <;> ring
    simpa only [plaqNormTraceZ4, hadd] using hsh
  unfold wilson4DInfCov
  have hE1 : wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 p₀ U *
        plaqNormTraceZ4 (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) U) =
      wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 (diagSpatialPlaq k) U) := by
    have hloc := isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
      (plaqNormTraceZ4_isLocalObs4 (diagSpatialPlaq k))
    have hfun : (fun U => plaqNormTraceZ4 p₀ U *
          plaqNormTraceZ4 (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) U) =
        fun U => (fun V => plaqNormTraceZ4 originSpatialPlaq V *
          plaqNormTraceZ4 (diagSpatialPlaq k) V)
          (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; dsimp only; rw [h0 U, hk U]
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  have hE2 : wilson4DInfExpect β hβ (plaqNormTraceZ4 p₀) =
      wilson4DInfExpect β hβ (plaqNormTraceZ4 originSpatialPlaq) := by
    have hloc := plaqNormTraceZ4_isLocalObs4 originSpatialPlaq
    have hfun : plaqNormTraceZ4 p₀ =
        fun U => plaqNormTraceZ4 originSpatialPlaq (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; exact (h0 U).symm
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  have hE3 : wilson4DInfExpect β hβ
        (plaqNormTraceZ4 (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ))) =
      wilson4DInfExpect β hβ (plaqNormTraceZ4 (diagSpatialPlaq k)) := by
    have hloc := plaqNormTraceZ4_isLocalObs4 (diagSpatialPlaq k)
    have hfun : plaqNormTraceZ4 (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) =
        fun U => plaqNormTraceZ4 (diagSpatialPlaq k) (permConfigZ4 σ (siteShiftZ4 p₀.site U)) := by
      funext U; exact (hk U).symm
    rw [hfun, wilson4DInfExpect_siteShift hβ p₀.site (isLocalObs4_permConfigZ4 σ hloc),
      wilson4DInfExpect_perm hβ σ hloc]
  rw [hE1, hE2, hE3]

end YMMassGap.PlaquetteDecay
end
