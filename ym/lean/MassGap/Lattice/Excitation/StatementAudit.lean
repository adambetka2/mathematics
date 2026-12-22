import MassGap.Lattice.Excitation

set_option autoImplicit false
open Filter Topology YMMassGap YMMassGap.Excitation
open scoped RealInnerProductSpace
noncomputable section

example :
    (∀ U : ConfigZ4,
      spatialPlaqPosObs.1 U = SU2.normTrace (plaquetteHolZ4 U (0, 0, 0, 0) 0 1)) ∧
    (∀ U : ConfigZ4, spatialPlaqPosObs.1 (thetaSiteZ4 U) = spatialPlaqPosObs.1 U) ∧
    (∀ (g : SiteZ4 → SU2) (U : ConfigZ4),
      spatialPlaqPosObs.1 (gaugeTransformZ4 g U) = spatialPlaqPosObs.1 U) :=
  ⟨fun _ => rfl, spatialPlaqObs_thetaSiteZ4, spatialPlaqObs_gauge_invariant⟩

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    let P0 : ConfigZ4 → ℝ := fun U => SU2.normTrace (plaquetteHolZ4 U (0, 0, 0, 0) 0 1)
    let v : OSHilbert (wilson4DInfiniteOS β hβ) :=
      osEmbed (wilson4DInfiniteOS β hβ)
        (spatialPlaqPosObs - wilson4DInfExpect β hβ P0 • posLocalGaugeVac4)
    inner ℝ v (osVac (wilson4DInfiniteOS β hβ)) = 0 ∧
    ‖v‖ ^ 2 = wilson4DInfExpect β hβ (fun U => P0 U ^ 2) - (wilson4DInfExpect β hβ P0) ^ 2 ∧
    inner ℝ v (osTransfer (wilson4DInfiniteOS β hβ) v) =
      wilson4DInfExpect β hβ (fun U => P0 U * P0 (timeShiftZ4 1 U)) -
        (wilson4DInfExpect β hβ P0) ^ 2 := by
  intro P0 v
  have hv : v = plaqExcitedVec β hβ := by
    dsimp only [v, P0]
    unfold plaqExcitedVec
    rw [centeredPlaqObs_eq hβ]
    rfl
  rw [hv]
  exact ⟨plaqExcitedVec_orth_vac hβ, plaqExcitedVec_norm_sq_eq hβ, plaqExcitedVec_one_step_eq hβ⟩

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 3 ≤ L) (hT : 3 ≤ T) (β : ℝ) :
    let P0_box : Config4 L T → ℝ := fun U =>
      SU2.normTrace (plaquetteHolZ4 (pullbackConfig (projPeriodic L T) U) (0, 0, 0, 0) 0 1)
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonExpect4 L T β (fun U => P0_box U ^ 2) - (wilsonExpect4 L T β P0_box) ^ 2 :=
  wilsonExpect4_plaq_var_ge L T hL hT β

example (K : ℕ) (hK : 1 ≤ K) (β : ℝ) :
    let P0 : ConfigZ4 → ℝ := fun U => SU2.normTrace (plaquetteHolZ4 U (0, 0, 0, 0) 0 1)
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonCubeExpect K β (fun U => P0 U ^ 2) - (wilsonCubeExpect K β P0) ^ 2 :=
  wilsonCubeExpect_plaq_var_ge K hK β

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    let v : OSHilbert (wilson4DInfiniteOS β hβ) :=
      osEmbed (wilson4DInfiniteOS β hβ) (osCenter (wilson4DInfiniteOS β hβ) spatialPlaqPosObs)
    v ≠ 0 ∧
    0 < ‖v‖ ∧
    inner ℝ v (osVac (wilson4DInfiniteOS β hβ)) = 0 ∧
    (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ ‖v‖ ^ 2 := by
  have h := wilson4D_plaq_excited_nonzero hβ
  exact ⟨h.1, wilson4D_plaq_os_norm_pos hβ, h.2.1, h.2.2⟩

example (N : ℕ) (hN : 1 ≤ N) :
    let P0 : ConfigZ4 → ℝ := fun U => SU2.normTrace (plaquetteHolZ4 U (0, 0, 0, 0) 0 1)
    let v0 : OSHilbert wilson4DZeroCouplingOS :=
      osEmbed wilson4DZeroCouplingOS (osCenter wilson4DZeroCouplingOS spatialPlaqPosObs)
    wilsonPeriodicBoxExpect N 0 P0 = 0 ∧
    wilsonPeriodicBoxExpect N 0 (fun U => P0 U ^ 2) = 1 / 4 ∧
    wilsonPeriodicBoxExpect N 0 (fun U => P0 U * P0 (timeShiftZ4 1 U)) = 0 ∧
    inner ℝ v0 (osVac wilson4DZeroCouplingOS) = 0 ∧
    ‖v0‖ ^ 2 = 1 / 4 ∧
    v0 ≠ 0 ∧
    inner ℝ v0 (osTransfer wilson4DZeroCouplingOS v0) = 0 ∧
    osTransfer wilson4DZeroCouplingOS v0 = 0 := by
  have hbox := wilsonPeriodicBoxExpect_zero_plaq_moments N hN
  have hctrl := wilson4D_zero_coupling_control
  exact ⟨hbox.1, hbox.2.1, hbox.2.2, hctrl.1, hctrl.2.1, hctrl.2.2.1, hctrl.2.2.2.1, hctrl.2.2.2.2⟩

example :
    0 < betaStar ∧ betaStar ≤ 1 / 72 ∧
    ∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72), β < betaStar →
      let v : OSHilbert (wilson4DInfiniteOS β hβ) :=
        osEmbed (wilson4DInfiniteOS β hβ) (osCenter (wilson4DInfiniteOS β hβ) spatialPlaqPosObs)
      (1 / 4096 : ℝ) * β ^ 4 ≤ inner ℝ v (osTransfer (wilson4DInfiniteOS β hβ) v) ∧
      inner ℝ v (osTransfer (wilson4DInfiniteOS β hβ) v) ≤ 72 * β * ‖v‖ ^ 2 ∧
      0 < inner ℝ v (osTransfer (wilson4DInfiniteOS β hβ) v) ∧
      osTransfer (wilson4DInfiniteOS β hβ) v ≠ 0 := by
  refine ⟨betaStar_pos, betaStar_le, fun hβ hsmall => ?_⟩
  have hpos := wilson4D_plaq_one_step_pos hβ hsmall
  exact ⟨wilson4D_plaq_one_step_lower hβ hsmall, wilson4D_plaq_one_step_upper hβ, hpos.1, hpos.2⟩

example (S : ContinuousOSSystem) (a : ℕ → ℝ) (β : ℝ)
    (hβ : 0 < β ∧ β < 1 / 72) (hsmall : β < betaStar)
    (ha : ∀ k, 0 < a k) (hz : Tendsto a atTop (𝓝 0))
    (ι : ∀ _k : ℕ, S.Obs → (wilson4DInfiniteOS β hβ).Obs)
    (hι : ∀ k, ι k S.vac = (wilson4DInfiniteOS β hβ).vac)
    (corr : ∀ F G : S.Obs, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun k => let D := wilson4DInfiniteOS β hβ;
                         D.osForm (ι k F) (D.shift^[Nat.floor (t / a k)] (ι k G)))
        atTop (𝓝 (S.osForm F (S.shift t G)))) :
    let v : OSHilbert (wilson4DInfiniteOS β hβ) :=
      osEmbed (wilson4DInfiniteOS β hβ) (osCenter (wilson4DInfiniteOS β hβ) spatialPlaqPosObs)
    0 < ‖v‖ ∧
    0 < inner ℝ v (osTransfer (wilson4DInfiniteOS β hβ) v) ∧
    Tendsto (fun k : ℕ => inner ℝ v ((osTransfer (wilson4DInfiniteOS β hβ))^[k] v)) atTop (𝓝 0) ∧
    ¬ ∃ (w : OSContHilbert S) (t : ℝ), ⟪w, osContVac S⟫ = 0 ∧ 0 < t ∧
      0 < ⟪w, osContSemigroup S t w⟫ := by
  have hfs := wilson4D_fixed_lattice_vs_physical_survival hβ hsmall
  have hpos := wilson4D_plaq_one_step_pos hβ hsmall
  refine ⟨wilson4D_plaq_os_norm_pos hβ, hpos.1, wilson4D_plaq_multi_step_tendsto_zero hβ, ?_⟩
  exact hfs.2.2.2 S a ⟨ι, hι, ha, hz, fun F G t => corr F G t⟩

end
