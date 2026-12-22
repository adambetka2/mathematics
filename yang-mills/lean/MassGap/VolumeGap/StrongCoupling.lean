module

public import MassGap.VolumeGap.TransferOperator
public import MassGap.ThermalBridge.Scale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical
open Gromov.Quantum.Thermal Gromov.Quantum.ThermalScale

namespace YMMassGap.VolumeGap

def originPlaqAvg (U : ConfigZ4) : ℝ :=
  (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
    SU2.normTrace
      (U ((0, 0, 0, 0), p.1) * U (stepSiteZ4 (0, 0, 0, 0) p.1, p.2) *
        (U (stepSiteZ4 (0, 0, 0, 0) p.2, p.1))⁻¹ * (U ((0, 0, 0, 0), p.2))⁻¹)

private lemma measurable_evalZ4 (e : LinkZ4) : Measurable (fun U : ConfigZ4 => U e) :=
  measurable_pi_apply e

private lemma measurable_plaq4Z4 (e₁ e₂ e₃ e₄ : LinkZ4) :
    Measurable (fun U : ConfigZ4 => SU2.normTrace (U e₁ * U e₂ * (U e₃)⁻¹ * (U e₄)⁻¹)) := by
  have hmul : Measurable (fun p : SU2 × SU2 => p.1 * p.2) :=
    (continuous_mul : Continuous (fun p : SU2 × SU2 => p.1 * p.2)).measurable
  have hinv : Measurable (fun g : SU2 => g⁻¹) :=
    (continuous_inv : Continuous (fun g : SU2 => g⁻¹)).measurable
  have hm12 : Measurable (fun U : ConfigZ4 => U e₁ * U e₂) :=
    hmul.comp ((measurable_evalZ4 e₁).prodMk (measurable_evalZ4 e₂))
  have hm3 : Measurable (fun U : ConfigZ4 => (U e₃)⁻¹) :=
    hinv.comp (measurable_evalZ4 e₃)
  have hm4 : Measurable (fun U : ConfigZ4 => (U e₄)⁻¹) :=
    hinv.comp (measurable_evalZ4 e₄)
  have hm123 : Measurable (fun U : ConfigZ4 => U e₁ * U e₂ * (U e₃)⁻¹) :=
    hmul.comp (hm12.prodMk hm3)
  have hm1234 : Measurable (fun U : ConfigZ4 => U e₁ * U e₂ * (U e₃)⁻¹ * (U e₄)⁻¹) :=
    hmul.comp (hm123.prodMk hm4)
  exact SU2.continuous_normTrace.measurable.comp hm1234

lemma measurable_originPlaqAvg : Measurable originPlaqAvg := by
  unfold originPlaqAvg
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  exact measurable_plaq4Z4 ((0, 0, 0, 0), p.1) (stepSiteZ4 (0, 0, 0, 0) p.1, p.2)
    (stepSiteZ4 (0, 0, 0, 0) p.2, p.1) ((0, 0, 0, 0), p.2)

lemma abs_originPlaqAvg_le_one (U : ConfigZ4) : |originPlaqAvg U| ≤ 1 := by
  unfold originPlaqAvg
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  have hcard : plaqPairs4.card = 6 := by decide
  have hsum : |∑ p ∈ plaqPairs4, SU2.normTrace
      (U ((0, 0, 0, 0), p.1) * U (stepSiteZ4 (0, 0, 0, 0) p.1, p.2) *
        (U (stepSiteZ4 (0, 0, 0, 0) p.2, p.1))⁻¹ * (U ((0, 0, 0, 0), p.2))⁻¹)| ≤ 6 := by
    calc |∑ p ∈ plaqPairs4, _|
        ≤ ∑ p ∈ plaqPairs4, |SU2.normTrace _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ plaqPairs4, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => SU2.abs_normTrace_le_one _
      _ = 6 := by simp [hcard]
  linarith

lemma originPlaqAvg_dep_one (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ 1 → U e = V e) :
    originPlaqAvg U = originPlaqAvg V := by
  unfold originPlaqAvg
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h0 : siteZ4Norm (0, 0, 0, 0) ≤ 1 := by simp [siteZ4Norm]
  have h1 : siteZ4Norm (stepSiteZ4 (0, 0, 0, 0) p.1) ≤ 1 := by
    have hs := siteZ4Norm_stepSiteZ4_le (0, 0, 0, 0) p.1
    simpa [siteZ4Norm] using hs
  have h2 : siteZ4Norm (stepSiteZ4 (0, 0, 0, 0) p.2) ≤ 1 := by
    have hs := siteZ4Norm_stepSiteZ4_le (0, 0, 0, 0) p.2
    simpa [siteZ4Norm] using hs
  rw [hUV _ h0, hUV _ h1, hUV _ h2, hUV _ h0]

private def finAddMod {n : ℕ} [NeZero n] (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private def finSubMod {n : ℕ} [NeZero n] (a b : Fin n) : Fin n :=
  ⟨(a.val + (n - b.val % n)) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma finAddMod_subMod {n : ℕ} [NeZero n] (a b : Fin n) :
    finAddMod (finSubMod a b) b = a := by
  ext
  simp only [finAddMod, finSubMod, Nat.mod_add_mod]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  have hmod : b.val % n = b.val := Nat.mod_eq_of_lt hb
  rw [hmod]
  have h1 : a.val + (n - b.val) + b.val = a.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma finSubMod_addMod {n : ℕ} [NeZero n] (a b : Fin n) :
    finSubMod (finAddMod a b) b = a := by
  ext
  simp only [finAddMod, finSubMod, Nat.mod_add_mod]
  have hb : b.val < n := b.isLt
  have ha : a.val < n := a.isLt
  have hmod : b.val % n = b.val := Nat.mod_eq_of_lt hb
  rw [hmod]
  have h1 : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma finSuccMod_finAddMod {n : ℕ} [NeZero n] (a b : Fin n) :
    finSuccMod (finAddMod a b) = finAddMod (finSuccMod a) b := by
  ext
  simp only [finSuccMod, finAddMod, Nat.mod_add_mod]
  congr 1; ring

private def siteShift4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) :
    Site4 L T ≃ Site4 L T where
  toFun y := (finAddMod y.1 x.1, finAddMod y.2.1 x.2.1, finAddMod y.2.2.1 x.2.2.1,
    finAddMod y.2.2.2 x.2.2.2)
  invFun y := (finSubMod y.1 x.1, finSubMod y.2.1 x.2.1, finSubMod y.2.2.1 x.2.2.1,
    finSubMod y.2.2.2 x.2.2.2)
  left_inv y := by
    rcases y with ⟨y0, y1, y2, y3⟩
    exact Prod.ext (finSubMod_addMod _ _) (Prod.ext (finSubMod_addMod _ _)
      (Prod.ext (finSubMod_addMod _ _) (finSubMod_addMod _ _)))
  right_inv y := by
    rcases y with ⟨y0, y1, y2, y3⟩
    exact Prod.ext (finAddMod_subMod _ _) (Prod.ext (finAddMod_subMod _ _)
      (Prod.ext (finAddMod_subMod _ _) (finAddMod_subMod _ _)))

private lemma stepSite4_siteShift4 {L T : ℕ} [NeZero L] [NeZero T]
    (x y : Site4 L T) (μ : Fin 4) :
    stepSite4 (siteShift4 x y) μ = siteShift4 x (stepSite4 y μ) := by
  fin_cases μ <;> simp [stepSite4, siteShift4, finSuccMod_finAddMod]

private lemma siteShift4_zero {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) :
    siteShift4 x ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T)) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  have h0 : ∀ {n : ℕ} [NeZero n] (a : Fin n), finAddMod 0 a = a := fun a => by
    ext; simp [finAddMod, Nat.mod_eq_of_lt a.isLt]
  exact Prod.ext (h0 x0) (Prod.ext (h0 x1) (Prod.ext (h0 x2) (h0 x3)))

theorem meanRect_eq_wilsonExpect4_originPlaqAvg (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    meanRect L L L T β =
      wilsonExpect4 L T β (fun U => originPlaqAvg (pullbackConfig (projPeriodic L T) U)) := by
  have hmean : meanRect L L L T β =
      wilsonExpectRect L L L T β (wilsonActionRect 1) /
        (6 * (L : ℝ) * (L : ℝ) * (L : ℝ) * (T : ℝ)) := by
    unfold meanRect
    split_ifs with h
    · rfl
    · exact absurd ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩ h
  rw [hmean, wilsonExpectRect_eq_wilsonExpect4]
  let originSite : Site4 L T := ((0 : Fin L), (0 : Fin L), (0 : Fin L), (0 : Fin T))
  have hproj0 : projPeriodic L T (0, 0, 0, 0) = originSite := by
    simp [projPeriodic, intModFin, originSite]
  have hpull : ∀ U : Config4 L T,
      originPlaqAvg (pullbackConfig (projPeriodic L T) U) =
        (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U originSite p.1 p.2) := by
    intro U
    unfold originPlaqAvg pullbackConfig plaquetteHol4
    refine congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    simp only [stepSite4_projPeriodic, hproj0]

  have hshift_eq : ∀ x : Site4 L T,
      (∫ U, (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) * wilsonWeight4 β U
          ∂configHaar4 L T) =
      ∫ U, (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) *
          wilsonWeight4 β U ∂configHaar4 L T := by
    intro x
    let σL : Link4 L T ≃ Link4 L T := (siteShift4 x).prodCongr (Equiv.refl (Fin 4))
    have hmp : MeasurePreserving (piEquiv σL) (configHaar4 L T) (configHaar4 L T) :=
      measurePreserving_piHaar_equiv σL
    rw [← hmp.integral_comp' (fun U => (∑ p ∈ plaqPairs4,
      SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) * wilsonWeight4 β U)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have hplaq : ∀ y μ ν, plaquetteHol4 (piEquiv σL U) y μ ν =
        plaquetteHol4 U (siteShift4 x y) μ ν := by
      intro y μ ν
      simp only [plaquetteHol4, piEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, σL,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, stepSite4_siteShift4]
    have hW : wilsonWeight4 β (piEquiv σL U) = wilsonWeight4 β U := by
      unfold wilsonWeight4 wilsonAction4
      congr 2
      simp_rw [hplaq]
      exact (siteShift4 x).sum_comp (fun y => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U y p.1 p.2))
    dsimp only
    rw [hW]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hplaq, siteShift4_zero]

  have hact_eq : (wilsonActionRect (a := L) (b := L) (c := L) (t := T) 1 : Config4 L T → ℝ) =
      fun U => ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
    funext U; simp only [wilsonActionRect, one_mul]; rfl
  have hcont_w : Continuous (wilsonWeight4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).rexp
  have hcont_site : ∀ x : Site4 L T, Continuous (fun U : Config4 L T =>
      (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) * wilsonWeight4 β U) := by
    intro x
    refine (continuous_finsetSum _ fun p _ => ?_).mul hcont_w
    exact SU2.continuous_normTrace.comp (continuous_plaquetteHolRect x p.1 p.2)
  have hint_sum : (∫ U, wilsonActionRect 1 U * wilsonWeight4 β U ∂configHaar4 L T) =
      ((L : ℝ) * (L : ℝ) * (L : ℝ) * (T : ℝ)) *
        ∫ U, (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) *
          wilsonWeight4 β U ∂configHaar4 L T := by
    have hre : (fun U : Config4 L T => wilsonActionRect (a := L) (b := L) (c := L) (t := T) 1 U *
        wilsonWeight4 β U) =
        fun U => ∑ x : Site4 L T,
          (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) * wilsonWeight4 β U := by
      funext U; rw [hact_eq, Finset.sum_mul]
    rw [hre, integral_finsetSum _ fun x _ => ci (hcont_site x)]
    simp_rw [hshift_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp only [Site4, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  unfold wilsonExpect4
  simp_rw [hpull]
  have hpull_int : (∫ U, ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
      SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) * wilsonWeight4 β U ∂configHaar4 L T) =
      (1 / 6 : ℝ) * ∫ U, (∑ p ∈ plaqPairs4,
        SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) * wilsonWeight4 β U ∂configHaar4 L T := by
    have hre : (fun U => ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4,
        SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) * wilsonWeight4 β U) =
        fun U => (1 / 6 : ℝ) * ((∑ p ∈ plaqPairs4,
          SU2.normTrace (plaquetteHol4 U originSite p.1 p.2)) * wilsonWeight4 β U) := by
      funext U; ring
    rw [hre, integral_const_mul]
  rw [hint_sum, hpull_int]
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  field_simp [hL, hT]

theorem wilson_mean_eq_meanRect (L : ℕ) [NeZero L] (β : ℝ) :
    ThermalBridge.Wilson.mean L β = meanRect L L L L β := by
  have h1 : ThermalBridge.Wilson.mean L β =
      wilsonExpect4 L L β (wilsonAction4 1) / (6 * (L : ℝ) ^ 4) := by
    unfold ThermalBridge.Wilson.mean
    split_ifs
    rfl
  have h2 : meanRect L L L L β =
      wilsonExpectRect L L L L β (wilsonActionRect 1) /
        (6 * (L : ℝ) * (L : ℝ) * (L : ℝ) * (L : ℝ)) := by
    unfold meanRect
    split_ifs with h
    · rfl
    · exact absurd ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩ h
  rw [h1, h2, wilsonExpectRect_eq_wilsonExpect4]
  have hact : (wilsonAction4 (L := L) (T := L) 1 : Config4 L L → ℝ) = wilsonActionRect 1 := rfl
  rw [hact]
  congr 1; ring

def strongCouplingConst : ℝ := 4 * (Fintype.card (CubeLink 1) : ℝ)

lemma strongCouplingConst_pos : 0 < strongCouplingConst := by
  unfold strongCouplingConst
  have : Nonempty (CubeLink 1) := ⟨((⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩), 0)⟩
  have hc : 0 < Fintype.card (CubeLink 1) := Fintype.card_pos
  positivity

theorem meanRect_diff_strong_coupling
    {L₁ T₁ L₂ T₂ K : ℕ} [NeZero L₁] [NeZero T₁] [NeZero L₂] [NeZero T₂]
    (hK : 2 ≤ K) (hL₁ : 2 * K + 1 ≤ L₁) (hT₁ : 2 * K + 1 ≤ T₁)
    (hL₂ : 2 * K + 1 ≤ L₂) (hT₂ : 2 * K + 1 ≤ T₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 72) :
    |meanRect L₁ L₁ L₁ T₁ x - meanRect L₂ L₂ L₂ T₂ x| ≤
      strongCouplingConst * (72 * x) ^ (K - 1) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  ·

    have hlim_lhs : Tendsto (fun u => |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |meanRect L₁ L₁ L₁ T₁ 0 - meanRect L₂ L₂ L₂ T₂ 0|) :=
      (((meanRect_cont L₁ L₁ L₁ T₁).sub (meanRect_cont L₂ L₂ L₂ T₂)).abs.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun u : ℝ => strongCouplingConst * (72 * u) ^ (K - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (strongCouplingConst * (72 * 0) ^ (K - 1))) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).pow (K - 1))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 72)] with u hu
    have h1 := wilsonPeriodic_cube_comparison L₁ T₁ hu.1 hu.2 (by omega : 1 < K) hL₁ hT₁
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    have h2 := wilsonPeriodic_cube_comparison L₂ T₂ hu.1 hu.2 (by omega : 1 < K) hL₂ hT₂
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    rw [← meanRect_eq_wilsonExpect4_originPlaqAvg] at h1 h2
    have hexp : Real.exp (-(-Real.log (72 * u)) * ((K : ℝ) - (1 : ℕ))) = (72 * u) ^ (K - 1) := by
      have hcast : ((K : ℝ) - (1 : ℕ)) = ((K - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [neg_neg, hcast, mul_comm, Real.exp_natCast_mul, Real.exp_log (mul_pos (by norm_num) hu.1)]
    rw [hexp, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h1 h2
    have htri : |meanRect L₁ L₁ L₁ T₁ u - meanRect L₂ L₂ L₂ T₂ u| ≤
        |meanRect L₁ L₁ L₁ T₁ u - wilsonCubeExpect K u originPlaqAvg| +
        |meanRect L₂ L₂ L₂ T₂ u - wilsonCubeExpect K u originPlaqAvg| := by
      have := abs_sub_le (meanRect L₁ L₁ L₁ T₁ u) (wilsonCubeExpect K u originPlaqAvg)
        (meanRect L₂ L₂ L₂ T₂ u)
      rwa [abs_sub_comm (wilsonCubeExpect K u originPlaqAvg)] at this
    unfold strongCouplingConst
    linarith
  · have h1 := wilsonPeriodic_cube_comparison L₁ T₁ hx_pos hx (by omega : 1 < K) hL₁ hT₁
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    have h2 := wilsonPeriodic_cube_comparison L₂ T₂ hx_pos hx (by omega : 1 < K) hL₂ hT₂
      measurable_originPlaqAvg abs_originPlaqAvg_le_one originPlaqAvg_dep_one
    rw [← meanRect_eq_wilsonExpect4_originPlaqAvg] at h1 h2
    have hexp : Real.exp (-(-Real.log (72 * x)) * ((K : ℝ) - (1 : ℕ))) = (72 * x) ^ (K - 1) := by
      have hcast : ((K : ℝ) - (1 : ℕ)) = ((K - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [neg_neg, hcast, mul_comm, Real.exp_natCast_mul, Real.exp_log (mul_pos (by norm_num) hx_pos)]
    rw [hexp, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h1 h2
    have htri : |meanRect L₁ L₁ L₁ T₁ x - meanRect L₂ L₂ L₂ T₂ x| ≤
        |meanRect L₁ L₁ L₁ T₁ x - wilsonCubeExpect K x originPlaqAvg| +
        |meanRect L₂ L₂ L₂ T₂ x - wilsonCubeExpect K x originPlaqAvg| := by
      have := abs_sub_le (meanRect L₁ L₁ L₁ T₁ x) (wilsonCubeExpect K x originPlaqAvg)
        (meanRect L₂ L₂ L₂ T₂ x)
      rwa [abs_sub_comm (wilsonCubeExpect K x originPlaqAvg)] at this
    unfold strongCouplingConst
    linarith

theorem rectDefect_le_strong_coupling {t : ℕ} (ht : 5 ≤ t) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    rectDefect t β ≤ 324 * (t : ℝ) ^ 4 * strongCouplingConst * β * (72 * β) ^ ((t - 1) / 2 - 1) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero (3 * t) := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [← rectDefect_identity t β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) ≤
      strongCouplingConst * (72 * β) ^ ((t - 1) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x ≤
          strongCouplingConst * (72 * β) ^ ((t - 1) / 2 - 1) := by
      intro x hx
      refine (le_abs_self _).trans ?_
      have hdiff := meanRect_diff_strong_coupling (L₁ := 3 * t) (T₁ := t)
        (L₂ := 3 * t) (T₂ := 2 * t) (K := (t - 1) / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans_lt hβ)
      refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ strongCouplingConst_pos.le)
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hx.1) (by linarith [hx.2]) _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((meanRect_cont _ _ _ _).sub (meanRect_cont _ _ _ _)).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 324 * (t : ℝ) ^ 4)
  linarith

theorem wilson_P_le_strong_coupling {L : ℕ} (hL : 5 ≤ L) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    ThermalBridge.Wilson.P L β ≤
      486 * (L : ℝ) ^ 4 * strongCouplingConst * β * (72 * β) ^ ((L - 1) / 2 - 1) := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero (3 * L) := ⟨by omega⟩
  rw [← ThermalBridge.Wilson.identity L β]
  have hbound_int : (∫ x in (0 : ℝ)..β,
      ThermalBridge.Wilson.mean L x - ThermalBridge.Wilson.mean (3 * L) x) ≤
      strongCouplingConst * (72 * β) ^ ((L - 1) / 2 - 1) * β := by
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) β,
        ThermalBridge.Wilson.mean L x - ThermalBridge.Wilson.mean (3 * L) x ≤
          strongCouplingConst * (72 * β) ^ ((L - 1) / 2 - 1) := by
      intro x hx
      rw [wilson_mean_eq_meanRect, wilson_mean_eq_meanRect]
      refine (le_abs_self _).trans ?_
      have hdiff := meanRect_diff_strong_coupling (L₁ := L) (T₁ := L)
        (L₂ := 3 * L) (T₂ := 3 * L) (K := (L - 1) / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx.1 (hx.2.trans_lt hβ)
      refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ strongCouplingConst_pos.le)
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hx.1) (by linarith [hx.2]) _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hβ0
      (((ThermalBridge.Wilson.mean_cont L).sub
        (ThermalBridge.Wilson.mean_cont (3 * L))).intervalIntegrable 0 β)
      (continuous_const.intervalIntegrable 0 β) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β] at hmono
    exact hmono
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 486 * (L : ℝ) ^ 4)
  linarith

private lemma tendsto_poly_geom_decay {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * r ^ ((n - 1) / 2 - 1)) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hpos : 0 < (n - 1) / 2 - 1 := by omega
    rw [zero_pow hpos.ne', mul_zero]
  · let q : ℝ := Real.sqrt r
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hr_pos
    have hq_lt : q < 1 := by
      have : q ^ 2 = r := Real.sq_sqrt hr0
      nlinarith [sq_nonneg (q - 1)]
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * q ^ n) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 4 hq_pos.le hq_lt
    have hlim_scaled : Tendsto (fun n : ℕ => (r⁻¹ ^ 2) * ((n : ℝ) ^ 4 * q ^ n)) atTop (nhds 0) := by
      simpa only [mul_zero] using hlim.const_mul (r⁻¹ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim_scaled
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hpow : r ^ ((n - 1) / 2 - 1) ≤ r⁻¹ ^ 2 * q ^ n := by
      have hsq : r = q ^ 2 := (Real.sq_sqrt hr0).symm
      have h2k : n ≤ 2 * ((n - 1) / 2 - 1) + 4 := by omega
      have h1 : q ^ (2 * ((n - 1) / 2 - 1) + 4) ≤ q ^ n :=
        pow_le_pow_of_le_one hq_pos.le hq_lt.le h2k
      have h2 : q ^ (2 * ((n - 1) / 2 - 1) + 4) = r ^ 2 * r ^ ((n - 1) / 2 - 1) := by
        rw [pow_add, pow_mul, ← hsq, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← hsq]; ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r⁻¹ ^ 2)
      have hcancel : r⁻¹ ^ 2 * (r ^ 2 * r ^ ((n - 1) / 2 - 1)) = r ^ ((n - 1) / 2 - 1) := by
        field_simp [hr_pos.ne']
      linarith
    have h4 := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
    linarith

theorem wilson_strong_coupling_defect {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → rectDefect t β ≤ 1 / 1000 := by
  have hlim : Tendsto (fun t : ℕ =>
      324 * strongCouplingConst * β * ((t : ℝ) ^ 4 * (72 * β) ^ ((t - 1) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_poly_geom_decay (by positivity : 0 ≤ 72 * β) (by linarith)).const_mul
      (324 * strongCouplingConst * β)
  have hev : ∀ᶠ t : ℕ in atTop,
      324 * strongCouplingConst * β * ((t : ℝ) ^ 4 * (72 * β) ^ ((t - 1) / 2 - 1)) < 1 / 1000 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 5 N, le_trans (by decide) (le_max_left 5 N), fun t ht => ?_⟩
  have ht5 : 5 ≤ t := le_trans (le_max_left 5 N) ht
  have htN : N ≤ t := le_trans (le_max_right 5 N) ht
  have h1 := rectDefect_le_strong_coupling ht5 hβ0 hβ
  have h2 := (hN t htN).le
  linarith

theorem wilson_strong_coupling_pressure {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ThermalBridge.Wilson.P L β ≤ 3 / 2000 := by
  have hlim : Tendsto (fun L : ℕ =>
      486 * strongCouplingConst * β * ((L : ℝ) ^ 4 * (72 * β) ^ ((L - 1) / 2 - 1)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_poly_geom_decay (by positivity : 0 ≤ 72 * β) (by linarith)).const_mul
      (486 * strongCouplingConst * β)
  have hev : ∀ᶠ L : ℕ in atTop,
      486 * strongCouplingConst * β * ((L : ℝ) ^ 4 * (72 * β) ^ ((L - 1) / 2 - 1)) < 3 / 2000 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2000))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 5 N, le_trans (by decide) (le_max_left 5 N), fun L hL => ?_⟩
  have hL5 : 5 ≤ L := le_trans (le_max_left 5 N) hL
  have hLN : N ≤ L := le_trans (le_max_right 5 N) hL
  have h1 := wilson_P_le_strong_coupling hL5 hβ0 hβ
  have h2 := (hN L hLN).le
  linarith

theorem wilson_strong_coupling_control {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / (72 * Real.exp 3)) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (C : ℝ) (v : ℝ → ℝ),
      ThermalBridge.Wilson.Control L β C v := by
  have hexp3_gt : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hβ_lt : β < 1 / 72 := by
    have h1 : 1 / (72 * Real.exp 3) < 1 / 72 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hβ.trans_lt h1

  have hlim : Tendsto (fun L : ℕ =>
      (486 * strongCouplingConst * β * Real.exp 6) * ((L : ℝ) ^ 4 * (Real.exp (-(1 / 2 : ℝ))) ^ L))
      atTop (nhds 0) := by
    have hq_pos : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
    have hq_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simpa [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 4 hq_pos hq_lt).const_mul _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max 5 N, le_trans (by decide) (le_max_left 5 N), fun L hL C v x hx hwin => ?_⟩
  have hL5 : 5 ≤ L := le_trans (le_max_left 5 N) hL
  have hLN : N ≤ L := le_trans (le_max_right 5 N) hL
  have hx0 : 0 ≤ x := hx.1.le
  have hxβ : x ≤ β := hx.2.le
  have hP := wilson_P_le_strong_coupling hL5 hx0 (hxβ.trans_lt hβ_lt)
  have h72x : 72 * x ≤ Real.exp (-3) := by
    rw [Real.exp_neg]
    have h1 : 72 * x ≤ 72 * (1 / (72 * Real.exp 3)) := by linarith
    have h2 : 72 * (1 / (72 * Real.exp 3)) = (Real.exp 3)⁻¹ := by
      field_simp [(Real.exp_pos 3).ne']
    linarith
  have hpow : (72 * x) ^ ((L - 1) / 2 - 1) ≤ Real.exp 6 * (Real.exp (-(1 / 2 : ℝ))) ^ L * Real.exp (-(L : ℝ)) := by
    have h1 : (72 * x) ^ ((L - 1) / 2 - 1) ≤ (Real.exp (-3)) ^ ((L - 1) / 2 - 1) :=
      pow_le_pow_left₀ (by positivity) h72x _
    rw [← Real.exp_natCast_mul] at h1
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hdiv : (L : ℝ) - 4 ≤ 2 * (((L - 1) / 2 - 1 : ℕ) : ℝ) := by
      have hnat : L ≤ 2 * ((L - 1) / 2 - 1) + 4 := by omega
      have hcast : (L : ℝ) ≤ 2 * (((L - 1) / 2 - 1 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    linarith
  have hPle : ThermalBridge.Wilson.P L x ≤ Real.exp (-(L : ℝ)) := by
    have hstep1 : 486 * (L : ℝ) ^ 4 * strongCouplingConst * x * (72 * x) ^ ((L - 1) / 2 - 1) ≤
        (486 * strongCouplingConst * β * Real.exp 6) *
          ((L : ℝ) ^ 4 * (Real.exp (-(1 / 2 : ℝ))) ^ L) * Real.exp (-(L : ℝ)) := by
      have hxs : 486 * (L : ℝ) ^ 4 * strongCouplingConst * x ≤
          486 * (L : ℝ) ^ 4 * strongCouplingConst * β := by
        have hnn : 0 ≤ 486 * (L : ℝ) ^ 4 * strongCouplingConst := by
          have := strongCouplingConst_pos; positivity
        exact mul_le_mul_of_nonneg_left hxβ hnn
      have hmul := mul_le_mul hxs hpow (by positivity) (by
        have := strongCouplingConst_pos; positivity)
      linarith
    have hsmall : (486 * strongCouplingConst * β * Real.exp 6) *
        ((L : ℝ) ^ 4 * (Real.exp (-(1 / 2 : ℝ))) ^ L) ≤ 1 := (hN L hLN).le
    have hstep2 := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-(L : ℝ))).le
    rw [one_mul] at hstep2
    exact (hP.trans hstep1).trans hstep2
  exact absurd hwin.1 (not_lt.mpr hPle)

theorem wilson_strong_coupling_volume_gap {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn => ?_⟩
  exact wilson_transferGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl)

theorem wilson_strong_coupling_fluxSector_gap {β a_time : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t₀, ht₀, hdef⟩ := wilson_strong_coupling_defect hβ0 hβ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  refine ⟨3 * t₀, by omega, Real.log (125 / 98) / ((t₀ : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos ht₀_pos ha), fun n hn e he => ?_⟩
  exact wilson_fluxSectorGap_of_defect ht₀ hn hβ0 ha (hdef t₀ le_rfl) e he

end YMMassGap.VolumeGap
end
