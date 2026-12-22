module

public import Gromov.Quantum.RigidityFeedback.TraceFeedbackODE
public import MassGap.QuantumRigidity.GeneralVacuum
public import MassGap.Final
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Real Filter Topology MeasureTheory
open YMMassGap.Bending YMMassGap.Response YMMassGap.Crossing YMMassGap.Vacuum
open YMMassGap.QuantumRigidity
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

namespace YMMassGap.QuantumRigidity.ReciprocalRigidity

def spectralVar (S : Spectrum) (t : ℝ) : ℝ :=
  second S t / S.D t - (S.M t) ^ 2

def relFlex (S : Spectrum) (t : ℝ) : ℝ :=
  spectralVar S t / (S.M t) ^ 2

def infAngularRigidity (S : Spectrum) (t : ℝ) : ℝ :=
  S.M t / (2 * Real.sqrt (spectralVar S t))

section SpectrumReciprocal

variable {S : Spectrum}

private lemma weightedLaw_excited (h : S.Excited) : (weightedLaw S h).Excited :=
  (withDensity_absolutelyContinuous _ _).ae_le h

private lemma weightedLaw_D_eq (h : S.Excited) (t : ℝ) :
    (weightedLaw S h).D t = S.N t := by
  unfold Spectrum.D Spectrum.N
  exact weighted_integral h (fun E => exp (-t * E))

private lemma weightedLaw_N_eq (h : S.Excited) (t : ℝ) :
    (weightedLaw S h).N t = second S t := by
  unfold Spectrum.N second
  exact weighted_integral h (fun E => E * exp (-t * E))

theorem N_pos_of_excited (h : S.Excited) {t : ℝ} (ht : S.cut < t) : 0 < S.N t := by
  rw [← weightedLaw_D_eq h]
  exact (weightedLaw S h).pos ht

theorem M_pos_of_excited (h : S.Excited) {t : ℝ} (ht : S.cut < t) : 0 < S.M t :=
  div_pos (N_pos_of_excited h ht) (S.pos ht)

theorem N_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt S.N (-second S t) t := by
  have hd := (weightedLaw S h).deriv ht
  have hD : (weightedLaw S h).D = S.N := funext (weightedLaw_D_eq h)
  rw [hD, weightedLaw_N_eq h] at hd
  exact hd

theorem second_continuousOn (h : S.Excited) : ContinuousOn (second S) (Ioi S.cut) := by
  let S2 := weightedLaw (weightedLaw S h) (weightedLaw_excited h)
  have hS2D : ∀ t, S2.D t = second S t := fun t => by
    rw [weightedLaw_D_eq (weightedLaw_excited h) t, weightedLaw_N_eq h t]
  have hEq : second S = S2.D := funext fun t => (hS2D t).symm
  rw [hEq]
  intro t ht
  exact (S2.deriv ht).continuousAt.continuousWithinAt

theorem spectralVar_nonneg (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    0 ≤ spectralVar S t := by
  have hD : 0 < S.D t := S.pos ht
  have hM : S.M t * S.D t = S.N t := S.mul_mean ht
  have hint0 : Integrable (fun E => exp (-t * E)) S.μ := S.finite t ht
  have hint1 : Integrable (fun E => E * exp (-t * E)) S.μ := S.moment ht
  have hint2 : Integrable (fun E => E * (E * exp (-t * E))) S.μ := by
    have hm := (weightedLaw S h).moment ht
    have hm' := (integrable_withDensity_iff_integrable_smul'
      ENNReal.continuous_ofReal.measurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hm
    refine hm'.congr ?_
    filter_upwards [h] with E hE
    rw [ENNReal.toReal_ofReal hE.le, smul_eq_mul]
  have hsq_nonneg : 0 ≤ ∫ E, (E - S.M t) ^ 2 * exp (-t * E) ∂S.μ :=
    integral_nonneg fun E => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hexp : ∫ E, (E - S.M t) ^ 2 * exp (-t * E) ∂S.μ =
      second S t - 2 * S.M t * S.N t + (S.M t) ^ 2 * S.D t := by
    have hsplit : (fun E => (E - S.M t) ^ 2 * exp (-t * E)) =
        fun E => (E * (E * exp (-t * E)) - (2 * S.M t) * (E * exp (-t * E))) +
          ((S.M t) ^ 2 * exp (-t * E)) := by
      funext E; ring
    have h1 : Integrable (fun E => (2 * S.M t) * (E * exp (-t * E))) S.μ := hint1.const_mul _
    have h2 : Integrable (fun E => (S.M t) ^ 2 * exp (-t * E)) S.μ := hint0.const_mul _
    have h12 : Integrable (fun E => E * (E * exp (-t * E)) -
        (2 * S.M t) * (E * exp (-t * E))) S.μ := hint2.sub h1
    rw [hsplit, integral_add h12 h2, integral_sub hint2 h1,
      integral_const_mul, integral_const_mul]
    rfl
  rw [hexp, ← hM] at hsq_nonneg
  unfold spectralVar
  rw [sub_nonneg, le_div_iff₀ hD]
  linarith

theorem M_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt S.M (-spectralVar S t) t := by
  have hD : S.D t ≠ 0 := (S.pos ht).ne'
  have hd := (N_hasDerivAt h ht).div (S.deriv ht) hD
  change HasDerivAt (fun s => S.N s / S.D s) _ t
  convert hd using 1
  unfold spectralVar Spectrum.M
  field_simp [hD]
  ring

theorem inv_M_hasDerivAt (h : S.Excited) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt (fun s => 1 / S.M s) (relFlex S t) t := by
  have hM : S.M t ≠ 0 := (M_pos_of_excited h ht).ne'
  have hd := (hasDerivAt_const t (1 : ℝ)).div (M_hasDerivAt h ht) hM
  convert hd using 1
  unfold relFlex
  field_simp [hM]
  ring

theorem relFlex_eq_inv_four_sq_infAngularRigidity (h : S.Excited) {t : ℝ} (ht : S.cut < t)
    (hv : 0 < spectralVar S t) :
    relFlex S t = 1 / (4 * (infAngularRigidity S t) ^ 2) := by
  have hM : 0 < S.M t := M_pos_of_excited h ht
  unfold relFlex infAngularRigidity
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
  field_simp [hM.ne', hv.ne']
  ring

theorem relFlex_continuousOn (h : S.Excited) : ContinuousOn (relFlex S) (Ioi S.cut) := by
  have hD_cont : ContinuousOn S.D (Ioi S.cut) := fun t ht => (S.deriv ht).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn S.M (Ioi S.cut) := fun t ht => (M_hasDerivAt h ht).continuousAt.continuousWithinAt
  have hvar_cont : ContinuousOn (spectralVar S) (Ioi S.cut) :=
    ((second_continuousOn h).div hD_cont fun t ht => (S.pos ht).ne').sub (hM_cont.pow 2)
  exact hvar_cont.div (hM_cont.pow 2) fun t ht => (sq_pos_of_pos (M_pos_of_excited h ht)).ne'

theorem reciprocal_conservation_law (h : S.Excited) {T u : ℝ} (hT : S.cut < T) (hTu : T ≤ u) :
    1 / S.M u - 1 / S.M T = ∫ t in T..u, relFlex S t := by
  have hsub : Icc T u ⊆ Ioi S.cut := fun t ht => lt_of_lt_of_le hT ht.1
  have hcont_inv : ContinuousOn (fun s => 1 / S.M s) (Icc T u) :=
    fun t ht => (inv_M_hasDerivAt h (hsub ht)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (relFlex S) volume T u :=
    ((relFlex_continuousOn h).mono hsub).intervalIntegrable_of_Icc hTu
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTu hcont_inv
    (fun t ht => inv_M_hasDerivAt h (hsub (Ioo_subset_Icc_self ht))) hint).symm

theorem reciprocal_gap_lower (h : S.Excited) {T I : ℝ} (hT : S.cut < T) (hI : 0 ≤ I)
    (hbdd : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    0 < (1 / S.M T + I)⁻¹ ∧ (1 / S.M T + I)⁻¹ ≤ S.edge := by
  have hMT : 0 < S.M T := M_pos_of_excited h hT
  have hden : 0 < 1 / S.M T + I := by positivity
  refine ⟨inv_pos.mpr hden, ?_⟩
  refine ge_of_tendsto S.mean_limit ?_
  filter_upwards [eventually_ge_atTop T] with u hu
  have hMu : 0 < S.M u := M_pos_of_excited h (lt_of_lt_of_le hT hu)
  have hlaw := reciprocal_conservation_law h hT hu
  have hle : 1 / S.M u ≤ 1 / S.M T + I := by linarith [hbdd u hu]
  rw [one_div] at hle
  calc
    (1 / S.M T + I)⁻¹ ≤ (S.M u)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hMu) hle
    _ = S.M u := inv_inv (S.M u)

theorem reciprocal_integral_tendsto (h : S.Excited) {T : ℝ} (hT : S.cut < T)
    (hedge : 0 < S.edge) :
    Tendsto (fun u => ∫ t in T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M T)) := by
  have hlim : Tendsto (fun u => 1 / S.M u - 1 / S.M T) atTop (𝓝 (1 / S.edge - 1 / S.M T)) :=
    (tendsto_const_nhds.div S.mean_limit hedge.ne').sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop T] with u hu
  exact reciprocal_conservation_law h hT hu

theorem reciprocal_gap_iff (h : S.Excited) {T : ℝ} (hT : S.cut < T) :
    0 < S.edge ↔ ∃ I : ℝ, ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I := by
  constructor
  · intro hedge
    refine ⟨1 / S.edge - 1 / S.M T, fun u hu => ?_⟩
    rw [← reciprocal_conservation_law h hT hu]
    have hle : S.edge ≤ S.M u := S.le_mean (lt_of_lt_of_le hT hu)
    have hinv : 1 / S.M u ≤ 1 / S.edge := one_div_le_one_div_of_le hedge hle
    linarith
  · rintro ⟨I, hI⟩
    have hI0 : 0 ≤ I := by
      have := hI T le_rfl
      simpa using this
    obtain ⟨hpos, hle⟩ := reciprocal_gap_lower h hT hI0 hI
    exact lt_of_lt_of_le hpos hle

end SpectrumReciprocal

theorem reciprocal_ode_trapping {f R : ℝ → ℝ} {T I : ℝ}
    (hT : 0 < T) (hfT : 0 < f T) (hI : 0 ≤ I)
    (hderiv : ∀ t ≥ T, HasDerivAt f ((f t - R t) / t) t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < f s) →
      IntervalIntegrable (fun t => R t / f t ^ 2) volume T u ∧
      ∫ t in T..u, R t / f t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < f t) ∧
    (∀ t ≥ T, t / (T / f T + I) ≤ f t) := by
  have hden_pos : 0 < T / f T + I := by positivity

  have hstep : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < f s) → u / (T / f T + I) ≤ f u := by
    intro u hTu hpos
    have hq_deriv : ∀ s ∈ Icc T u, HasDerivAt (fun r => r / f r) (R s / f s ^ 2) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hT hs.1
      have hfs : f s ≠ 0 := (hpos s hs).ne'
      have hd := (hasDerivAt_id' s).div (hderiv s hs.1) hfs
      convert hd using 1
      field_simp [hs_pos.ne', hfs]
      ring
    have hcont : ContinuousOn (fun r => r / f r) (Icc T u) :=
      fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨hint, hle⟩ := hInt u hTu hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTu hcont
      (fun s hs => hq_deriv s (Ioo_subset_Icc_self hs)) hint
    have hbound : u / f u ≤ T / f T + I := by linarith
    have hfu_pos : 0 < f u := hpos u ⟨hTu, le_rfl⟩
    have hu_pos : 0 < u := lt_of_lt_of_le hT hTu
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hbound hfu_pos.le
    rw [div_mul_cancel₀ _ hfu_pos.ne'] at hmul
    linarith

  have hpos_all : ∀ t ≥ T, 0 < f t := by
    intro t₁ ht₁
    by_contra hle
    push Not at hle
    let Sset : Set ℝ := {s ∈ Icc T t₁ | ∀ u ∈ Icc T s, 0 < f u}
    have hT_mem : T ∈ Sset := ⟨⟨le_rfl, ht₁⟩, fun u hu => by
      have : u = T := le_antisymm hu.2 hu.1
      rw [this]; exact hfT⟩
    have hS_bdd : BddAbove Sset := ⟨t₁, fun s hs => hs.1.2⟩
    let t_star : ℝ := sSup Sset
    have hT_le_ts : T ≤ t_star := le_csSup hS_bdd hT_mem
    have hts_le_t1 : t_star ≤ t₁ := csSup_le ⟨T, hT_mem⟩ (fun s hs => hs.1.2)
    have hpos_lt : ∀ u, T ≤ u → u < t_star → 0 < f u := by
      intro u hTu huts
      obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨T, hT_mem⟩ huts
      exact hs.2 u ⟨hTu, hus.le⟩

    let c₀ : ℝ := T / (T / f T + I)
    have hc₀_pos : 0 < c₀ := div_pos hT hden_pos
    have hfloor_lt : ∀ u, T ≤ u → u < t_star → c₀ ≤ f u := by
      intro u hTu huts
      have hfu := hstep u hTu fun s hs => hpos_lt s hs.1 (lt_of_le_of_lt hs.2 huts)
      have hTu_div : c₀ ≤ u / (T / f T + I) :=
        div_le_div_of_nonneg_right hTu hden_pos.le
      exact hTu_div.trans hfu

    have hpos_ts : 0 < f t_star := by
      rcases eq_or_lt_of_le hT_le_ts with hEq | hLt
      · rw [← hEq]; exact hfT
      · have hlim : Tendsto f (𝓝[<] t_star) (𝓝 (f t_star)) :=
          (hderiv t_star hT_le_ts).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hge : c₀ ≤ f t_star := by
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hLt] with u hu
          exact hfloor_lt u hu.1.le hu.2
        exact lt_of_lt_of_le hc₀_pos hge
    have hts_lt_t1 : t_star < t₁ :=
      lt_of_le_of_ne hts_le_t1 fun hEq => by linarith [hEq ▸ hpos_ts]

    have hcont_ts : ContinuousAt f t_star := (hderiv t_star hT_le_ts).continuousAt
    have hev : ∀ᶠ u in 𝓝 t_star, 0 < f u := hcont_ts.eventually (lt_mem_nhds hpos_ts)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₁ : ℝ := min t₁ (t_star + δ / 2)
    have hts_lt_s1 : t_star < s₁ := lt_min hts_lt_t1 (by linarith)
    have hs1_mem : s₁ ∈ Sset := by
      refine ⟨⟨hT_le_ts.trans hts_lt_s1.le, min_le_left _ _⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u t_star with h1 | rfl | h3
      · exact hpos_lt u hu.1 h1
      · exact hpos_ts
      · have hdist : dist u t_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h3)]
          have hu_le : u ≤ t_star + δ / 2 := hu.2.trans (min_le_right _ _)
          linarith
        exact hδ hdist
    exact (not_le_of_gt hts_lt_s1) (le_csSup hS_bdd hs1_mem)
  exact ⟨hpos_all, fun t ht => hstep t ht fun s hs => hpos_all s hs.1⟩

theorem total_stress_reciprocal_rigidity {D D1 D2 K F : ℝ → ℝ} {T₀ T I : ℝ}
    (h : TotalStressData D D1 D2 K T₀) (hT₀ : T₀ < T)
    (hxT : 0 < TotalStressData.x D D1 T) (hI : 0 ≤ I)
    (hF_ge : ∀ t ≥ T, TotalStressData.V D D1 D2 t - 6 ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TotalStressData.x D D1 s) →
      IntervalIntegrable (fun t => (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TotalStressData.x D D1 t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TotalStressData.x D D1 t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < TotalStressData.x D D1 t) ∧
    (∀ t ≥ T, t / (T / TotalStressData.x D D1 T + I) ≤ TotalStressData.x D D1 t) ∧
    (∀ Γ : ℝ,
      Tendsto (fun t => TotalStressData.x D D1 t / t) atTop (𝓝 Γ) →
      0 < (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ∧
      (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TotalStressData.x D D1)
      ((TotalStressData.x D D1 t - (TotalStressData.V D D1 D2 t - 6)) / t) t := by
    intro t ht
    convert h.x_feedback_ode (lt_of_lt_of_le hT₀ ht) using 1
    ring
  have hInt_R : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TotalStressData.x D D1 s) →
      IntervalIntegrable (fun t => (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2) volume T u ∧
      ∫ t in T..u, (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2 ≤ I := by
    intro u hTu hpos
    obtain ⟨h1, h2, hle⟩ := hInt u hTu hpos
    refine ⟨h1, le_trans ?_ hle⟩
    refine intervalIntegral.integral_mono_on hTu h1 h2 fun t ht => ?_
    exact div_le_div_of_nonneg_right (hF_ge t ht.1) (sq_nonneg _)
  obtain ⟨hpos, hlin⟩ := reciprocal_ode_trapping hT_pos hxT hI hderiv hInt_R
  refine ⟨hpos, hlin, fun Γ hlim => ?_⟩
  have hden : 0 < T / TotalStressData.x D D1 T + I := by positivity
  have hslope_eq : (TotalStressData.x D D1 T / T) /
      (1 + (TotalStressData.x D D1 T / T) * I) = (T / TotalStressData.x D D1 T + I)⁻¹ := by
    field_simp [hT_pos.ne', hxT.ne', hden.ne']
  rw [hslope_eq]
  refine ⟨inv_pos.mpr hden, ge_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  rw [le_div_iff₀ ht_pos]
  have := hlin t ht
  simpa [div_eq_mul_inv, mul_comm] using this

theorem trace_feedback_reciprocal_rigidity {D C X J F : ℝ → ℝ} {T₀ T I_A : ℝ}
    (h : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hAT : 0 < TraceFeedbackData.A D C T) (hI : 0 ≤ I_A)
    (hF_ge : ∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TraceFeedbackData.A D C t ^ 2 ≤ I_A) :
    (∀ t ≥ T, 0 < TraceFeedbackData.A D C t) ∧
    (∀ t ≥ T, t / (T / TraceFeedbackData.A D C T + I_A) ≤ TraceFeedbackData.A D C t) ∧
    (∀ Γ : ℝ,
      (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
        TraceFeedbackData.Y D C J t - 6) →
      Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 Γ) →
      0 < (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ∧
      (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TraceFeedbackData.A D C)
      ((TraceFeedbackData.A D C t - TraceFeedbackData.L D C X J t) / t) t := by
    intro t ht
    convert h.trace_feedback_ode (lt_of_lt_of_le hT₀ ht) using 1
    unfold TraceFeedbackData.L; ring
  have hInt_L : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2 ≤ I_A := by
    intro u hTu hpos
    obtain ⟨h1, h2, hle⟩ := hInt u hTu hpos
    refine ⟨h1, le_trans ?_ hle⟩
    refine intervalIntegral.integral_mono_on hTu h1 h2 fun t ht => ?_
    exact div_le_div_of_nonneg_right (hF_ge t ht.1) (sq_nonneg _)
  obtain ⟨hpos, hlin⟩ := reciprocal_ode_trapping hT_pos hAT hI hderiv hInt_L
  refine ⟨hpos, hlin, fun Γ hrel hlim => ?_⟩
  have hden : 0 < T / TraceFeedbackData.A D C T + I_A := by positivity
  have hslope_eq : (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
      (1 + (TraceFeedbackData.A D C T / T) * I_A) =
      (5 / 3 : ℝ) * (T / TraceFeedbackData.A D C T + I_A)⁻¹ := by
    field_simp [hT_pos.ne', hAT.ne', hden.ne']
  rw [hslope_eq]
  refine ⟨by positivity, ge_of_tendsto hlim ?_⟩
  filter_upwards [hrel, eventually_ge_atTop T] with t hrt ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  rw [le_div_iff₀ ht_pos]
  have hA := hlin t ht
  have h53 : (5 / 3 : ℝ) * (t / (T / TraceFeedbackData.A D C T + I_A)) ≤
      (5 / 3 : ℝ) * TraceFeedbackData.A D C t :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have heq : (5 / 3 : ℝ) * (T / TraceFeedbackData.A D C T + I_A)⁻¹ * t =
      (5 / 3 : ℝ) * (t / (T / TraceFeedbackData.A D C T + I_A)) := by ring
  linarith

theorem inverse_sqrt_reciprocal_diverges {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    let M : ℝ → ℝ := fun t => Real.sqrt (a / t)
    let Var : ℝ → ℝ := fun t => Real.sqrt (a / t) / (2 * t)
    (∀ t > 0, HasDerivAt M (-Var t) t) ∧
    (∀ t > 0, Var t / (M t) ^ 2 = 1 / (2 * Real.sqrt a * Real.sqrt t)) ∧
    Tendsto (fun t => Var t / (M t) ^ 2) atTop (𝓝 0) ∧
    (∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (Real.sqrt u - Real.sqrt T) / Real.sqrt a) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop ∧
    Tendsto M atTop (𝓝 0) := by
  intro M Var
  have hMd : ∀ t > 0, HasDerivAt M (-Var t) t := by
    intro t ht
    have hdiv : HasDerivAt (fun s => a / s) (-a / t ^ 2) t := by
      have hd := (hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne'
      convert hd using 1; ring
    have hat : 0 < a / t := div_pos ha ht
    have hsq := hdiv.sqrt hat.ne'
    convert hsq using 1
    dsimp [Var]
    have hsqa : Real.sqrt (a / t) ^ 2 = a / t := Real.sq_sqrt hat.le
    have hsq_pos : 0 < Real.sqrt (a / t) := Real.sqrt_pos.mpr hat
    field_simp [ht.ne', hsq_pos.ne']
    rw [hsqa, mul_div_cancel₀ _ ht.ne']
  have hphi : ∀ t > 0, Var t / (M t) ^ 2 = 1 / (2 * Real.sqrt a * Real.sqrt t) := by
    intro t ht
    dsimp [M, Var]
    have hat : 0 < a / t := div_pos ha ht
    rw [Real.sq_sqrt hat.le, Real.sqrt_div ha.le]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ha.ne', ht.ne', hsa, hst]
    rw [Real.sq_sqrt ha.le]
  have hphi0 : Tendsto (fun t => Var t / (M t) ^ 2) atTop (𝓝 0) := by
    have hrt : Tendsto (fun t : ℝ => 2 * Real.sqrt a * Real.sqrt t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun t =>
          (Real.sqrt_eq_rpow t).symm)
    have h0 : Tendsto (fun t : ℝ => 1 / (2 * Real.sqrt a * Real.sqrt t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrt
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hphi t ht).symm
  have hinv_deriv : ∀ t > 0, HasDerivAt (fun s => Real.sqrt s / Real.sqrt a)
      (Var t / (M t) ^ 2) t := by
    intro t ht
    have hd := (Real.hasDerivAt_sqrt ht.ne').div_const (Real.sqrt a)
    rw [hphi t ht]
    convert hd using 1
    ring
  have hint : ∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 =
      (Real.sqrt u - Real.sqrt T) / Real.sqrt a := by
    intro u hu
    have hcont : ContinuousOn (fun t => Var t / (M t) ^ 2) (Icc T u) := by
      have hEq : EqOn (fun t => Var t / (M t) ^ 2)
          (fun t => 1 / (2 * Real.sqrt a * Real.sqrt t)) (Icc T u) :=
        fun t ht => hphi t (lt_of_lt_of_le hT ht.1)
      refine ContinuousOn.congr ?_ hEq
      refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
      intro t ht
      have htp : 0 < t := lt_of_lt_of_le hT ht.1
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htp
      positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      (Real.continuous_sqrt.continuousOn.div_const _)
      (fun t ht => hinv_deriv t (lt_of_lt_of_le hT (Ioo_subset_Icc_self ht).1))
      (hcont.intervalIntegrable_of_Icc hu)
    rw [hftc, sub_div]
  have hdiv : Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop := by
    have hrt : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t =>
        (Real.sqrt_eq_rpow t).symm
    have hsub : Tendsto (fun u => (Real.sqrt u - Real.sqrt T) / Real.sqrt a) atTop atTop :=
      (hrt.atTop_add tendsto_const_nhds).atTop_div_const (Real.sqrt_pos.mpr ha)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop T] with u hu
    exact (hint u hu).symm
  have hM0 : Tendsto M atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => a / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomp : Tendsto (fun t : ℝ => Real.sqrt (a / t)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [M] using hcomp
  exact ⟨hMd, hphi, hphi0, hint, hdiv, hM0⟩

end YMMassGap.QuantumRigidity.ReciprocalRigidity
