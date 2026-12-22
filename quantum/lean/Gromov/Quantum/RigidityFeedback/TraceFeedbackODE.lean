module

public import MassGap.Infrared.Flexibility
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def projKer (v w : H) : H := w - (⟪w, v⟫ / ‖v‖ ^ 2) • v

theorem projKer_orth {v : H} (hv : v ≠ 0) (w : H) : ⟪v, projKer v w⟫ = 0 := by
  have hD : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  unfold projKer
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hD, real_inner_comm]
  ring

theorem projKer_idemp {v : H} (hv : v ≠ 0) (w : H) : projKer v (projKer v w) = projKer v w := by
  unfold projKer
  have horth : ⟪w - (⟪w, v⟫ / ‖v‖ ^ 2) • v, v⟫ = 0 := by
    rw [real_inner_comm]
    exact projKer_orth hv w
  rw [horth, zero_div, zero_smul, sub_zero]

theorem projKer_norm_sq_div {v : H} (hv : v ≠ 0) (w : H) :
    ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2 =
      (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2) / (‖v‖ ^ 2) ^ 2 := by
  have hD : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hnorm : ‖projKer v w‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 := by
    unfold projKer
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm v w]
    field_simp [hD.ne']
    ring
  rw [hnorm]
  field_simp [hD.ne']

theorem projected_trace_sup_eq {v : H} (hv : v ≠ 0) (w : H) :
    (∀ h : H, ‖h‖ ≤ 1 → ⟪v, h⟫ = 0 →
      ⟪w, h⟫ ^ 2 / ‖v‖ ^ 2 ≤ ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2) ∧
    (∃ h : H, ‖h‖ ≤ 1 ∧ ⟪v, h⟫ = 0 ∧
      ⟪w, h⟫ ^ 2 / ‖v‖ ^ 2 = ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2) := by
  have hD : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hinner_eq : ∀ h : H, ⟪v, h⟫ = 0 → ⟪w, h⟫ = ⟪projKer v w, h⟫ := by
    intro h hh
    unfold projKer
    rw [inner_sub_left, real_inner_smul_left, hh, mul_zero, sub_zero]
  constructor
  · intro h hh1 horth
    rw [hinner_eq h horth]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have hcs : |⟪projKer v w, h⟫| ≤ ‖projKer v w‖ * ‖h‖ := abs_real_inner_le_norm _ _
    have hle : |⟪projKer v w, h⟫| ≤ ‖projKer v w‖ :=
      hcs.trans (mul_le_of_le_one_right (norm_nonneg _) hh1)
    rw [← sq_abs ⟪projKer v w, h⟫]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hle
  · by_cases hp : projKer v w = 0
    · refine ⟨0, by simp, by simp, ?_⟩
      rw [hp]; simp
    · let u : H := ‖projKer v w‖⁻¹ • projKer v w
      have hp_pos : 0 < ‖projKer v w‖ := norm_pos_iff.mpr hp
      refine ⟨u, ?_, ?_, ?_⟩
      · simp [u, norm_smul, inv_mul_cancel₀ hp_pos.ne']
      · simp [u, real_inner_smul_right, projKer_orth hv w]
      · rw [hinner_eq u (by simp [u, real_inner_smul_right, projKer_orth hv w])]
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hp_pos.ne', hD.ne']

end Projection

theorem mean_drop_eq_integral_var {D D1 D2 : ℝ → ℝ} {T u : ℝ} (hTu : T ≤ u)
    (hD_pos : ∀ t ∈ Icc T u, 0 < D t)
    (hD : ∀ t ∈ Icc T u, HasDerivAt D (D1 t) t)
    (hD1 : ∀ t ∈ Icc T u, HasDerivAt D1 (D2 t) t)
    (hInt : IntervalIntegrable (fun t => D2 t / D t - (-D1 t / D t) ^ 2) volume T u) :
    let M : ℝ → ℝ := fun t => -D1 t / D t
    let Var : ℝ → ℝ := fun t => D2 t / D t - (M t) ^ 2
    M u = M T - ∫ t in T..u, Var t := by
  dsimp only
  let M : ℝ → ℝ := fun t => -D1 t / D t
  let Var : ℝ → ℝ := fun t => D2 t / D t - (M t) ^ 2
  have hMd : ∀ t ∈ Icc T u, HasDerivAt M (-Var t) t := by
    intro t ht
    have hDt : D t ≠ 0 := (hD_pos t ht).ne'
    have hd : HasDerivAt (fun s => -D1 s / D s) ((-D2 t * D t - (-D1 t) * D1 t) / D t ^ 2) t :=
      (hD1 t ht).neg.div (hD t ht) hDt
    convert hd using 1
    dsimp only [Var, M]
    field_simp [hDt]
    ring
  have hcont : ContinuousOn M (Icc T u) := fun t ht => (hMd t ht).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTu hcont
    (fun t ht => hMd t (Ioo_subset_Icc_self ht)) hInt.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

structure TraceFeedbackData (D C X J : ℝ → ℝ) (T₀ : ℝ) : Prop where
  T₀_nonneg : 0 ≤ T₀
  D_pos : ∀ t > T₀, 0 < D t
  J_nonneg : ∀ t > T₀, 0 ≤ J t
  gram_nonneg : ∀ t > T₀, C t ^ 2 ≤ D t * X t
  D_deriv : ∀ t > T₀, HasDerivAt D ((C t - 4 * D t - 2 * J t) / t) t
  C_deriv : ∀ t > T₀, HasDerivAt C ((X t - 4 * C t) / t) t

namespace TraceFeedbackData
variable {D C X J : ℝ → ℝ} {T₀ : ℝ} (h : TraceFeedbackData D C X J T₀)

def A (D C : ℝ → ℝ) (t : ℝ) : ℝ := -C t / D t

def B (D J : ℝ → ℝ) (t : ℝ) : ℝ := 2 * J t / D t

def Q (D C X : ℝ → ℝ) (t : ℝ) : ℝ := (D t * X t - C t ^ 2) / D t ^ 2

def M (D C J : ℝ → ℝ) (t : ℝ) : ℝ := -(C t - 4 * D t - 2 * J t) / (t * D t)

def Y (D C J : ℝ → ℝ) (t : ℝ) : ℝ := t * M D C J t

def L (D C X J : ℝ → ℝ) (t : ℝ) : ℝ := Q D C X t - A D C t * (B D J t - 1)

include h

theorem t_pos {t : ℝ} (ht : T₀ < t) : 0 < t := lt_of_le_of_lt h.T₀_nonneg ht

theorem B_nonneg {t : ℝ} (ht : T₀ < t) : 0 ≤ B D J t :=
  div_nonneg (mul_nonneg (by norm_num) (h.J_nonneg t ht)) (h.D_pos t ht).le

theorem Q_nonneg {t : ℝ} (ht : T₀ < t) : 0 ≤ Q D C X t :=
  div_nonneg (sub_nonneg.mpr (h.gram_nonneg t ht)) (sq_nonneg _)

theorem energy_rate_eq {t : ℝ} (ht : T₀ < t) :
    Y D C J t = 4 + A D C t + B D J t := by
  have ht0 : t ≠ 0 := (h.t_pos ht).ne'
  have hD0 : D t ≠ 0 := (h.D_pos t ht).ne'
  unfold Y M A B
  field_simp [ht0, hD0]
  ring

theorem trace_feedback_ode {t : ℝ} (ht : T₀ < t) :
    HasDerivAt (A D C) ((A D C t * B D J t - Q D C X t) / t) t := by
  have ht0 : t ≠ 0 := (h.t_pos ht).ne'
  have hD0 : D t ≠ 0 := (h.D_pos t ht).ne'
  have hd : HasDerivAt (fun s => -C s / D s)
      ((-(X t - 4 * C t) / t * D t - (-C t) * ((C t - 4 * D t - 2 * J t) / t)) / D t ^ 2) t := by
    have hC' : HasDerivAt (fun s => -C s) (-(X t - 4 * C t) / t) t := by
      have h1 : HasDerivAt (fun s => -C s) (-((X t - 4 * C t) / t)) t := (h.C_deriv t ht).neg
      convert h1 using 1; ring
    exact hC'.div (h.D_deriv t ht) hD0
  change HasDerivAt (fun s => -C s / D s) _ t
  convert hd using 1
  unfold A B Q
  field_simp [ht0, hD0]
  ring

theorem trace_ratio_deriv {t : ℝ} (ht : T₀ < t) :
    HasDerivAt (fun s => A D C s / s) (-L D C X J t / t ^ 2) t := by
  have ht0 : t ≠ 0 := (h.t_pos ht).ne'
  have hd := (h.trace_feedback_ode ht).div (hasDerivAt_id' t) ht0
  convert hd using 1
  unfold L
  field_simp [ht0]
  ring

theorem L_eq_correlator {t : ℝ} (ht : T₀ < t) :
    L D C X J t = (D t * X t - C t ^ 2 + C t * (2 * J t - D t)) / D t ^ 2 := by
  have hD0 : D t ≠ 0 := (h.D_pos t ht).ne'
  unfold L Q A B
  field_simp [hD0]
  ring

end TraceFeedbackData

structure TotalStressData (D D1 D2 K : ℝ → ℝ) (T₀ : ℝ) : Prop where
  T₀_nonneg : 0 ≤ T₀
  D_pos : ∀ t > T₀, 0 < D t
  D_deriv : ∀ t > T₀, HasDerivAt D (D1 t) t
  D1_deriv : ∀ t > T₀, HasDerivAt D1 (D2 t) t
  K_eq : ∀ t > T₀, t ^ 2 * D2 t + 11 * t * D1 t + 24 * D t = K t

namespace TotalStressData
variable {D D1 D2 K : ℝ → ℝ} {T₀ : ℝ} (h : TotalStressData D D1 D2 K T₀)

def x (D D1 : ℝ → ℝ) (t : ℝ) : ℝ := -t * D1 t / D t - 6

def V (D D1 D2 : ℝ → ℝ) (t : ℝ) : ℝ := t ^ 2 * (D2 t / D t - (D1 t / D t) ^ 2)

include h

theorem t_pos {t : ℝ} (ht : T₀ < t) : 0 < t := lt_of_le_of_lt h.T₀_nonneg ht

theorem total_var_eq {t : ℝ} (ht : T₀ < t) :
    K t / D t = x D D1 t * (x D D1 t + 1) + V D D1 D2 t - 6 := by
  have hD0 : D t ≠ 0 := (h.D_pos t ht).ne'
  have hK := h.K_eq t ht
  rw [← hK]
  unfold x V
  field_simp [hD0]
  ring

theorem x_feedback_ode {t : ℝ} (ht : T₀ < t) :
    HasDerivAt (x D D1) ((x D D1 t + 6 - V D D1 D2 t) / t) t := by
  have ht0 : t ≠ 0 := (h.t_pos ht).ne'
  have hD0 : D t ≠ 0 := (h.D_pos t ht).ne'
  have hnum : HasDerivAt (fun s => -s * D1 s) ((-1) * D1 t + (-t) * D2 t) t :=
    ((hasDerivAt_id' t).neg).mul (h.D1_deriv t ht)
  have hd : HasDerivAt (fun s => -s * D1 s / D s - 6)
      ((((-1) * D1 t + (-t) * D2 t) * D t - (-t * D1 t) * D1 t) / D t ^ 2) t := by
    simpa using (hnum.div (h.D_deriv t ht) hD0).sub_const 6
  change HasDerivAt (fun s => -s * D1 s / D s - 6) _ t
  convert hd using 1
  unfold x V
  field_simp [ht0, hD0]
  ring

theorem x_ratio_deriv {t : ℝ} (ht : T₀ < t) :
    HasDerivAt (fun s => x D D1 s / s) (-(V D D1 D2 t - 6) / t ^ 2) t := by
  have ht0 : t ≠ 0 := (h.t_pos ht).ne'
  have hd := (h.x_feedback_ode ht).div (hasDerivAt_id' t) ht0
  convert hd using 1
  field_simp [ht0]
  ring

end TotalStressData

theorem ode_trapping_and_linear_escape {f R : ℝ → ℝ} {T a_star c : ℝ}
    (hT : 0 < T) (hca : c < a_star) (hinit : a_star ≤ f T)
    (hderiv : ∀ t ≥ T, HasDerivAt f ((f t - R t) / t) t)
    (hbound : ∀ t ≥ T, a_star ≤ f t → R t ≤ c) :
    (∀ t ≥ T, a_star ≤ f t) ∧
    (∀ t ≥ T, c + (t / T) * (f T - c) ≤ f t) := by
  have hcont : ContinuousOn f (Ici T) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have htrap : ∀ t ≥ T, a_star ≤ f t := by
    intro t₁ ht₁
    by_contra hlt
    push Not at hlt

    let S : Set ℝ := {s ∈ Icc T t₁ | ∀ u ∈ Icc T s, a_star ≤ f u}
    have hT_mem : T ∈ S := ⟨⟨le_rfl, ht₁⟩, fun u hu => by
      have : u = T := le_antisymm hu.2 hu.1
      rw [this]; exact hinit⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
    let t_star : ℝ := sSup S
    have hT_le_ts : T ≤ t_star := le_csSup hS_bdd hT_mem
    have hts_le_t1 : t_star ≤ t₁ := csSup_le ⟨T, hT_mem⟩ (fun s hs => hs.1.2)

    have hge_lt : ∀ u, T ≤ u → u < t_star → a_star ≤ f u := by
      intro u hTu huts
      obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨T, hT_mem⟩ huts
      exact hs.2 u ⟨hTu, hus.le⟩

    have hge_ts : a_star ≤ f t_star := by
      rcases eq_or_lt_of_le hT_le_ts with hEq | hLt
      · rw [← hEq]; exact hinit
      · have hlim : Tendsto f (𝓝[<] t_star) (𝓝 (f t_star)) :=
          (hderiv t_star hT_le_ts).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hLt] with u hu
        exact hge_lt u hu.1.le hu.2

    have hts_lt_t1 : t_star < t₁ := lt_of_le_of_ne hts_le_t1 (fun hEq => by linarith [hEq ▸ hge_ts])

    have hd_ts := hderiv t_star hT_le_ts
    have hR_ts := hbound t_star hT_le_ts hge_ts
    have hts_pos : 0 < t_star := lt_of_lt_of_le hT hT_le_ts
    have hderiv_pos : 0 < (f t_star - R t_star) / t_star :=
      div_pos (by linarith) hts_pos

    have hev : ∀ᶠ u in 𝓝[>] t_star, f t_star < f u := by
      have hsl := hd_ts.tendsto_slope_zero_right
      have hpos_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (f (t_star + h) - f t_star) :=
        hsl.eventually (lt_mem_nhds hderiv_pos)
      have hmap : Tendsto (fun u => u - t_star) (𝓝[>] t_star) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun u => u - t_star) (𝓝 t_star) (𝓝 (t_star - t_star)) :=
            tendsto_id.sub_const t_star
          rw [sub_self] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_pos.mpr hu
      filter_upwards [hmap.eventually hpos_ev, self_mem_nhdsWithin] with u hu hgt
      have hsub_pos : 0 < u - t_star := sub_pos.mpr hgt
      have hsimp : t_star + (u - t_star) = u := by ring
      rw [hsimp] at hu
      have hmul := mul_pos hsub_pos hu
      rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at hmul
      linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₁ : ℝ := min t₁ (t_star + δ / 2)
    have hts_lt_s1 : t_star < s₁ := lt_min hts_lt_t1 (by linarith)
    have hs1_mem : s₁ ∈ S := by
      refine ⟨⟨hT_le_ts.trans hts_lt_s1.le, min_le_left _ _⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u t_star with h1 | rfl | h3
      · exact hge_lt u hu.1 h1
      · exact hge_ts
      · have hdist : dist u t_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h3)]
          have hu_le : u ≤ t_star + δ / 2 := hu.2.trans (min_le_right _ _)
          linarith
        exact hge_ts.trans (hδ hdist h3).le
    exact (not_le_of_gt hts_lt_s1) (le_csSup hS_bdd hs1_mem)
  refine ⟨htrap, fun t ht => ?_⟩

  let g : ℝ → ℝ := fun s => (f s - c) / s
  have hgd : ∀ s ∈ Ici T, HasDerivWithinAt g ((c - R s) / s ^ 2) (Ici T) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hT hs
    have hd1 : HasDerivAt (fun u => f u - c) ((f s - R s) / s) s := (hderiv s hs).sub_const c
    have hd2 := hd1.div (hasDerivAt_id' s) hs_pos.ne'
    have heq : ((f s - R s) / s * s - (f s - c) * 1) / s ^ 2 = (c - R s) / s ^ 2 := by
      field_simp [hs_pos.ne']; ring
    rw [heq] at hd2
    exact hd2.hasDerivWithinAt
  have hmono : MonotoneOn g (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => (c - R s) / s ^ 2)
      (convex_Ici T) ?_ ?_ ?_
    · exact fun s hs => (hgd s hs).continuousWithinAt
    · exact fun s hs => (hgd s (interior_subset hs)).mono interior_subset
    · intro s hs
      have hsI : T ≤ s := interior_subset hs
      exact div_nonneg (sub_nonneg.mpr (hbound s hsI (htrap s hsI))) (sq_nonneg s)
  have hle : g T ≤ g t := hmono self_mem_Ici ht ht
  dsimp only [g] at hle
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  have hmul := mul_le_mul_of_nonneg_left hle ht_pos.le
  rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
  have hlhs : t * ((f T - c) / T) = (t / T) * (f T - c) := by ring
  linarith

theorem trace_escape_linear {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (h : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) :
    (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t) ∧
    (∀ t ≥ T, c + (t / T) * (TraceFeedbackData.A D C T - c) ≤ TraceFeedbackData.A D C t) ∧
    (∀ Γ : ℝ,
      (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
        TraceFeedbackData.Y D C J t - 6) →
      Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 Γ) →
      5 * (TraceFeedbackData.A D C T - c) / (3 * T) ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TraceFeedbackData.A D C)
      ((TraceFeedbackData.A D C t - TraceFeedbackData.L D C X J t) / t) t := by
    intro t ht
    have hgt : T₀ < t := lt_of_lt_of_le hT₀ ht
    convert h.trace_feedback_ode hgt using 1
    unfold TraceFeedbackData.L; ring
  have hbound : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      TraceFeedbackData.L D C X J t ≤ c := by
    intro t ht hA
    have hgt : T₀ < t := lt_of_lt_of_le hT₀ ht
    rw [h.L_eq_correlator hgt, div_le_iff₀ (sq_pos_of_pos (h.D_pos t hgt))]
    exact hL t ht hA
  obtain ⟨htrap, hlin⟩ := ode_trapping_and_linear_escape hT_pos hca hinit hderiv hbound
  refine ⟨htrap, hlin, fun Γ hrel hlim => ?_⟩
  have hlower : Tendsto (fun t : ℝ => (5 / 3 : ℝ) * (c / t + (TraceFeedbackData.A D C T - c) / T))
      atTop (𝓝 (5 * (TraceFeedbackData.A D C T - c) / (3 * T))) := by
    have h1 : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (h1.add (tendsto_const_nhds (x := (TraceFeedbackData.A D C T - c) / T))).const_mul (5 / 3 : ℝ)
    convert h2 using 2
    ring
  refine le_of_tendsto_of_tendsto hlower hlim ?_
  filter_upwards [hrel, eventually_ge_atTop T] with t hrt ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have hA := hlin t ht
  have hdiv : c / t + (TraceFeedbackData.A D C T - c) / T ≤ TraceFeedbackData.A D C t / t := by
    rw [le_div_iff₀ ht_pos]
    have hmul : (c / t + (TraceFeedbackData.A D C T - c) / T) * t =
        c + (t / T) * (TraceFeedbackData.A D C T - c) := by
      field_simp [ht_pos.ne', hT_pos.ne']
    linarith
  have hmul53 : (5 / 3 : ℝ) * (TraceFeedbackData.A D C t / t) ≤
      (TraceFeedbackData.Y D C J t - 6) / t := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrt ht_pos.le
  linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 5 / 3)]

theorem total_escape_threshold {D D1 D2 K : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (h : TotalStressData D D1 D2 K T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TotalStressData.x D D1 T)
    (hK : ∀ t ≥ T, a_star ≤ TotalStressData.x D D1 t →
      K t / D t - TotalStressData.x D D1 t * (TotalStressData.x D D1 t + 1) ≤ c) :
    (∀ t ≥ T, a_star ≤ TotalStressData.x D D1 t) ∧
    (∀ t ≥ T, c + (t / T) * (TotalStressData.x D D1 T - c) ≤ TotalStressData.x D D1 t) ∧
    (∀ Γ : ℝ, Tendsto (fun t => TotalStressData.x D D1 t / t) atTop (𝓝 Γ) →
      (TotalStressData.x D D1 T - c) / T ≤ Γ) := by
  have hT_pos : 0 < T := h.t_pos hT₀
  have hderiv : ∀ t ≥ T, HasDerivAt (TotalStressData.x D D1)
      ((TotalStressData.x D D1 t - (TotalStressData.V D D1 D2 t - 6)) / t) t := by
    intro t ht
    convert h.x_feedback_ode (lt_of_lt_of_le hT₀ ht) using 1
    ring
  have hbound : ∀ t ≥ T, a_star ≤ TotalStressData.x D D1 t →
      TotalStressData.V D D1 D2 t - 6 ≤ c := by
    intro t ht hx
    have hveq := h.total_var_eq (lt_of_lt_of_le hT₀ ht)
    have hk := hK t ht hx
    linarith
  obtain ⟨htrap, hlin⟩ := ode_trapping_and_linear_escape hT_pos hca hinit hderiv hbound
  refine ⟨htrap, hlin, fun Γ hlim => ?_⟩
  have hlower : Tendsto (fun t : ℝ => c / t + (TotalStressData.x D D1 T - c) / T)
      atTop (𝓝 ((TotalStressData.x D D1 T - c) / T)) := by
    have h1 : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlower hlim ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  rw [le_div_iff₀ ht_pos]
  have hmul : (c / t + (TotalStressData.x D D1 T - c) / T) * t =
      c + (t / T) * (TotalStressData.x D D1 T - c) := by
    field_simp [ht_pos.ne', hT_pos.ne']
  linarith [hlin t ht]

theorem superlinear_blowup_threshold {A : ℝ → ℝ} {T t_max α β : ℝ}
    (hT : 0 < T) (hTle : T ≤ t_max) (hα : 0 < α) (hβ : 0 ≤ β)
    (hinit : Real.sqrt (β / α) < A T)
    (hderiv : ∀ t ∈ Icc T t_max, ∃ d : ℝ, HasDerivAt A d t ∧ α * A t ^ 2 - β ≤ t * d) :
    t_max < T * Real.exp (1 / (α * (A T - Real.sqrt (β / α)))) := by
  let c₀ : ℝ := Real.sqrt (β / α)
  have hc₀_nn : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hc₀_sq : α * c₀ ^ 2 = β := by
    dsimp only [c₀]; rw [Real.sq_sqrt (div_nonneg hβ hα.le), mul_div_cancel₀ _ hα.ne']
  have hdiff_pos : 0 < A T - c₀ := sub_pos.mpr hinit

  have hstay : ∀ t ∈ Icc T t_max, A T ≤ A t := by

    intro t₁ ht₁
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Icc T t₁ | ∀ u ∈ Icc T s, A T ≤ A u}
    have hT_mem : T ∈ S := ⟨⟨le_rfl, ht₁.1⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
    let ts : ℝ := sSup S
    have hT_le_ts : T ≤ ts := le_csSup hS_bdd hT_mem
    have hts_le_t1 : ts ≤ t₁ := csSup_le ⟨T, hT_mem⟩ (fun s hs => hs.1.2)
    have hts_mem : ts ∈ Icc T t_max := ⟨hT_le_ts, hts_le_t1.trans ht₁.2⟩
    obtain ⟨d_ts, hd_ts, hineq_ts⟩ := hderiv ts hts_mem
    have hge_lt : ∀ u, T ≤ u → u < ts → A T ≤ A u := by
      intro u hTu huts
      obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨T, hT_mem⟩ huts
      exact hs.2 u ⟨hTu, hus.le⟩
    have hge_ts : A T ≤ A ts := by
      rcases eq_or_lt_of_le hT_le_ts with hEq | hLt
      · rw [← hEq]
      · refine ge_of_tendsto (hd_ts.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ts))) ?_
        filter_upwards [Ioo_mem_nhdsLT hLt] with u hu
        exact hge_lt u hu.1.le hu.2
    have hts_lt_t1 : ts < t₁ := lt_of_le_of_ne hts_le_t1 (fun hEq => by linarith [hEq ▸ hge_ts])
    have hd_pos : 0 < d_ts := by
      have hts_pos : 0 < ts := lt_of_lt_of_le hT hT_le_ts
      have hquad : 0 < α * A ts ^ 2 - β := by
        have h1 : c₀ < A ts := lt_of_lt_of_le hinit hge_ts
        have h2 : c₀ ^ 2 < A ts ^ 2 := (sq_lt_sq₀ hc₀_nn (hc₀_nn.trans h1.le)).mpr h1
        nlinarith [hc₀_sq]
      nlinarith
    have hev : ∀ᶠ u in 𝓝[>] ts, A ts < A u := by
      have hpos_ev := hd_ts.tendsto_slope_zero_right.eventually (lt_mem_nhds hd_pos)
      have hmap : Tendsto (fun u => u - ts) (𝓝[>] ts) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_id.sub_const ts : Tendsto (fun u => u - ts) (𝓝 ts) (𝓝 (ts - ts))).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu
      filter_upwards [hmap.eventually hpos_ev, self_mem_nhdsWithin] with u hu hgt
      have hsub_pos : 0 < u - ts := sub_pos.mpr hgt
      rw [show ts + (u - ts) = u by ring] at hu
      rw [smul_eq_mul] at hu
      have hmul := mul_pos hsub_pos hu
      rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at hmul
      linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₁ : ℝ := min t₁ (ts + δ / 2)
    have hts_lt_s1 : ts < s₁ := lt_min hts_lt_t1 (by linarith)
    have hs1_mem : s₁ ∈ S := by
      refine ⟨⟨hT_le_ts.trans hts_lt_s1.le, min_le_left _ _⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u ts with h1 | rfl | h3
      · exact hge_lt u hu.1 h1
      · exact hge_ts
      · have hdist : dist u ts < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h3)]
          linarith [hu.2.trans (min_le_right t₁ (ts + δ / 2))]
        exact hge_ts.trans (hδ hdist h3).le
    exact (not_le_of_gt hts_lt_s1) (le_csSup hS_bdd hs1_mem)

  let g : ℝ → ℝ := fun t => (A t - c₀)⁻¹ + α * Real.log t
  have hanti : AntitoneOn g (Icc T t_max) := by
    have hg_deriv : ∀ t ∈ Icc T t_max, ∃ gd : ℝ, HasDerivAt g gd t ∧ gd ≤ 0 := by
      intro t ht
      obtain ⟨d, hd, hineq⟩ := hderiv t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT ht.1
      have hu_pos : 0 < A t - c₀ := lt_of_lt_of_le hdiff_pos (sub_le_sub_right (hstay t ht) c₀)
      have h1 : HasDerivAt (fun s => (A s - c₀)⁻¹) (-(d / (A t - c₀) ^ 2)) t := by
        have hcomp : HasDerivAt (fun s => (A s - c₀)⁻¹) (-((A t - c₀) ^ 2)⁻¹ * d) t :=
          (hasDerivAt_inv hu_pos.ne').comp t (hd.sub_const c₀)
        convert hcomp using 1
        rw [div_eq_mul_inv]; ring
      have h2 : HasDerivAt (fun s => α * Real.log s) (α * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul α
      refine ⟨-(d / (A t - c₀) ^ 2) + α * t⁻¹, h1.add h2, ?_⟩
      have hquad : α * (A t - c₀) ^ 2 ≤ α * A t ^ 2 - β := by
        have hdiff_eq : α * A t ^ 2 - β - α * (A t - c₀) ^ 2 = 2 * α * c₀ * (A t - c₀) := by
          nlinarith [hc₀_sq]
        have hnn : 0 ≤ 2 * α * c₀ * (A t - c₀) := by positivity
        linarith
      have htd : α * (A t - c₀) ^ 2 ≤ t * d := hquad.trans hineq
      have hdiv : α * t⁻¹ ≤ d / (A t - c₀) ^ 2 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ ht_pos (sq_pos_of_pos hu_pos)]
        linarith
      linarith
    refine antitoneOn_of_deriv_nonpos (convex_Icc T t_max) ?_ ?_ ?_
    · intro t ht
      obtain ⟨gd, hgd, _⟩ := hg_deriv t ht
      exact hgd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨gd, hgd, _⟩ := hg_deriv t (interior_subset ht)
      exact hgd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨gd, hgd, hle⟩ := hg_deriv t (interior_subset ht)
      rw [hgd.deriv]
      exact hle
  have hle := hanti (left_mem_Icc.mpr hTle) (right_mem_Icc.mpr hTle) hTle
  dsimp only [g] at hle
  have htmax_pos : 0 < t_max := lt_of_lt_of_le hT hTle
  have humax_pos : 0 < (A t_max - c₀)⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le hdiff_pos (sub_le_sub_right (hstay t_max (right_mem_Icc.mpr hTle)) c₀))
  have hlog_lt : Real.log (t_max / T) < 1 / (α * (A T - c₀)) := by
    rw [Real.log_div htmax_pos.ne' hT.ne', lt_div_iff₀ (mul_pos hα hdiff_pos)]
    have hmul : α * (Real.log t_max - Real.log T) < (A T - c₀)⁻¹ := by linarith
    have h2 := mul_lt_mul_of_pos_right hmul hdiff_pos
    rw [inv_mul_cancel₀ hdiff_pos.ne'] at h2
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (div_pos htmax_pos hT), div_lt_iff₀ hT] at hexp
  linarith

theorem maxwell_exact_control :
    let cM : ℝ := 3 / Real.pi ^ 4
    let D : ℝ → ℝ := fun t => cM * t ^ (-8 : ℤ)
    let D1 : ℝ → ℝ := fun t => (-8) * cM * t ^ (-9 : ℤ)
    let D2 : ℝ → ℝ := fun t => 72 * cM * t ^ (-10 : ℤ)
    let C : ℝ → ℝ := fun _ => 0
    let X : ℝ → ℝ := fun _ => 0
    let J : ℝ → ℝ := fun t => 2 * D t
    let K : ℝ → ℝ := fun t => 8 * D t
    TraceFeedbackData D C X J 0 ∧
    TotalStressData D D1 D2 K 0 ∧
    ∀ t > (0 : ℝ),
      TraceFeedbackData.A D C t = 0 ∧
      TraceFeedbackData.B D J t = 4 ∧
      TraceFeedbackData.Q D C X t = 0 ∧
      TraceFeedbackData.L D C X J t = 0 ∧
      TraceFeedbackData.Y D C J t = 8 ∧
      TotalStressData.x D D1 t = 2 ∧
      TotalStressData.V D D1 D2 t = 8 := by
  dsimp only
  let cM : ℝ := 3 / Real.pi ^ 4
  have hcM : 0 < cM := div_pos (by norm_num) (pow_pos Real.pi_pos 4)
  let D : ℝ → ℝ := fun t => cM * t ^ (-8 : ℤ)
  let D1 : ℝ → ℝ := fun t => (-8) * cM * t ^ (-9 : ℤ)
  let D2 : ℝ → ℝ := fun t => 72 * cM * t ^ (-10 : ℤ)
  have hD_pos : ∀ t > (0 : ℝ), 0 < D t := fun t ht => mul_pos hcM (zpow_pos ht (-8))
  have hDd : ∀ t > (0 : ℝ), HasDerivAt D (D1 t) t := by
    intro t ht
    have h1 := (hasDerivAt_zpow (-8 : ℤ) t (Or.inl ht.ne')).const_mul cM
    convert h1 using 1
    dsimp only [D1]; push_cast; ring
  have hD1d : ∀ t > (0 : ℝ), HasDerivAt D1 (D2 t) t := by
    intro t ht
    have h1 := (hasDerivAt_zpow (-9 : ℤ) t (Or.inl ht.ne')).const_mul ((-8) * cM)
    convert h1 using 1
    dsimp only [D2]; push_cast; ring
  have hTF : TraceFeedbackData D (fun _ => 0) (fun _ => 0) (fun t => 2 * D t) 0 :=
    { T₀_nonneg := le_rfl
      D_pos := hD_pos
      J_nonneg := fun t ht => mul_nonneg (by norm_num) (hD_pos t ht).le
      gram_nonneg := fun _ _ => by simp
      D_deriv := fun t ht => by
        convert hDd t ht using 1
        dsimp only [D, D1]
        rw [show (-9 : ℤ) = (-8 : ℤ) - 1 by norm_num, zpow_sub₀ ht.ne', zpow_one]
        ring
      C_deriv := fun t _ => by simpa using hasDerivAt_const t (0 : ℝ) }
  have hTot : TotalStressData D D1 D2 (fun t => 8 * D t) 0 :=
    { T₀_nonneg := le_rfl
      D_pos := hD_pos
      D_deriv := hDd
      D1_deriv := hD1d
      K_eq := fun t ht => by
        dsimp only [D, D1, D2]
        rw [show (-10 : ℤ) = (-8 : ℤ) - 2 by norm_num, show (-9 : ℤ) = (-8 : ℤ) - 1 by norm_num,
          zpow_sub₀ ht.ne', zpow_sub₀ ht.ne', zpow_one, zpow_two]
        field_simp [ht.ne']
        ring }
  refine ⟨hTF, hTot, fun t ht => ?_⟩
  have hDt : D t ≠ 0 := (hD_pos t ht).ne'
  have hD1_eq : D1 t = (-8) * D t / t := by
    dsimp only [D, D1]
    rw [show (-9 : ℤ) = (-8 : ℤ) - 1 by norm_num, zpow_sub₀ ht.ne', zpow_one]; ring
  have hD2_eq : D2 t = 72 * D t / t ^ 2 := by
    dsimp only [D, D2]
    rw [show (-10 : ℤ) = (-8 : ℤ) - 2 by norm_num, zpow_sub₀ ht.ne', zpow_two]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TraceFeedbackData.A; simp
  · unfold TraceFeedbackData.B; field_simp [hDt]; ring
  · unfold TraceFeedbackData.Q; simp
  · unfold TraceFeedbackData.L TraceFeedbackData.Q TraceFeedbackData.A; simp
  · unfold TraceFeedbackData.Y TraceFeedbackData.M; field_simp [ht.ne', hDt]; ring
  · change -t * D1 t / D t - 6 = 2; rw [hD1_eq]; field_simp [ht.ne', hDt]; ring
  · change t ^ 2 * (D2 t / D t - (D1 t / D t) ^ 2) = 8; rw [hD1_eq, hD2_eq]; field_simp [ht.ne', hDt]; ring

theorem free_scalar_unimproved_control :
    let cS : ℝ := 6 / (4 * Real.pi ^ 4)
    let D : ℝ → ℝ := fun t => cS * t ^ (-8 : ℤ)
    let C : ℝ → ℝ := fun t => -D t
    let X : ℝ → ℝ := fun t => 4 * D t
    let J : ℝ → ℝ := fun t => (3 / 2 : ℝ) * D t
    TraceFeedbackData D C X J 0 ∧
    ∀ t > (0 : ℝ),
      TraceFeedbackData.A D C t = 1 ∧
      TraceFeedbackData.B D J t = 3 ∧
      TraceFeedbackData.Q D C X t = 3 ∧
      TraceFeedbackData.L D C X J t = 1 ∧
      TraceFeedbackData.A D C t * TraceFeedbackData.B D J t - TraceFeedbackData.Q D C X t = 0 := by
  dsimp only
  let cS : ℝ := 6 / (4 * Real.pi ^ 4)
  have hcS : 0 < cS := div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos Real.pi_pos 4))
  let D : ℝ → ℝ := fun t => cS * t ^ (-8 : ℤ)
  have hD_pos : ∀ t > (0 : ℝ), 0 < D t := fun t ht => mul_pos hcS (zpow_pos ht (-8))
  have hDd : ∀ t > (0 : ℝ), HasDerivAt D ((-8) * D t / t) t := by
    intro t ht
    have h1 := (hasDerivAt_zpow (-8 : ℤ) t (Or.inl ht.ne')).const_mul cS
    convert h1 using 1
    dsimp only [D]
    rw [show (-8 : ℤ) - 1 = (-8 : ℤ) - 1 by rfl, zpow_sub₀ ht.ne', zpow_one]
    push_cast; ring
  have hTF : TraceFeedbackData D (fun t => -D t) (fun t => 4 * D t) (fun t => (3 / 2 : ℝ) * D t) 0 :=
    { T₀_nonneg := le_rfl
      D_pos := hD_pos
      J_nonneg := fun t ht => mul_nonneg (by norm_num) (hD_pos t ht).le
      gram_nonneg := fun t ht => by nlinarith [sq_nonneg (D t)]
      D_deriv := fun t ht => by convert hDd t ht using 1; ring
      C_deriv := fun t ht => by convert (hDd t ht).neg using 1; ring }
  refine ⟨hTF, fun t ht => ?_⟩
  have hDt : D t ≠ 0 := (hD_pos t ht).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold TraceFeedbackData.A; field_simp [hDt]
  · unfold TraceFeedbackData.B; field_simp [hDt]
  · unfold TraceFeedbackData.Q; field_simp [hDt]; ring
  · unfold TraceFeedbackData.L TraceFeedbackData.Q TraceFeedbackData.A TraceFeedbackData.B
    field_simp [hDt]; ring
  · unfold TraceFeedbackData.A TraceFeedbackData.B TraceFeedbackData.Q
    field_simp [hDt]; ring

theorem four_time_overlap_rigidity {D : ℝ → ℝ} {T η Γ : ℝ}
    (hT : 0 < T) (hη : 0 < η)
    (hD_pos : ∀ t > 0, 0 < D t)
    (hO : ∀ n : ℕ,
      let t := (2 : ℝ) ^ n * T
      let O13 := D (2 * t) / Real.sqrt (D t * D (3 * t))
      let O24 := D (3 * t) / Real.sqrt (D (2 * t) * D (4 * t))
      η ≤ O13 ^ 2 * O24)
    (hlim : Tendsto (fun n : ℕ => Real.log (D ((2 : ℝ) ^ n * T) / D (2 * ((2 : ℝ) ^ n * T))) /
      ((2 : ℝ) ^ n * T)) atTop (𝓝 Γ)) :
    Real.log (η ^ 2 * (D T / D (2 * T))) / T ≤ Γ := by
  let r : ℝ → ℝ := fun t => Real.log (D t / D (2 * t))

  have hstep : ∀ n : ℕ,
      r ((2 : ℝ) ^ n * T) - (1 / 2 : ℝ) * r ((2 : ℝ) ^ (n + 1) * T) ≤ -Real.log η := by
    intro n
    set t := (2 : ℝ) ^ n * T
    have ht : 0 < t := mul_pos (pow_pos (by norm_num) n) hT
    have hD1 : 0 < D t := hD_pos t ht
    have hD2 : 0 < D (2 * t) := hD_pos (2 * t) (by linarith)
    have hD3 : 0 < D (3 * t) := hD_pos (3 * t) (by linarith)
    have hD4 : 0 < D (4 * t) := hD_pos (4 * t) (by linarith)
    have h2n1 : (2 : ℝ) ^ (n + 1) * T = 2 * t := by dsimp only [t]; rw [pow_succ]; ring
    have hprod_eq : (D (2 * t) / Real.sqrt (D t * D (3 * t))) ^ 2 *
        (D (3 * t) / Real.sqrt (D (2 * t) * D (4 * t))) =
        (D (2 * t) / D t) * Real.sqrt (D (2 * t) / D (4 * t)) := by
      rw [div_pow, Real.sq_sqrt (mul_pos hD1 hD3).le, Real.sqrt_div hD2.le,
        Real.sqrt_mul hD2.le]
      have hsq2 : Real.sqrt (D (2 * t)) ^ 2 = D (2 * t) := Real.sq_sqrt hD2.le
      have hs2_ne : Real.sqrt (D (2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hD2).ne'
      have hs4_ne : Real.sqrt (D (4 * t)) ≠ 0 := (Real.sqrt_pos.mpr hD4).ne'
      set d1 := D t
      set d2 := D (2 * t)
      set d3 := D (3 * t)
      set d4 := D (4 * t)
      field_simp [hD1.ne', hD2.ne', hD3.ne', hD4.ne', hs2_ne, hs4_ne]
      nlinarith [hsq2]
    have hOn := hO n
    dsimp only at hOn
    rw [hprod_eq] at hOn
    have hlog := Real.log_le_log hη hOn
    rw [Real.log_mul (div_pos hD2 hD1).ne' (Real.sqrt_pos.mpr (div_pos hD2 hD4)).ne',
      Real.log_sqrt (div_pos hD2 hD4).le,
      Real.log_div hD2.ne' hD1.ne', Real.log_div hD2.ne' hD4.ne'] at hlog
    dsimp only [r]
    rw [h2n1, show 2 * (2 * t) = 4 * t by ring,
      Real.log_div hD1.ne' hD2.ne', Real.log_div hD2.ne' hD4.ne']
    linarith

  have htel : ∀ N : ℕ,
      r T - r ((2 : ℝ) ^ N * T) / (2 : ℝ) ^ N ≤ (2 - 2 / (2 : ℝ) ^ N) * (-Real.log η) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hs := div_le_div_of_nonneg_right (hstep k) h2k.le
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      have h1 : r ((2 : ℝ) ^ k * T) / (2 : ℝ) ^ k - r ((2 : ℝ) ^ (k + 1) * T) / (2 : ℝ) ^ (k + 1) ≤
          -Real.log η / (2 : ℝ) ^ k := by
        rw [hpow] at hs ⊢
        have hlhs : (r ((2 : ℝ) ^ k * T) - (1 / 2 : ℝ) * r (2 * (2 : ℝ) ^ k * T)) / (2 : ℝ) ^ k =
            r ((2 : ℝ) ^ k * T) / (2 : ℝ) ^ k - r (2 * (2 : ℝ) ^ k * T) / (2 * (2 : ℝ) ^ k) := by
          ring
        linarith
      have h2 : (2 - 2 / (2 : ℝ) ^ k) * (-Real.log η) + (-Real.log η) / (2 : ℝ) ^ k =
          (2 - 2 / (2 : ℝ) ^ (k + 1)) * (-Real.log η) := by
        rw [hpow]; field_simp [h2k.ne']; ring
      linarith
  have hlower : Tendsto (fun N : ℕ =>
      (r T - (2 - 2 / (2 : ℝ) ^ N) * (-Real.log η)) / T) atTop
      (𝓝 (Real.log (η ^ 2 * (D T / D (2 * T))) / T)) := by
    have hpow0 : Tendsto (fun N : ℕ => (2 : ℝ) / (2 : ℝ) ^ N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hmain := (((tendsto_const_nhds (x := r T)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).sub hpow0).mul_const (-Real.log η))).div_const T)
    convert hmain using 2
    dsimp only [r]
    rw [Real.log_mul (pow_pos hη 2).ne' (div_pos (hD_pos T hT) (hD_pos (2 * T) (by linarith))).ne',
      Real.log_pow]
    push_cast; ring
  refine le_of_tendsto_of_tendsto' hlower hlim fun N => ?_
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have hN := htel N
  have hr_eq : Real.log (D ((2 : ℝ) ^ N * T) / D (2 * ((2 : ℝ) ^ N * T))) / ((2 : ℝ) ^ N * T) =
      (r ((2 : ℝ) ^ N * T) / (2 : ℝ) ^ N) / T := by
    dsimp only [r]; rw [div_div]
  rw [hr_eq]
  exact div_le_div_of_nonneg_right (by linarith) hT.le

theorem trace_feedback_implies_experiment_survives
    {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (live : S.Excited)
    {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (hcut : S.cut ≤ T₀)
    (hD_eq : ∀ t > T₀, D t = S.D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2)
    (hrel : ∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
      TraceFeedbackData.Y D C J t - 6) :
    5 * (TraceFeedbackData.A D C T - c) / (3 * T) ≤ S.edge ∧
    E.Survives (5 * (TraceFeedbackData.A D C T - c) / (3 * T)) := by

  have hM_eq : ∀ t > T₀, TraceFeedbackData.M D C J t = S.M t := by
    intro t ht
    have ht_cut : S.cut < t := lt_of_le_of_lt hcut ht
    have hSD : HasDerivAt S.D (-S.N t) t := S.deriv ht_cut
    have hD_at : HasDerivAt D (-S.N t) t :=
      hSD.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => hD_eq s hs)
    have hderiv_eq : (C t - 4 * D t - 2 * J t) / t = -S.N t :=
      (hTF.D_deriv t ht).unique hD_at
    have ht_pos : 0 < t := hTF.t_pos ht
    have hDt_pos : 0 < D t := hTF.D_pos t ht
    unfold TraceFeedbackData.M YMMassGap.Bending.Spectrum.M
    rw [← hD_eq t ht]
    have hmul : C t - 4 * D t - 2 * J t = -t * S.N t := by
      have := congrArg (· * t) hderiv_eq
      rw [div_mul_cancel₀ _ ht_pos.ne'] at this
      linarith
    rw [hmul]
    field_simp [ht_pos.ne', hDt_pos.ne']
  have hYlim : Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 S.edge) := by
    have h6 : Tendsto (fun t : ℝ => 6 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub := S.mean_limit.sub h6
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop T₀] with t ht
    have ht_pos : 0 < t := hTF.t_pos ht
    unfold TraceFeedbackData.Y
    rw [hM_eq t ht, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
  have hedge := (trace_escape_linear hTF hT₀ hca hinit hL).2.2 S.edge hrel hYlim
  exact ⟨hedge, (E.survives_iff live).mpr hedge⟩

theorem trace_feedback_family_mass_gap
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    {δ : ℝ} (hδ : 0 < δ)
    (hesc : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ (D C X J : ℝ → ℝ) (T₀ T a_star c : ℝ),
        (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀ ∧
        (∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t) ∧
        TraceFeedbackData D C X J T₀ ∧ T₀ < T ∧ c < a_star ∧
        a_star ≤ TraceFeedbackData.A D C T ∧
        (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
          D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) ∧
        (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
          TraceFeedbackData.Y D C J t - 6) ∧
        δ ≤ 5 * (TraceFeedbackData.A D C T - c) / (3 * T)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine YMMassGap.Final.from_vacuum Q F hδ fun x hx h => ?_
  obtain ⟨D, C, X, J, T₀, T, a_star, c, hcut, hDeq, hTF, hT₀, hca, hinit, hL, hrel, hδle⟩ :=
    hesc x hx h
  have hedge := (trace_feedback_implies_experiment_survives (F.read x hx h)
    (YMMassGap.Vacuum.excited Q.sector h) hcut hDeq hTF hT₀ hca hinit hL hrel).1
  exact ((F.read x hx h).survives_iff (YMMassGap.Vacuum.excited Q.sector h)).mpr (hδle.trans hedge)

private lemma trace_feedback_M_eq {S : YMMassGap.Bending.Spectrum}
    {D C X J : ℝ → ℝ} {T₀ : ℝ}
    (hcut : S.cut ≤ T₀) (hD_eq : ∀ t > T₀, D t = S.D t)
    (hTF : TraceFeedbackData D C X J T₀) :
    ∀ t > T₀, TraceFeedbackData.M D C J t = S.M t := by
  intro t ht
  have ht_cut : S.cut < t := lt_of_le_of_lt hcut ht
  have hSD : HasDerivAt S.D (-S.N t) t := S.deriv ht_cut
  have hD_at : HasDerivAt D (-S.N t) t :=
    hSD.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => hD_eq s hs)
  have hderiv_eq : (C t - 4 * D t - 2 * J t) / t = -S.N t :=
    (hTF.D_deriv t ht).unique hD_at
  have ht_pos : 0 < t := hTF.t_pos ht
  have hDt_pos : 0 < D t := hTF.D_pos t ht
  unfold TraceFeedbackData.M YMMassGap.Bending.Spectrum.M
  rw [← hD_eq t ht]
  have hmul : C t - 4 * D t - 2 * J t = -t * S.N t := by
    have := congrArg (· * t) hderiv_eq
    rw [div_mul_cancel₀ _ ht_pos.ne'] at this
    linarith
  rw [hmul]
  field_simp [ht_pos.ne', hDt_pos.ne']

theorem trace_feedback_to_flexibility_bridge
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    (p : F.Predictions) {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (model rem floor : ∀ x, ∀ _ : x ∈ F.probes, ∀ _ : Q.sector.center x ≠ 0, ℕ → ℝ → ℝ)
    (decomp : ∀ x hx h n t, 0 < t →
      (F.read x hx h).split.vacuum n t = model x hx h n t + rem x hx h n t)
    (rem_bound : ∀ x hx h n t, 0 < t → floor x hx h n t ≤ rem x hx h n t)
    (escaped : ∀ x hx h,
      ∃ (D C X J : ℝ → ℝ) (T₀ T a_star c : ℝ),
        (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀ ∧
        (∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t) ∧
        TraceFeedbackData D C X J T₀ ∧ T₀ < T ∧ c < a_star ∧
        a_star ≤ TraceFeedbackData.A D C T ∧
        (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
          D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) ∧
        (∀ t ≥ T,
          a_star ≤ TraceFeedbackData.A D C t →
          c + (t / T) * (TraceFeedbackData.A D C T - c) ≤ TraceFeedbackData.A D C t →
          (YMMassGap.Vacuum.detector Q.sector h).M t =
            (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t →
          ∃ ht : 0 < t, ∃ᶠ n in atTop,
            0 ≤ (F.read x hx h).split.bend n t + model x hx h n t + floor x hx h n t +
              (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine YMMassGap.Infrared.from_infrared_decomposition Q F p hδ clock model rem floor
    decomp rem_bound fun x hx h => ?_
  obtain ⟨D, C, X, J, T₀, T, a_star, c, hcut, hDeq, hTF, hT₀, hca, hinit, hL, hflex⟩ := escaped x hx h
  have hesc := trace_escape_linear hTF hT₀ hca hinit hL
  refine (eventually_ge_atTop T).frequently.mono fun t ht => ?_
  have htT₀ : T₀ < t := lt_of_lt_of_le hT₀ ht
  have ht_pos : 0 < t := hTF.t_pos htT₀
  have hM_eq : (YMMassGap.Vacuum.detector Q.sector h).M t =
      (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t := by
    rw [← trace_feedback_M_eq hcut hDeq hTF t htT₀]
    have hY := hTF.energy_rate_eq htT₀
    unfold TraceFeedbackData.Y at hY
    field_simp [ht_pos.ne']
    linarith
  exact hflex t ht (hesc.1 t ht) (hesc.2.1 t ht) hM_eq

theorem trace_feedback_positive_model_obstruction
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    (hk : Tendsto F.κ atTop atTop)
    {x : Q.H} (hx : x ∈ F.probes) (h : Q.sector.center x ≠ 0)
    {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (hcut : (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀)
    (hD_eq : ∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2)
    {t : ℝ} (htT : T ≤ t)
    (hrel : (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤ TraceFeedbackData.Y D C J t - 6)
    {model rem : ℕ → ℝ}
    (hdecomp : ∀ n, (F.read x hx h).split.vacuum n t = model n + rem n)
    (hmodel : ∀ n, 0 ≤ model n) :
    (YMMassGap.Vacuum.detector Q.sector h).M t =
      (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t ∧
    (6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t ≤
      (YMMassGap.Vacuum.detector Q.sector h).M t ∧
    (∀ᶠ n in atTop,
      rem n < -(F.κ n * ((6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t)) / 4) ∧
    (0 ≤ 6 + (5 / 3 : ℝ) * c →
      ∀ᶠ n in atTop,
        rem n < -(F.κ n * (5 * (TraceFeedbackData.A D C T - c) / (3 * T))) / 4) := by
  have htT₀ : T₀ < t := lt_of_lt_of_le hT₀ htT
  have ht_pos : 0 < t := hTF.t_pos htT₀
  have hT_pos : 0 < T := hTF.t_pos hT₀
  have hM_tf := trace_feedback_M_eq hcut hD_eq hTF t htT₀
  have hM_id : (YMMassGap.Vacuum.detector Q.sector h).M t =
      (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t := by
    rw [← hM_tf]
    have hY := hTF.energy_rate_eq htT₀
    unfold TraceFeedbackData.Y at hY
    field_simp [ht_pos.ne']
    linarith
  have hA_lin : c + (t / T) * (TraceFeedbackData.A D C T - c) ≤ TraceFeedbackData.A D C t :=
    (trace_escape_linear hTF hT₀ hca hinit hL).2.1 t htT
  have hM_ge : (6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t ≤
      (YMMassGap.Vacuum.detector Q.sector h).M t := by
    rw [← hM_tf, div_le_iff₀ ht_pos]
    have hY_def : TraceFeedbackData.Y D C J t = t * TraceFeedbackData.M D C J t := rfl
    linarith
  have hobs := (YMMassGap.Infrared.positive_model_forces_diverging_negative_remainder
    Q F hk hx h ht_pos hdecomp hmodel).2
  have hrem_exact : ∀ᶠ n in atTop,
      rem n < -(F.κ n * ((6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t)) / 4 := by
    filter_upwards [hobs, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
    have hmul : F.κ n * ((6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t) ≤
        F.κ n * (YMMassGap.Vacuum.detector Q.sector h).M t :=
      mul_le_mul_of_nonneg_left hM_ge hκpos.le
    linarith
  refine ⟨hM_id, hM_ge, hrem_exact, fun hc => ?_⟩
  have hrate_le : 5 * (TraceFeedbackData.A D C T - c) / (3 * T) ≤
      (6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t := by
    have hsplit : (6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t =
        (6 + (5 / 3 : ℝ) * c) / t + 5 * (TraceFeedbackData.A D C T - c) / (3 * T) := by
      field_simp [ht_pos.ne', hT_pos.ne']; ring
    rw [hsplit]
    linarith [div_nonneg hc ht_pos.le]
  filter_upwards [hrem_exact, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
  have hmul := mul_le_mul_of_nonneg_left hrate_le hκpos.le
  linarith

end Gromov.Quantum.RigidityFeedback.TraceFeedbackODE
