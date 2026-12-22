module

public import MassGap.QuantumRigidity.WeakRGBlock4D
public import MassGap.ScaleAnomaly.S3Weitzenbock
public import MassGap.ScaleAnomaly.QuantumGreenKuboUV

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators RealInnerProductSpace Topology
open Set Real Filter Topology MeasureTheory Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear YMMassGap.Torus
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock
open YMMassGap.ScaleAnomaly

namespace Results.YMSmallFieldPeierlsUVGap

section Literal4DSmallFieldFloor

private lemma smallField4_gaugeTransform_mem {L T : ℕ} [NeZero L] [NeZero T] {η : ℝ}
    (g : Site4 L T → SU2) {U : Config4 L T} (hU : U ∈ SmallField4 L T η) :
    gaugeTransform4 g U ∈ SmallField4 L T η := by
  intro x p hp
  have htr : SU2.normTrace (plaquetteHol4 (gaugeTransform4 g U) x p.1 p.2) =
      SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
    rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
  rw [htr]
  exact hU x p hp

theorem smallField_weitzenbock_floor_4d (L T : ℕ) [NeZero L] [NeZero T]
    {η c₀ β : ℝ} (hη0 : 0 ≤ η) (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hη_cone : η ≤ c₀ ^ 2 / 1800)
    (U : Config4 (2 * L) (2 * T)) (hU : U ∈ SmallField4 (2 * L) (2 * T) η) :
    let U' := gaugeTransform4 (blockTreeGaugeField4 U) U

    (η ≤ (c₀ / (2 * su2WeitzenbockCW)) ^ 2 / 2 ∧
      ∀ (x : Site4 (2 * L) (2 * T)), ∀ p ∈ plaqPairs4,
        1 - (plaquetteHol4 U x p.1 p.2).1 0 ≤ η ∧
        1 - (plaquetteHol4 U x p.1 p.2).1 0 ≤ (c₀ / (2 * su2WeitzenbockCW)) ^ 2 / 2) ∧

    (U' ∈ SmallField4 (2 * L) (2 * T) η ∧
      (∀ e, isBlockTreeLink4 e → U' e = 1) ∧
      (∀ e, isIntraBlockLink4 e →
        su2ImNormSq (U' e) ≤ 18 * η ∧
        18 * η ≤ c₀ ^ 2 / 100 ∧
        su2ChordSq (U' e) 1 ≤ 18 * η ∧
        1 - (U' e).1 0 ≤ 9 * η)) ∧

    (2 + (c₀ / 2) * β ≤ 2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β ∧
      2 < 2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β ∧
      ∀ (x : Site4 (2 * L) (2 * T)), ∀ p ∈ plaqPairs4,
        2 + (c₀ / 2) * β ≤
          2 + (c₀ - su2WeitzenbockCW *
            Real.sqrt (2 * (1 - (plaquetteHol4 U x p.1 p.2).1 0))) * β) := by
  intro U'
  have hap := su2_4d_weitzenbock_explicit_aperture.2 hc₀ hβ hη_cone
  have hU'_sf : U' ∈ SmallField4 (2 * L) (2 * T) η :=
    smallField4_gaugeTransform_mem (blockTreeGaugeField4 U) hU
  have htree := blockTreeGauge4D_smallField_link_bounds L T hη0 U hU
  have h18_le : 18 * η ≤ c₀ ^ 2 / 100 := by linarith
  have hCW_pos : 0 < su2WeitzenbockCW := su2_4d_weitzenbock_explicit_aperture.1.1
  refine ⟨⟨hap.1, fun x p hp => ?_⟩, ⟨hU'_sf, htree.1, fun e he => ?_⟩, ⟨hap.2.1, hap.2.2, fun x p hp => ?_⟩⟩
  · have hdef : 1 - (plaquetteHol4 U x p.1 p.2).1 0 ≤ η := hU x p hp
    exact ⟨hdef, hdef.trans hap.1⟩
  · have hbd := htree.2 e he
    exact ⟨hbd.2.2.2, h18_le, hbd.2.1, hbd.2.2.1⟩
  · have hdef : 1 - (plaquetteHol4 U x p.1 p.2).1 0 ≤ η := hU x p hp
    have hsqrt_le : Real.sqrt (2 * (1 - (plaquetteHol4 U x p.1 p.2).1 0)) ≤ Real.sqrt (2 * η) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul : su2WeitzenbockCW * Real.sqrt (2 * (1 - (plaquetteHol4 U x p.1 p.2).1 0)) ≤
        su2WeitzenbockCW * Real.sqrt (2 * η) :=
      mul_le_mul_of_nonneg_left hsqrt_le hCW_pos.le
    have hstep : 2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β ≤
        2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * (1 - (plaquetteHol4 U x p.1 p.2).1 0))) * β := by
      nlinarith
    exact hap.2.1.trans hstep

theorem su2_vs_u1_ricci_reserve_separation {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∀ {η β : ℝ}, 0 < β → η ≤ c₀ ^ 2 / 1800 →
      (2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β) -
        (0 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β) = 2 ∧
      2 < 2 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β ∧
      (c₀ / 2) * β ≤ 0 + (c₀ - su2WeitzenbockCW * Real.sqrt (2 * η)) * β) ∧
    (Tendsto (fun β : ℝ => (0 : ℝ) + (c₀ / 2) * β) (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧ (0 : ℝ) + (c₀ / 2) * β < ε ∧ 2 < 2 + (c₀ / 2) * β) ∧
    ((0 : ℝ) < 2) := by
  refine ⟨fun {η β} hβ hη => ?_, ⟨?_, fun ε hε => ?_⟩, by norm_num⟩
  · have hap := su2_4d_weitzenbock_explicit_aperture.2 hc₀ hβ hη
    exact ⟨by ring, hap.2.2, by linarith [hap.2.1]⟩
  · have hcont : ContinuousAt (fun β : ℝ => (0 : ℝ) + (c₀ / 2) * β) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have ht : Tendsto (fun β : ℝ => (0 : ℝ) + (c₀ / 2) * β) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · refine ⟨ε / c₀, div_pos hε hc₀, ?_, ?_⟩
    · have h1 : (c₀ / 2) * (ε / c₀) = ε / 2 := by field_simp [hc₀.ne']
      linarith
    · have h1 : 0 < (c₀ / 2) * (ε / c₀) := by positivity
      linarith

theorem smallField_inverse_gap_bound_4d {c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β) :
    0 < 1 / (2 + (c₀ / 2) * β) ∧
    1 / (2 + (c₀ / 2) * β) ≤ min (1 / 2) (2 / (c₀ * β)) ∧
    ∀ {γ : ℝ}, 2 + (c₀ / 2) * β ≤ γ →
      1 / γ ≤ 1 / (2 + (c₀ / 2) * β) ∧ 1 / γ ≤ min (1 / 2) (2 / (c₀ * β)) := by
  have hcb_pos : 0 < (c₀ / 2) * β := by positivity
  have hden_pos : 0 < 2 + (c₀ / 2) * β := by linarith
  have hle_half : 1 / (2 + (c₀ / 2) * β) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hle_lin : 1 / (2 + (c₀ / 2) * β) ≤ 2 / (c₀ * β) := by
    have h1 : 1 / (2 + (c₀ / 2) * β) ≤ 1 / ((c₀ / 2) * β) :=
      one_div_le_one_div_of_le hcb_pos (by linarith)
    have heq : 1 / ((c₀ / 2) * β) = 2 / (c₀ * β) := by field_simp [hc₀.ne', hβ.ne']
    linarith
  have hmin : 1 / (2 + (c₀ / 2) * β) ≤ min (1 / 2) (2 / (c₀ * β)) := le_min hle_half hle_lin
  refine ⟨by positivity, hmin, fun {γ} hγ => ?_⟩
  have hinv : 1 / γ ≤ 1 / (2 + (c₀ / 2) * β) := one_div_le_one_div_of_le hden_pos hγ
  exact ⟨hinv, hinv.trans hmin⟩

end Literal4DSmallFieldFloor

section TwoRegionPoincareMixture

private lemma prob_measureReal_add_compl {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) :
    μ.real G + μ.real Gᶜ = 1 := by
  have hsum : μ G + μ Gᶜ = 1 := by
    rw [measure_add_measure_compl hG, measure_univ]
  have hto := ENNReal.toReal_add (measure_ne_top μ G) (measure_ne_top μ Gᶜ)
  rw [hsum, ENNReal.toReal_one] at hto
  simpa only [Measure.real_def] using hto.symm

private lemma setIntegral_eq_zero_of_measureReal_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : μ.real s = 0) (g : Ω → ℝ) :
    ∫ ω in s, g ω ∂μ = 0 := by
  have hμs : μ s = 0 := by
    by_contra hne
    have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos hne (measure_ne_top μ s)
    rw [Measure.real_def] at hs
    linarith
  rw [Measure.restrict_eq_zero.mpr hμs, integral_zero_measure]

private lemma setIntegral_sq_sub_eq_cond_var_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) (c : ℝ) :
    let m : ℝ := (∫ ω in s, f ω ∂μ) / μ.real s
    (∫ ω in s, (f ω - c) ^ 2 ∂μ) =
      (∫ ω in s, (f ω - m) ^ 2 ∂μ) + (m - c) ^ 2 * μ.real s := by
  intro m
  by_cases hs0 : μ.real s = 0
  · rw [setIntegral_eq_zero_of_measureReal_eq_zero μ hs0,
      setIntegral_eq_zero_of_measureReal_eq_zero μ hs0, hs0, mul_zero, add_zero]
  · have hm_int : ∫ ω in s, f ω ∂μ = m * μ.real s := (div_mul_cancel₀ _ hs0).symm
    have hint_f : IntegrableOn f s μ := hf.integrableOn
    have hint_f2 : IntegrableOn (fun ω => f ω ^ 2) s μ := hf2.integrableOn
    have hint_c : ∀ a : ℝ, IntegrableOn (fun _ : Ω => a) s μ :=
      fun a => integrableOn_const (measure_ne_top μ s)
    have hint_sq : ∀ a : ℝ, IntegrableOn (fun ω => (f ω - a) ^ 2) s μ := fun a => by
      have heq : (fun ω => (f ω - a) ^ 2) = fun ω => f ω ^ 2 - (2 * a) * f ω + a ^ 2 := by
        funext ω; ring
      rw [heq]
      exact (hint_f2.sub (hint_f.const_mul (2 * a))).add (hint_c (a ^ 2))
    have hint_lin : IntegrableOn (fun ω => (2 * (m - c)) * (f ω - m)) s μ :=
      (hint_f.sub (hint_c m)).const_mul (2 * (m - c))
    have hint_12 : IntegrableOn (fun ω => (f ω - m) ^ 2 + (2 * (m - c)) * (f ω - m)) s μ :=
      (hint_sq m).add hint_lin
    have hpt : (fun ω => (f ω - c) ^ 2) =
        fun ω => ((f ω - m) ^ 2 + (2 * (m - c)) * (f ω - m)) + (m - c) ^ 2 := by
      funext ω; ring
    rw [hpt, integral_add hint_12 (hint_c ((m - c) ^ 2)),
      integral_add (hint_sq m) hint_lin, integral_const_mul,
      integral_sub hint_f (hint_c m), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, hm_int]
    ring

theorem two_region_law_of_total_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    let p : ℝ := μ.real Gᶜ
    let μ_tot : ℝ := ∫ ω, f ω ∂μ
    let μ_G : ℝ := (∫ ω in G, f ω ∂μ) / μ.real G
    let μ_B : ℝ := (∫ ω in Gᶜ, f ω ∂μ) / μ.real Gᶜ
    let v_G : ℝ := (∫ ω in G, (f ω - μ_G) ^ 2 ∂μ) / μ.real G
    let v_B : ℝ := (∫ ω in Gᶜ, (f ω - μ_B) ^ 2 ∂μ) / μ.real Gᶜ
    (0 ≤ p ∧ p ≤ 1 ∧ 1 - p = μ.real G) ∧
    (0 ≤ v_G ∧ 0 ≤ v_B) ∧
    (μ_tot = (1 - p) * μ_G + p * μ_B) ∧
    ((∫ ω, (f ω - μ_tot) ^ 2 ∂μ) =
      (1 - p) * v_G + p * v_B + p * (1 - p) * (μ_G - μ_B) ^ 2) := by
  intro p μ_tot μ_G μ_B v_G v_B
  have hsum_prob : μ.real G + μ.real Gᶜ = 1 := prob_measureReal_add_compl μ hG
  have hG_nn : 0 ≤ μ.real G := ENNReal.toReal_nonneg
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hp_le1 : p ≤ 1 := by linarith
  have h1p : 1 - p = μ.real G := by linarith
  have hvG_nn : 0 ≤ v_G :=
    div_nonneg (integral_nonneg fun ω => sq_nonneg _) hG_nn
  have hvB_nn : 0 ≤ v_B :=
    div_nonneg (integral_nonneg fun ω => sq_nonneg _) hp_nn
  have hmul_int : ∀ (s : Set Ω) (g : Ω → ℝ),
      μ.real s * ((∫ ω in s, g ω ∂μ) / μ.real s) = ∫ ω in s, g ω ∂μ := fun s g => by
    by_cases hs0 : μ.real s = 0
    · rw [hs0, zero_mul, setIntegral_eq_zero_of_measureReal_eq_zero μ hs0]
    · exact mul_div_cancel₀ _ hs0
  have hμ_tot_eq : μ_tot = (1 - p) * μ_G + p * μ_B := by
    rw [h1p]
    change (∫ ω, f ω ∂μ) = μ.real G * ((∫ ω in G, f ω ∂μ) / μ.real G) +
      μ.real Gᶜ * ((∫ ω in Gᶜ, f ω ∂μ) / μ.real Gᶜ)
    rw [hmul_int G f, hmul_int Gᶜ f, integral_add_compl hG hf]
  have hint_tot : Integrable (fun ω => (f ω - μ_tot) ^ 2) μ := by
    have heq : (fun ω => (f ω - μ_tot) ^ 2) = fun ω => f ω ^ 2 - (2 * μ_tot) * f ω + μ_tot ^ 2 := by
      funext ω; ring
    rw [heq]
    exact (hf2.sub (hf.const_mul (2 * μ_tot))).add (integrable_const (μ_tot ^ 2))
  have hsplit : (∫ ω, (f ω - μ_tot) ^ 2 ∂μ) =
      (∫ ω in G, (f ω - μ_tot) ^ 2 ∂μ) + (∫ ω in Gᶜ, (f ω - μ_tot) ^ 2 ∂μ) :=
    (integral_add_compl hG hint_tot).symm
  have hG_part : (∫ ω in G, (f ω - μ_tot) ^ 2 ∂μ) =
      (∫ ω in G, (f ω - μ_G) ^ 2 ∂μ) + (μ_G - μ_tot) ^ 2 * μ.real G :=
    setIntegral_sq_sub_eq_cond_var_add μ hf hf2 μ_tot
  have hB_part : (∫ ω in Gᶜ, (f ω - μ_tot) ^ 2 ∂μ) =
      (∫ ω in Gᶜ, (f ω - μ_B) ^ 2 ∂μ) + (μ_B - μ_tot) ^ 2 * μ.real Gᶜ :=
    setIntegral_sq_sub_eq_cond_var_add μ hf hf2 μ_tot
  have hvG_mul : (1 - p) * v_G = ∫ ω in G, (f ω - μ_G) ^ 2 ∂μ := by
    rw [h1p]; exact hmul_int G (fun ω => (f ω - μ_G) ^ 2)
  have hvB_mul : p * v_B = ∫ ω in Gᶜ, (f ω - μ_B) ^ 2 ∂μ :=
    hmul_int Gᶜ (fun ω => (f ω - μ_B) ^ 2)
  have hvar_eq : (∫ ω, (f ω - μ_tot) ^ 2 ∂μ) =
      (1 - p) * v_G + p * v_B + p * (1 - p) * (μ_G - μ_B) ^ 2 := by
    rw [hsplit, hG_part, hB_part, ← hvG_mul, ← hvB_mul, ← h1p]
    change (1 - p) * v_G + (μ_G - μ_tot) ^ 2 * (1 - p) + (p * v_B + (μ_B - μ_tot) ^ 2 * p) = _
    rw [hμ_tot_eq]
    ring
  exact ⟨⟨hp_nn, hp_le1, h1p⟩, ⟨hvG_nn, hvB_nn⟩, hμ_tot_eq, hvar_eq⟩

theorem two_region_poincare_worst_case
    {p γ_G γ_B E_G E_B v_G v_B μ_G μ_B C_br : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hEG : 0 ≤ E_G) (hEB : 0 ≤ E_B)
    (hvG : v_G ≤ (1 / γ_G) * E_G)
    (hvB : v_B ≤ (1 / γ_B) * E_B)
    (hbr : (μ_G - μ_B) ^ 2 ≤ C_br * ((1 - p) * E_G + p * E_B)) :
    let E_tot : ℝ := (1 - p) * E_G + p * E_B
    let v_tot : ℝ := (1 - p) * v_G + p * v_B + p * (1 - p) * (μ_G - μ_B) ^ 2
    v_tot ≤ (max (1 / γ_G) (1 / γ_B) + p * (1 - p) * C_br) * E_tot := by
  intro E_tot v_tot
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hG_le : (1 - p) * v_G ≤ max (1 / γ_G) (1 / γ_B) * ((1 - p) * E_G) := by
    calc (1 - p) * v_G ≤ (1 - p) * ((1 / γ_G) * E_G) := mul_le_mul_of_nonneg_left hvG h1p
      _ = (1 / γ_G) * ((1 - p) * E_G) := by ring
      _ ≤ max (1 / γ_G) (1 / γ_B) * ((1 - p) * E_G) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg h1p hEG)
  have hB_le : p * v_B ≤ max (1 / γ_G) (1 / γ_B) * (p * E_B) := by
    calc p * v_B ≤ p * ((1 / γ_B) * E_B) := mul_le_mul_of_nonneg_left hvB hp0
      _ = (1 / γ_B) * (p * E_B) := by ring
      _ ≤ max (1 / γ_G) (1 / γ_B) * (p * E_B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hp0 hEB)
  have hbr_le : p * (1 - p) * (μ_G - μ_B) ^ 2 ≤ (p * (1 - p) * C_br) * E_tot := by
    have hm := mul_le_mul_of_nonneg_left hbr (mul_nonneg hp0 h1p)
    linarith [show p * (1 - p) * (C_br * E_tot) = (p * (1 - p) * C_br) * E_tot by ring]
  dsimp only [v_tot, E_tot] at hbr_le ⊢
  linarith

theorem two_region_poincare_peierls_tilted
    {p γ_G γ_B E_G E_B v_G v_B μ_G μ_B C_br κ_deloc : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγG : 0 < γ_G) (hγB : 0 < γ_B)
    (hEB : 0 ≤ E_B)
    (hvG : v_G ≤ (1 / γ_G) * E_G)
    (hvB : v_B ≤ (1 / γ_B) * E_B)
    (hbr : (μ_G - μ_B) ^ 2 ≤ C_br * ((1 - p) * E_G + p * E_B))
    (hdeloc : E_B ≤ κ_deloc * ((1 - p) * E_G + p * E_B)) :
    let E_tot : ℝ := (1 - p) * E_G + p * E_B
    let v_tot : ℝ := (1 - p) * v_G + p * v_B + p * (1 - p) * (μ_G - μ_B) ^ 2
    v_tot ≤ (1 / γ_G + (p * κ_deloc) / γ_B + p * (1 - p) * C_br) * E_tot := by
  intro E_tot v_tot
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hG_le : (1 - p) * v_G ≤ (1 / γ_G) * E_tot := by
    have h1 : (1 - p) * v_G ≤ (1 / γ_G) * ((1 - p) * E_G) := by
      have hm := mul_le_mul_of_nonneg_left hvG h1p
      linarith [show (1 - p) * ((1 / γ_G) * E_G) = (1 / γ_G) * ((1 - p) * E_G) by ring]
    have h2 : (1 - p) * E_G ≤ E_tot := by
      dsimp only [E_tot]; linarith [mul_nonneg hp0 hEB]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hB_le : p * v_B ≤ ((p * κ_deloc) / γ_B) * E_tot := by
    have h1 : p * v_B ≤ (p / γ_B) * E_B := by
      have hm := mul_le_mul_of_nonneg_left hvB hp0
      linarith [show p * ((1 / γ_B) * E_B) = (p / γ_B) * E_B by ring]
    have h2 : (p / γ_B) * E_B ≤ (p / γ_B) * (κ_deloc * E_tot) :=
      mul_le_mul_of_nonneg_left hdeloc (by positivity)
    have h3 : (p / γ_B) * (κ_deloc * E_tot) = ((p * κ_deloc) / γ_B) * E_tot := by ring
    linarith
  have hbr_le : p * (1 - p) * (μ_G - μ_B) ^ 2 ≤ (p * (1 - p) * C_br) * E_tot := by
    have hm := mul_le_mul_of_nonneg_left hbr (mul_nonneg hp0 h1p)
    linarith [show p * (1 - p) * (C_br * E_tot) = (p * (1 - p) * C_br) * E_tot by ring]
  dsimp only [v_tot]
  linarith

theorem two_region_conditional_poincare_mixture {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G)
    {f e : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (he : Integrable e μ) (he_nn : ∀ ω, 0 ≤ e ω)
    {γ_G γ_B C_br : ℝ} (hγG : 0 < γ_G) (hγB : 0 < γ_B)
    (hvG : ((∫ ω in G, (f ω - (∫ x in G, f x ∂μ) / μ.real G) ^ 2 ∂μ) / μ.real G) ≤
      (1 / γ_G) * ((∫ ω in G, e ω ∂μ) / μ.real G))
    (hvB : ((∫ ω in Gᶜ, (f ω - (∫ x in Gᶜ, f x ∂μ) / μ.real Gᶜ) ^ 2 ∂μ) / μ.real Gᶜ) ≤
      (1 / γ_B) * ((∫ ω in Gᶜ, e ω ∂μ) / μ.real Gᶜ))
    (hbr : ((∫ ω in G, f ω ∂μ) / μ.real G - (∫ ω in Gᶜ, f ω ∂μ) / μ.real Gᶜ) ^ 2 ≤
      C_br * (∫ ω, e ω ∂μ)) :
    let p : ℝ := μ.real Gᶜ
    let E_tot : ℝ := ∫ ω, e ω ∂μ
    let E_G : ℝ := (∫ ω in G, e ω ∂μ) / μ.real G
    let E_B : ℝ := (∫ ω in Gᶜ, e ω ∂μ) / μ.real Gᶜ
    let μ_tot : ℝ := ∫ ω, f ω ∂μ
    (E_tot = (1 - p) * E_G + p * E_B) ∧
    ((∫ ω, (f ω - μ_tot) ^ 2 ∂μ) ≤
      (max (1 / γ_G) (1 / γ_B) + p * (1 - p) * C_br) * E_tot) ∧
    (∀ {κ_deloc : ℝ}, E_B ≤ κ_deloc * E_tot →
      (∫ ω, (f ω - μ_tot) ^ 2 ∂μ) ≤
        (1 / γ_G + (p * κ_deloc) / γ_B + p * (1 - p) * C_br) * E_tot) := by
  intro p E_tot E_G E_B μ_tot
  have hltv := two_region_law_of_total_variance μ hG hf hf2
  have hp0 : 0 ≤ p := hltv.1.1
  have hp1 : p ≤ 1 := hltv.1.2.1
  have h1p : 1 - p = μ.real G := hltv.1.2.2
  have hEG_nn : 0 ≤ E_G := div_nonneg (integral_nonneg he_nn) ENNReal.toReal_nonneg
  have hEB_nn : 0 ≤ E_B := div_nonneg (integral_nonneg he_nn) ENNReal.toReal_nonneg
  have hmul_int : ∀ (s : Set Ω),
      μ.real s * ((∫ ω in s, e ω ∂μ) / μ.real s) = ∫ ω in s, e ω ∂μ := fun s => by
    by_cases hs0 : μ.real s = 0
    · rw [hs0, zero_mul, setIntegral_eq_zero_of_measureReal_eq_zero μ hs0]
    · exact mul_div_cancel₀ _ hs0
  have hE_eq : E_tot = (1 - p) * E_G + p * E_B := by
    rw [h1p]
    change (∫ ω, e ω ∂μ) = μ.real G * ((∫ ω in G, e ω ∂μ) / μ.real G) +
      μ.real Gᶜ * ((∫ ω in Gᶜ, e ω ∂μ) / μ.real Gᶜ)
    rw [hmul_int G, hmul_int Gᶜ, integral_add_compl hG he]
  have hbr' : ((∫ ω in G, f ω ∂μ) / μ.real G - (∫ ω in Gᶜ, f ω ∂μ) / μ.real Gᶜ) ^ 2 ≤
      C_br * ((1 - p) * E_G + p * E_B) := by
    rwa [← hE_eq]
  refine ⟨hE_eq, ?_, fun {κ_deloc} hdeloc => ?_⟩
  · rw [hltv.2.2.2, hE_eq]
    exact two_region_poincare_worst_case hp0 hp1 hEG_nn hEB_nn hvG hvB hbr'
  · rw [hltv.2.2.2, hE_eq]
    rw [hE_eq] at hdeloc
    exact two_region_poincare_peierls_tilted hp0 hp1 hγG hγB hEB_nn hvG hvB hbr' hdeloc

theorem two_region_poincare_localization_sharpness
    {p E_B γ_B : ℝ} (hp : 0 < p) (hEB : 0 < E_B) :
    let E_tot : ℝ := (1 - p) * 0 + p * E_B
    E_tot = p * E_B ∧
    E_B = (1 / p) * E_tot ∧
    (p * (1 / p)) / γ_B = 1 / γ_B ∧
    ∀ κ_deloc : ℝ, E_B ≤ κ_deloc * E_tot → 1 / p ≤ κ_deloc := by
  intro E_tot
  have hEtot : E_tot = p * E_B := by dsimp only [E_tot]; ring
  refine ⟨hEtot, ?_, ?_, fun κ_deloc hκ => ?_⟩
  · rw [hEtot]; field_simp [hp.ne']
  · field_simp [hp.ne']
  · rw [hEtot] at hκ
    rw [div_le_iff₀ hp]
    have h1 : 1 * E_B ≤ (κ_deloc * p) * E_B := by linarith
    have h2 := le_of_mul_le_mul_right h1 hEB
    linarith

theorem smallField_variance_decomposition_4d (L T : ℕ) [NeZero L] [NeZero T]
    (μ : Measure (Config4 (2 * L) (2 * T))) [IsProbabilityMeasure μ]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {f : Config4 (2 * L) (2 * T) → ℝ} (hf : Continuous f) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let p : ℝ := μ.real SFᶜ
    let μ_tot : ℝ := ∫ U, f U ∂μ
    let μ_G : ℝ := (∫ U in SF, f U ∂μ) / μ.real SF
    let μ_B : ℝ := (∫ U in SFᶜ, f U ∂μ) / μ.real SFᶜ
    let v_G : ℝ := (∫ U in SF, (f U - μ_G) ^ 2 ∂μ) / μ.real SF
    let v_B : ℝ := (∫ U in SFᶜ, (f U - μ_B) ^ 2 ∂μ) / μ.real SFᶜ
    (0 ≤ p ∧ p ≤ 1 ∧ 1 - p = μ.real SF) ∧
    (0 ≤ v_G ∧ 0 ≤ v_B) ∧
    (μ_tot = (1 - p) * μ_G + p * μ_B) ∧
    ((∫ U, (f U - μ_tot) ^ 2 ∂μ) =
      (1 - p) * v_G + p * v_B + p * (1 - p) * (μ_G - μ_B) ^ 2) := by
  have hSF_meas : MeasurableSet (SmallField4 (2 * L) (2 * T) η) :=
    (wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.2.2.1.measurableSet
  have hf_int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun U => f U ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact two_region_law_of_total_variance μ hSF_meas hf_int hf2_int

end TwoRegionPoincareMixture

section PeierlsTiltedSubAFBarrier

private lemma geom_sum_succ_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, r ^ (m + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have htelesc : (∑ m ∈ Finset.range K, r ^ (m + 1)) * (1 - r) = r - r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, add_mul, ihn]
      ring
  rw [htelesc]
  linarith [pow_nonneg hr0 (K + 1)]

private lemma weighted_geom_sum_succ_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htelesc : (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) * (1 - r) =
      (∑ m ∈ Finset.range K, r ^ (m + 1)) - (K : ℝ) * r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) * (1 - r) ≤ r / (1 - r) := by
    rw [htelesc]
    have hnn : 0 ≤ (K : ℝ) * r ^ (K + 1) := mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hr0 _)
    linarith [geom_sum_succ_le' hr0 hr1 K]
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  have h2 := mul_le_mul_of_nonneg_right h1 h1r.le
  have h3 : r / (1 - r) * (1 - r) = r := div_mul_cancel₀ r h1r.ne'
  nlinarith

private lemma four_scale_unroll' {X b : ℕ → ℝ} (K : ℕ)
    (hstep : ∀ j < K, X j ≤ b j + 4 * X (j + 1)) :
    X 0 ≤ (4 : ℝ) ^ K * (X K + ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m)) := by
  induction K generalizing X b with
  | zero => simp
  | succ K ih =>
    have h0 := hstep 0 (Nat.succ_pos K)
    have hshift := ih (X := fun j => X (j + 1)) (b := fun j => b (j + 1))
      (fun j hj => hstep (j + 1) (Nat.succ_lt_succ hj))
    have hsum_eq : ∑ m ∈ Finset.range (K + 1), (4 : ℝ)⁻¹ ^ (m + 1) * b (K - m) =
        (∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) +
        (4 : ℝ)⁻¹ ^ (K + 1) * b 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < K := Finset.mem_range.mp hm
      have hidx : K - m = K - 1 - m + 1 := by omega
      rw [hidx]
    have hcancel : (4 : ℝ) ^ (K + 1) * ((4 : ℝ)⁻¹ ^ (K + 1) * b 0) = b 0 := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    have hmul4 : 4 * X 1 ≤ (4 : ℝ) ^ (K + 1) *
        (X (K + 1) + ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hshift (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * X 1 ≤ 4 * ((4 : ℝ) ^ K * (X (K + 1) +
            ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1))) := h1
        _ = (4 : ℝ) ^ (K + 1) * (X (K + 1) +
            ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) := by
            rw [pow_succ']; ring
    have hsub_eq : K + 1 - 1 = K := Nat.add_sub_cancel K 1
    rw [hsub_eq, hsum_eq]
    linarith

theorem peierls_tilted_subexp_barrier_recursion (g : Gauge)
    {κ β_UV c₁ A_P c_P A_B α_B C_UV : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hc₁ : 0 < c₁)
    (hAP : 0 ≤ A_P) (hAB : 0 ≤ A_B) (hCUV : 0 ≤ C_UV)
    (hα_lt : α_B < c_P + 1 / (κ * afBetaSlope g)) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    let α_net : ℝ := max 0 (α_B - c_P)
    let r : ℝ := Real.exp (α_net * Δβ) / 4
    let M : ℝ :=
      1 / (3 * c₁) +
      A_P * A_B * Real.exp (α_net * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
    0 < r ∧ r < 1 ∧ 0 < M ∧
    ∀ (K : ℕ) (β_seq C γ_fluct : ℕ → ℝ),
      (∀ j ≤ K, 0 < β_seq j) →
      β_seq K ≤ β_UV →
      (∀ j < K, β_seq j ≤ β_UV + Δβ * ((K - j : ℕ) : ℝ)) →
      (∀ j < K, C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j)) * C (j + 1)) →
      (∀ j < K, 1 / γ_fluct j ≤
        1 / (2 + c₁ * β_seq j) +
        A_P * Real.exp (-(c_P * β_seq j)) * (A_B * Real.exp (α_B * β_seq j))) →
      C K ≤ C_UV →
      β_seq 0 * C 0 ≤ (4 : ℝ) ^ K * (β_UV * C_UV + M) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  have hΔβ_pos : 0 < Δβ := by positivity
  set α_net : ℝ := max 0 (α_B - c_P)
  have hα_net0 : 0 ≤ α_net := le_max_left _ _
  have hα_net_lt : α_net < 1 / (κ * afBetaSlope g) :=
    max_lt (by positivity) (by linarith)
  set r : ℝ := Real.exp (α_net * Δβ) / 4
  have hr_pos : 0 < r := by positivity
  have hαΔβ_lt : α_net * Δβ < 2 * Real.log 2 := by
    have h1 : α_net * (κ * afBetaSlope g) < 1 := (lt_div_iff₀ (mul_pos hκ hb₀)).mp hα_net_lt
    have h2 : α_net * Δβ = (α_net * (κ * afBetaSlope g)) * (2 * Real.log 2) := by
      dsimp only [Δβ]; ring
    rw [h2]
    nlinarith
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by norm_num : (0 : ℝ) < 4)]
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by norm_num)]
      norm_num
    rw [← h4]
    exact Real.exp_lt_exp.mpr hαΔβ_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  set M : ℝ :=
    1 / (3 * c₁) +
    A_P * A_B * Real.exp (α_net * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : 0 < 1 / (3 * c₁) := by positivity
    have h2 : 0 ≤ A_P * A_B * Real.exp (α_net * β_UV) *
        (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2) := by positivity
    linarith
  refine ⟨hr_pos, hr_lt1, hM_pos, fun K β_seq C γ_fluct hβ_pos hβ_end hβ_le hstep hbar hanc => ?_⟩
  let X : ℕ → ℝ := fun j => β_seq j * C j
  let b : ℕ → ℝ := fun j => β_seq j * (1 / γ_fluct j)
  have hX_step : ∀ j < K, X j ≤ b j + 4 * X (j + 1) := by
    intro j hj
    have hβj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    have hm := mul_le_mul_of_nonneg_left (hstep j hj) hβj.le
    have heq : β_seq j * (1 / γ_fluct j + 4 * (β_seq (j + 1) / β_seq j) * C (j + 1)) =
        β_seq j * (1 / γ_fluct j) + 4 * (β_seq (j + 1) * C (j + 1)) := by
      field_simp [hβj.ne']
    dsimp only [X, b]
    linarith
  have hunroll := four_scale_unroll' K hX_step
  have hXK_le : X K ≤ β_UV * C_UV := by
    dsimp only [X]
    exact (mul_le_mul_of_nonneg_left hanc (hβ_pos K le_rfl).le).trans
      (mul_le_mul_of_nonneg_right hβ_end hCUV)
  have hterm : ∀ m ∈ Finset.range K,
      (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m) ≤
        (4 : ℝ)⁻¹ ^ (m + 1) * (1 / c₁) +
        A_P * A_B * Real.exp (α_net * β_UV) *
          (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
    intro m hm
    have hm_lt : m < K := Finset.mem_range.mp hm
    set j : ℕ := K - 1 - m
    have hj_lt : j < K := by omega
    have hKj : K - j = m + 1 := by omega
    have hβj_pos : 0 < β_seq j := hβ_pos j hj_lt.le
    have hβj_le : β_seq j ≤ β_UV + Δβ * ((m + 1 : ℕ) : ℝ) := by
      simpa only [hKj] using hβ_le j hj_lt

    have hsf_term : β_seq j * (1 / (2 + c₁ * β_seq j)) ≤ 1 / c₁ := by
      have hcb_pos : 0 < c₁ * β_seq j := mul_pos hc₁ hβj_pos
      have hinv : 1 / (2 + c₁ * β_seq j) ≤ 1 / (c₁ * β_seq j) :=
        one_div_le_one_div_of_le hcb_pos (by linarith)
      have hm1 := mul_le_mul_of_nonneg_left hinv hβj_pos.le
      have heq : β_seq j * (1 / (c₁ * β_seq j)) = 1 / c₁ := by field_simp [hc₁.ne', hβj_pos.ne']
      linarith

    have hexp_comb : Real.exp (-(c_P * β_seq j)) * Real.exp (α_B * β_seq j) ≤
        Real.exp (α_net * β_UV) * Real.exp (α_net * Δβ) ^ (m + 1) := by
      have hcomb : Real.exp (-(c_P * β_seq j)) * Real.exp (α_B * β_seq j) =
          Real.exp ((α_B - c_P) * β_seq j) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hcomb]
      have hnet_le : (α_B - c_P) * β_seq j ≤ α_net * β_seq j :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hβj_pos.le
      calc Real.exp ((α_B - c_P) * β_seq j)
          ≤ Real.exp (α_net * β_seq j) := Real.exp_le_exp.mpr hnet_le
        _ ≤ Real.exp (α_net * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβj_le hα_net0)
        _ = Real.exp (α_net * β_UV + ((m + 1 : ℕ) : ℝ) * (α_net * Δβ)) := by congr 1; ring
        _ = Real.exp (α_net * β_UV) * Real.exp (((m + 1 : ℕ) : ℝ) * (α_net * Δβ)) := Real.exp_add _ _
        _ = Real.exp (α_net * β_UV) * Real.exp (α_net * Δβ) ^ (m + 1) := by rw [Real.exp_natCast_mul]
    have hisl_term : β_seq j * (A_P * Real.exp (-(c_P * β_seq j)) * (A_B * Real.exp (α_B * β_seq j))) ≤
        (A_P * A_B) * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
          (Real.exp (α_net * β_UV) * Real.exp (α_net * Δβ) ^ (m + 1)) := by
      have hrew : β_seq j * (A_P * Real.exp (-(c_P * β_seq j)) * (A_B * Real.exp (α_B * β_seq j))) =
          β_seq j * ((A_P * A_B) * (Real.exp (-(c_P * β_seq j)) * Real.exp (α_B * β_seq j))) := by ring
      rw [hrew]
      have h1 := mul_le_mul hβj_le
        (mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg hAP hAB))
        (by positivity) (by positivity)
      linarith
    have hbj : b j ≤ 1 / c₁ + (A_P * A_B) * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (α_net * β_UV) * Real.exp (α_net * Δβ) ^ (m + 1)) := by
      dsimp only [b]
      have hm1 := mul_le_mul_of_nonneg_left (hbar j hj_lt) hβj_pos.le
      rw [mul_add] at hm1
      linarith
    have hr_pow : (4 : ℝ)⁻¹ ^ (m + 1) * Real.exp (α_net * Δβ) ^ (m + 1) = r ^ (m + 1) := by
      rw [← mul_pow]; congr 1; dsimp only [r]; ring
    calc (4 : ℝ)⁻¹ ^ (m + 1) * b j
        ≤ (4 : ℝ)⁻¹ ^ (m + 1) * (1 / c₁ + (A_P * A_B) * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
            (Real.exp (α_net * β_UV) * Real.exp (α_net * Δβ) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = (4 : ℝ)⁻¹ ^ (m + 1) * (1 / c₁) +
          A_P * A_B * Real.exp (α_net * β_UV) * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
            ((4 : ℝ)⁻¹ ^ (m + 1) * Real.exp (α_net * Δβ) ^ (m + 1)) := by ring
      _ = (4 : ℝ)⁻¹ ^ (m + 1) * (1 / c₁) +
          A_P * A_B * Real.exp (α_net * β_UV) *
            (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
          rw [hr_pow]; ring
  have hsum4 : ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) ≤ 1 / 3 := by
    have h := geom_sum_succ_le' (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num) K
    linarith [show (4 : ℝ)⁻¹ / (1 - (4 : ℝ)⁻¹) = 1 / 3 by norm_num]
  have hsum_le : ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m) ≤ M := by
    calc ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m)
        ≤ ∑ m ∈ Finset.range K,
            ((4 : ℝ)⁻¹ ^ (m + 1) * (1 / c₁) +
              A_P * A_B * Real.exp (α_net * β_UV) *
                (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)))) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1)) * (1 / c₁) +
          A_P * A_B * Real.exp (α_net * β_UV) *
            (β_UV * (∑ m ∈ Finset.range K, r ^ (m + 1)) +
              Δβ * (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 3) * (1 / c₁) +
          A_P * A_B * Real.exp (α_net * β_UV) *
            (β_UV * (r / (1 - r)) + Δβ * (r / (1 - r) ^ 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hsum4 (by positivity)) ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (geom_sum_succ_le' hr_pos.le hr_lt1 K) hβUV.le)
            (mul_le_mul_of_nonneg_left (weighted_geom_sum_succ_le' hr_pos.le hr_lt1 K) hΔβ_pos.le)
      _ = M := by dsimp only [M]; ring
  exact hunroll.trans (mul_le_mul_of_nonneg_left (add_le_add hXK_le hsum_le) (by positivity))

theorem peierls_tilted_subexp_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV c₁ A_P c_P A_B α_B C_UV a₀ : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hc₁ : 0 < c₁)
    (hAP : 0 ≤ A_P) (hAB : 0 ≤ A_B) (hCUV : 0 ≤ C_UV) (ha₀ : 0 < a₀)
    (hα_lt : α_B < c_P + 1 / (κ * afBetaSlope g))
    (K : ℕ → ℕ) (β_seq C γ_fluct : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hβ_traj : ∀ k, ∀ j < K k,
      β_seq k j ≤ β_UV + (2 * κ * afBetaSlope g * Real.log 2) * ((K k - j : ℕ) : ℝ))
    (hK_le : ∀ k, (K k : ℝ) ≤ (β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1))
    (hbar : ∀ k, ∀ j < K k,
      1 / γ_fluct k j ≤
        1 / (2 + c₁ * β_seq k j) +
        A_P * Real.exp (-(c_P * β_seq k j)) * (A_B * Real.exp (α_B * β_seq k j)))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrec_all := peierls_tilted_subexp_barrier_recursion g hκ hβUV hc₁ hAP hAB hCUV hα_lt
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  set α_net : ℝ := max 0 (α_B - c_P)
  set r : ℝ := Real.exp (α_net * Δβ) / 4
  set M : ℝ :=
    1 / (3 * c₁) +
    A_P * A_B * Real.exp (α_net * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
  have hM_pos : 0 < M := hrec_all.2.2.1
  set M_eff : ℝ := β_UV * C_UV + M
  have hMeff_pos : 0 < M_eff := by positivity
  set c_eff : ℝ := 1 / (4 * M_eff)
  have hceff_pos : 0 < c_eff := by positivity
  set Δ : ℝ := Real.sqrt c_eff / a₀
  have hΔ_pos : 0 < Δ := div_pos (Real.sqrt_pos.mpr hceff_pos) ha₀
  have hBound : ∀ k, Δ * a k ≤ m k := by
    intro k
    have hrec : β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff :=
      hrec_all.2.2.2 (K k) (β_seq k) (C k) (γ_fluct k)
        (hβ_pos k) (hβ_end k) (hβ_traj k) (hstep k) (hbar k) (hanchor k)
    have h4K : (4 : ℝ) ^ (K k) ≤ 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      have h4eq : (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hexp_le : ((K k) : ℝ) * (2 * Real.log 2) ≤
          2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
        have hmul := mul_le_mul_of_nonneg_right (hK_le k) (by positivity : 0 ≤ 2 * Real.log 2)
        have hsimp : ((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1) * (2 * Real.log 2) =
            2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
          field_simp [hκ.ne', hb₀.ne', hlog2.ne']; ring
        linarith
      have h4e : Real.exp (2 * Real.log 2) = 4 := by
        rw [show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by norm_num)]
        norm_num
      calc (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := h4eq
        _ ≤ Real.exp (2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (2 * Real.log 2) * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_add _ _
        _ = 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by rw [h4e]
    have hBC_le : β_seq k 0 * C k 0 ≤ 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      calc β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := hrec
        _ ≤ (4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) * M_eff :=
            mul_le_mul_of_nonneg_right h4K hMeff_pos.le
        _ = 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by ring
    have hBC_pos : 0 < β_seq k 0 * C k 0 := mul_pos (hβ_pos k 0 (Nat.zero_le _)) (hC0_pos k)
    have hinv_le : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) ≤
        1 / (β_seq k 0 * C k 0) := by
      have h1 := one_div_le_one_div_of_le hBC_pos hBC_le
      have hlhs : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          1 / (4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) := by
        change 1 / (4 * M_eff) * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) = _
        rw [Real.exp_neg]
        field_simp [hMeff_pos.ne', (Real.exp_pos _).ne']
      rwa [hlhs]
    have hsqrt_le : Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) ≤
        Real.sqrt (1 / (β_seq k 0 * C k 0)) := by
      have hexp_sq : Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          (Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt (c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        rw [Real.sqrt_mul hceff_pos.le, hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hinv_le
    have ha_mul : Δ * a k ≤ Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
      have h1 := mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      have h2 : Δ * (a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        dsimp only [Δ]; field_simp [ha₀.ne']
      linarith
    exact (ha_mul.trans hsqrt_le).trans (hMassExact k)
  have hCont := Survival.of_frequent hScale hTransfer hΔ_pos (Frequently.of_forall hBound)
  refine ⟨Δ, hΔ_pos, hCont, fun S₀ hvac horth => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hCont S₀ hvac horth
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

theorem su2_peierls_tilted_ceiling_gt (c_P : ℝ) :
    c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) =
      6 * Real.pi ^ 2 / 11 + c_P ∧
    (538 / 100 : ℝ) + c_P <
      c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) ∧
    (0 < c_P →
      6 * Real.pi ^ 2 / 11 <
        c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge)) := by
  have heq : 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) =
      6 * Real.pi ^ 2 / 11 := by
    unfold afBetaSlope
    have hca : YMMassGap.ContinuumTarget.Assembly.su2Gauge.ca = 2 := rfl
    rw [hca]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    field_simp [hpi_pos.ne']
    ring
  have hgt := su2_subexp_barrier_ceiling_gt_five
  refine ⟨by linarith, by linarith, fun hcP => by linarith⟩

theorem su2_peierls_tilted_continuum_gap
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {β_UV c₁ A_P c_P A_B α_B C_UV a₀ : ℝ}
    (hβUV : 0 < β_UV) (hc₁ : 0 < c₁)
    (hAP : 0 ≤ A_P) (hAB : 0 ≤ A_B) (hCUV : 0 ≤ C_UV) (ha₀ : 0 < a₀)
    (hα_le : α_B ≤ (538 / 100 : ℝ) + c_P)
    (K : ℕ → ℕ) (β_seq C γ_fluct : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hβ_traj : ∀ k, ∀ j < K k,
      β_seq k j ≤ β_UV +
        (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) *
          ((K k - j : ℕ) : ℝ))
    (hK_le : ∀ k,
      (K k : ℝ) ≤ (β_seq k 0 - β_UV) /
        (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1))
    (hbar : ∀ k, ∀ j < K k,
      1 / γ_fluct k j ≤
        1 / (2 + c₁ * β_seq k j) +
        A_P * Real.exp (-(c_P * β_seq k j)) * (A_B * Real.exp (α_B * β_seq k j)))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) /
      (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  peierls_tilted_subexp_continuum_gap YMMassGap.ContinuumTarget.Assembly.su2Gauge
    hScale hTransfer (by norm_num : (0 : ℝ) < 4) hβUV hc₁ hAP hAB hCUV ha₀
    (lt_of_le_of_lt hα_le (su2_peierls_tilted_ceiling_gt c_P).2.1)
    K β_seq C γ_fluct hβ_pos hβ_end hβ_traj hK_le hstep hbar hanchor hC0_pos hTune hMassExact

theorem peierls_tilted_superexp_beats_ceiling_lift (g : Gauge)
    {κ β_UV c₁ A_P c_P A_B : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hc₁ : 0 < c₁) (hAP : 0 ≤ A_P) (hAB : 0 ≤ A_B) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    (∀ {α_B : ℝ}, α_B ≤ c_P →
      let α_net : ℝ := max 0 (α_B - c_P)
      let r : ℝ := Real.exp (α_net * Δβ) / 4
      α_net = 0 ∧ r = 1 / 4 ∧
      1 / (3 * c₁) +
        A_P * A_B * Real.exp (α_net * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2) =
      1 / (3 * c₁) + A_P * A_B * (β_UV / 3 + 4 * Δβ / 9)) ∧
    (0 < c_P →
      ∃ α_B : ℝ,
        1 / (κ * afBetaSlope g) < α_B ∧
        α_B < c_P + 1 / (κ * afBetaSlope g) ∧
        Real.exp (max 0 (α_B - c_P) * Δβ) / 4 < 1) := by
  intro Δβ
  refine ⟨fun {α_B} hle => ?_, fun hcP => ?_⟩
  · have hnet : max (0 : ℝ) (α_B - c_P) = 0 := max_eq_left (by linarith)
    have hr : Real.exp (max (0 : ℝ) (α_B - c_P) * Δβ) / 4 = 1 / 4 := by
      rw [hnet, zero_mul, Real.exp_zero]
    refine ⟨hnet, hr, ?_⟩
    simp only [hnet, zero_mul, Real.exp_zero, mul_one]
    ring
  · refine ⟨1 / (κ * afBetaSlope g) + c_P / 2, by linarith, by linarith, ?_⟩
    have hrec := peierls_tilted_subexp_barrier_recursion g hκ hβUV hc₁ hAP hAB le_rfl
      (c_P := c_P) (α_B := 1 / (κ * afBetaSlope g) + c_P / 2) (by linarith)
    exact hrec.2.1

end PeierlsTiltedSubAFBarrier

section IntegratedCurvatureAndSubPeierlsUV

def su2NormalizedBE (lam_act β : ℝ) : ℝ := lam_act + 2 / β

def u1NormalizedBE (lam_act : ℝ) : ℝ := lam_act

theorem ricci_boosted_be_threshold_su2_vs_u1 :
    (∀ {lam_act β : ℝ}, 0 < β →
      β * su2NormalizedBE lam_act β = β * lam_act + 2 ∧
      β * u1NormalizedBE lam_act = β * lam_act ∧
      su2NormalizedBE lam_act β - u1NormalizedBE lam_act = 2 / β ∧
      (0 < su2NormalizedBE lam_act β ↔ -(2 / β) < lam_act) ∧
      (0 < u1NormalizedBE lam_act ↔ 0 < lam_act)) ∧
    (∀ {lam_act β : ℝ}, 0 < β → -(2 / β) < lam_act → lam_act ≤ 0 →
      0 < su2NormalizedBE lam_act β ∧
      0 < β * su2NormalizedBE lam_act β ∧
      u1NormalizedBE lam_act ≤ 0 ∧
      β * u1NormalizedBE lam_act ≤ 0) ∧
    (∀ {lam_act β : ℝ}, (38 / 10 : ℝ) ≤ β → β ≤ 5 →
      (2 / 5 : ℝ) ≤ 2 / β ∧ 2 / β ≤ 10 / 19 ∧
      (-(2 / 5 : ℝ) < lam_act → lam_act ≤ 0 →
        0 < su2NormalizedBE lam_act β ∧ u1NormalizedBE lam_act ≤ 0)) := by
  refine ⟨fun {lam_act β} hβ => ?_, fun {lam_act β} hβ hlo hhi => ?_, fun {lam_act β} hβlo hβhi => ?_⟩
  · unfold su2NormalizedBE u1NormalizedBE
    refine ⟨by field_simp [hβ.ne'], rfl, by ring,
      ⟨fun h => by linarith, fun h => by linarith⟩, Iff.rfl⟩
  · have hpos : 0 < su2NormalizedBE lam_act β := by unfold su2NormalizedBE; linarith
    refine ⟨hpos, mul_pos hβ hpos, hhi, mul_nonpos_of_nonneg_of_nonpos hβ.le hhi⟩
  · have hβ_pos : 0 < β := by linarith
    have hlo_div : (2 / 5 : ℝ) ≤ 2 / β :=
      div_le_div_of_nonneg_left (by norm_num) hβ_pos hβhi
    have hhi_div : 2 / β ≤ 10 / 19 := by
      have h1 : 2 / β ≤ 2 / (38 / 10 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβlo
      linarith [show (2 : ℝ) / (38 / 10 : ℝ) = 10 / 19 by norm_num]
    refine ⟨hlo_div, hhi_div, fun hlam_lo hlam_hi => ⟨?_, hlam_hi⟩⟩
    unfold su2NormalizedBE
    linarith

theorem peierls_beats_subpeierls_exp_island_beta_uv
    {A_P c_P A_B α_B c₁ ε : ℝ}
    (hAP : 0 ≤ A_P) (hAB : 0 ≤ A_B) (hgap : α_B < c_P)
    (hc₁ : 0 < c₁) (hε : 0 < ε) :
    let β_isl : ℝ := (1 / (c_P - α_B)) * Real.log (1 + A_P * A_B / ε)
    let β_UV : ℝ := max β_isl (1 / (c₁ * ε))
    0 < β_UV ∧
    (∀ β : ℝ, β_isl ≤ β →
      A_P * Real.exp (-(c_P * β)) * (A_B * Real.exp (α_B * β)) ≤ ε) ∧
    (∀ β : ℝ, β_UV ≤ β →
      1 / (2 + c₁ * β) ≤ ε ∧
      1 / (2 + c₁ * β) + A_P * Real.exp (-(c_P * β)) * (A_B * Real.exp (α_B * β)) ≤ 2 * ε) ∧
    (∀ (k : ℕ) {α β : ℝ}, 0 < α → 0 ≤ β →
      β ^ k ≤ ((k.factorial : ℝ) / α ^ k) * Real.exp (α * β)) := by
  intro β_isl β_UV
  have hδ : 0 < c_P - α_B := sub_pos.mpr hgap
  have hβUV_pos : 0 < β_UV :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (c₁ * ε)) (le_max_right _ _)
  have h1C_pos : 0 < 1 + A_P * A_B / ε := by positivity
  have hisl_bound : ∀ β : ℝ, β_isl ≤ β →
      A_P * Real.exp (-(c_P * β)) * (A_B * Real.exp (α_B * β)) ≤ ε := by
    intro β hβ
    have hlog_le : Real.log (1 + A_P * A_B / ε) ≤ (c_P - α_B) * β := by
      have hm := mul_le_mul_of_nonneg_left hβ hδ.le
      have hl : (c_P - α_B) * β_isl = Real.log (1 + A_P * A_B / ε) := by
        dsimp only [β_isl]; field_simp [hδ.ne']
      linarith
    have hexp_ge : 1 + A_P * A_B / ε ≤ Real.exp ((c_P - α_B) * β) := by
      rw [← Real.exp_log h1C_pos]
      exact Real.exp_le_exp.mpr hlog_le
    have hinv_exp : Real.exp (-((c_P - α_B) * β)) ≤ 1 / (1 + A_P * A_B / ε) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le h1C_pos hexp_ge
    have hcomb : A_P * Real.exp (-(c_P * β)) * (A_B * Real.exp (α_B * β)) =
        (A_P * A_B) * Real.exp (-((c_P - α_B) * β)) := by
      calc A_P * Real.exp (-(c_P * β)) * (A_B * Real.exp (α_B * β))
          = (A_P * A_B) * (Real.exp (-(c_P * β)) * Real.exp (α_B * β)) := by ring
        _ = (A_P * A_B) * Real.exp (-(c_P * β) + α_B * β) := by rw [← Real.exp_add]
        _ = (A_P * A_B) * Real.exp (-((c_P - α_B) * β)) := by congr 2; ring
    rw [hcomb]
    have h1 : (A_P * A_B) * Real.exp (-((c_P - α_B) * β)) ≤
        (A_P * A_B) * (1 / (1 + A_P * A_B / ε)) :=
      mul_le_mul_of_nonneg_left hinv_exp (mul_nonneg hAP hAB)
    have h2 : (A_P * A_B) * (1 / (1 + A_P * A_B / ε)) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ h1C_pos]
      have heq : ε * (1 + A_P * A_B / ε) = ε + A_P * A_B := by field_simp [hε.ne']
      linarith
    exact h1.trans h2
  refine ⟨hβUV_pos, hisl_bound, fun β hβ => ?_, fun k {α β} hα hβ => ?_⟩
  · have hβ_pos : 0 < β := lt_of_lt_of_le hβUV_pos hβ
    have hβ_sf : 1 / (c₁ * ε) ≤ β := (le_max_right _ _).trans hβ
    have hsf1 : 1 / (c₁ * β) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hc₁ hβ_pos)]
      have hm := mul_le_mul_of_nonneg_left hβ_sf (mul_pos hc₁ hε).le
      have heq : (c₁ * ε) * (1 / (c₁ * ε)) = 1 := by field_simp [hc₁.ne', hε.ne']
      linarith
    have hsf : 1 / (2 + c₁ * β) ≤ ε :=
      (one_div_le_one_div_of_le (mul_pos hc₁ hβ_pos) (by linarith)).trans hsf1
    have hisl := hisl_bound β ((le_max_left _ _).trans hβ)
    exact ⟨hsf, by linarith⟩
  · have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hαk_pos : 0 < α ^ k := pow_pos hα k
    have hexp := Real.pow_div_factorial_le_exp (α * β) (mul_nonneg hα.le hβ) k
    have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg hfact_pos.le hαk_pos.le)
    have hlhs : ((k.factorial : ℝ) / α ^ k) * ((α * β) ^ k / (k.factorial : ℝ)) = β ^ k := by
      rw [mul_pow]; field_simp [hαk_pos.ne', hfact_pos.ne']
    linarith

end IntegratedCurvatureAndSubPeierlsUV

section MasterAssembly

theorem su2_smallfield_peierls_4d
    (L T : ℕ) [NeZero L] [NeZero T]
    {η c₀ : ℝ} (hη0 : 0 < η) (hc₀ : 0 < c₀)
    (hη_cone : η ≤ c₀ ^ 2 / 1800) (hη18 : 18 * η < 1)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {β_UV A_P c_P A_B A_br κ_deloc α_B C_UV a₀ : ℝ}
    (hβUV : 0 < β_UV) (hAP : 0 ≤ A_P) (hcP : 0 < c_P)
    (hAB : 0 ≤ A_B) (hAbr : 0 ≤ A_br) (hκd : 0 ≤ κ_deloc)
    (hCUV : 0 ≤ C_UV) (ha₀ : 0 < a₀)
    (hα_lt : α_B < c_P + 6 * Real.pi ^ 2 / 11)
    (K : ℕ → ℕ) (β_seq C γ_fluct : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hβ_traj : ∀ k, ∀ j < K k,
      β_seq k j ≤ β_UV +
        (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) *
          ((K k - j : ℕ) : ℝ))
    (hK_le : ∀ k,
      (K k : ℝ) ≤ (β_seq k 0 - β_UV) /
        (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1))
    (hbar : ∀ k, ∀ j < K k,
      1 / γ_fluct k j ≤
        1 / (2 + (c₀ / 2) * β_seq k j) +
        (A_P * Real.exp (-(c_P * β_seq k j)) * κ_deloc) * (A_B * Real.exp (α_B * β_seq k j)) +
        (A_P * Real.exp (-(c_P * β_seq k j))) * (A_br * Real.exp (α_B * β_seq k j)))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) /
      (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let μ := configHaar4 (2 * L) (2 * T)

    (∀ U ∈ SF, ∀ β : ℝ, 0 < β →
      let U' := gaugeTransform4 (blockTreeGaugeField4 U) U
      U' ∈ SF ∧
      (∀ e, isIntraBlockLink4 e →
        su2ImNormSq (U' e) ≤ 18 * η ∧
        18 * η ≤ c₀ ^ 2 / 100 ∧
        1 ≤ (Real.sqrt (1 - su2ImNormSq (U' e)))⁻¹ ∧
        (Real.sqrt (1 - su2ImNormSq (U' e)))⁻¹ ≤ (Real.sqrt (1 - 18 * η))⁻¹) ∧
      (∀ (x : Site4 (2 * L) (2 * T)), ∀ p ∈ plaqPairs4,
        2 + (c₀ / 2) * β ≤
          2 + (c₀ - su2WeitzenbockCW *
            Real.sqrt (2 * (1 - (plaquetteHol4 U x p.1 p.2).1 0))) * β) ∧
      1 / (2 + (c₀ / 2) * β) ≤ min (1 / 2) (2 / (c₀ * β))) ∧

    (∀ β : ℝ, 0 < β →
      (∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
        (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
        (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ∧
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η))) ∧

    (6 * Real.pi ^ 2 / 11 <
        c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) ∧
      (538 / 100 : ℝ) + c_P <
        c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) ∧
      ∀ {lam_act β : ℝ}, 0 < β → -(2 / β) < lam_act → lam_act ≤ 0 →
        0 < su2NormalizedBE lam_act β ∧ u1NormalizedBE lam_act ≤ 0) ∧

    (∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖)) := by
  intro SF μ
  have hceil := su2_peierls_tilted_ceiling_gt c_P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU β hβ
    dsimp only
    have hfl := smallField_weitzenbock_floor_4d L T hη0.le hc₀ hβ hη_cone U hU
    have hinv := (smallField_inverse_gap_bound_4d hc₀ hβ).2.1
    have hblock := (wilson4D_single_step_blocked_fluctuation_bounds L T hβ hη0 hη18).2.2.2.2 U hU
    refine ⟨hfl.2.1.1, fun e he => ?_, hfl.2.2.2.2, hinv⟩
    have hl1 := hfl.2.1.2.2 e he
    have hl2 := hblock e he
    exact ⟨hl1.1, hl1.2.1, hl2.2.1, hl2.2.2⟩
  · intro β hβ
    have hη1 : η < 1 := by linarith
    have hsp := wilson4D_small_large_integral_split L T hβ hη0.le hη1
    exact ⟨hsp.1, hsp.2.2.1⟩
  · refine ⟨hceil.2.2 hcP, hceil.2.1, fun {lam_act β} hβ hlo hhi => ?_⟩
    have hsep := ricci_boosted_be_threshold_su2_vs_u1.2.1 hβ hlo hhi
    exact ⟨hsep.1, hsep.2.2.1⟩
  · have hα_su2 : α_B < c_P + 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) := by
      linarith [hceil.1]
    have hbar' : ∀ k, ∀ j < K k,
        1 / γ_fluct k j ≤
          1 / (2 + (c₀ / 2) * β_seq k j) +
          A_P * Real.exp (-(c_P * β_seq k j)) *
            ((κ_deloc * A_B + A_br) * Real.exp (α_B * β_seq k j)) := by
      intro k j hj
      have hb := hbar k j hj
      linarith [show (A_P * Real.exp (-(c_P * β_seq k j)) * κ_deloc) * (A_B * Real.exp (α_B * β_seq k j)) +
          A_P * Real.exp (-(c_P * β_seq k j)) * (A_br * Real.exp (α_B * β_seq k j)) =
          A_P * Real.exp (-(c_P * β_seq k j)) *
            ((κ_deloc * A_B + A_br) * Real.exp (α_B * β_seq k j)) by ring]
    exact peierls_tilted_subexp_continuum_gap YMMassGap.ContinuumTarget.Assembly.su2Gauge
      hScale hTransfer (by norm_num : (0 : ℝ) < 4) hβUV (by positivity : 0 < c₀ / 2)
      hAP (add_nonneg (mul_nonneg hκd hAB) hAbr) hCUV ha₀ hα_su2
      K β_seq C γ_fluct hβ_pos hβ_end hβ_traj hK_le hstep hbar' hanchor hC0_pos hTune hMassExact

end MasterAssembly

end Results.YMSmallFieldPeierlsUVGap
