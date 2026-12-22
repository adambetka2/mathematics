module

public import MassGap.PlaquetteDecay.ChatterjeeSetup
public import MassGap.PlaquetteDecay.SpectralMeasure
public import MassGap.Lattice.Survival

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology Gromov.Quantum YMMassGap.Survival

namespace YMMassGap.PlaquetteDecay

theorem xi_divergence_underdetermines_physical_mass {m : ℝ} (hm : 0 < m) :
    (∃ a ξ : ℕ → ℝ,
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
      Tendsto (fun n => a n * ξ n) atTop (𝓝 0) ∧
      Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop atTop) ∧
    (∃ a ξ : ℕ → ℝ,
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
      Tendsto (fun n => a n * ξ n) atTop (𝓝 (1 / m)) ∧
      Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop (𝓝 m)) ∧
    (∃ a ξ : ℕ → ℝ,
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
      Tendsto (fun n => a n * ξ n) atTop atTop ∧
      Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop (𝓝 0)) := by
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have ha_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnat_top : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B => by
      obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 ^ 2)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have h1 : max B 0 ^ 2 < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : max B 0 ≤ Real.sqrt ((n : ℝ) + 1) := by
        rw [← Real.sqrt_sq (le_max_right B 0)]
        exact Real.sqrt_le_sqrt h1.le
      exact (le_max_left B 0).trans h2
  refine ⟨?_, ?_, ?_⟩
  ·
    refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => Real.sqrt ((n : ℝ) + 1),
      ha_pos, ha_zero, fun n => Real.sqrt_pos.mpr (by positivity), hsqrt_top, ?_, ?_⟩
    · have hinv : Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsqrt_top
      refine hinv.congr fun n => ?_
      dsimp only
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn.le
      have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      field_simp [hne, hn.ne']
      linarith [hsq]
    · refine hsqrt_top.congr fun n => ?_
      dsimp only
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn.le
      have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      rw [Real.log_exp]
      field_simp [hne, hn.ne']
      linarith [hsq]
  ·
    refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => ((n : ℝ) + 1) / m,
      ha_pos, ha_zero, fun n => by positivity, ?_, ?_, ?_⟩
    · exact Filter.Tendsto.atTop_div_const hm hnat_top
    · refine tendsto_const_nhds.congr fun n => ?_
      dsimp only
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn, hm.ne']
    · refine tendsto_const_nhds.congr fun n => ?_
      dsimp only
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Real.log_exp]
      field_simp [hn, hm.ne']
  ·
    refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => ((n : ℝ) + 1) ^ 2,
      ha_pos, ha_zero, fun n => by positivity, ?_, ?_, ?_⟩
    · exact (hnat_top.atTop_mul_atTop₀ hnat_top).congr fun n => by ring
    · refine hnat_top.congr fun n => ?_
      dsimp only
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    · refine ha_zero.congr fun n => ?_
      dsimp only
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Real.log_exp]
      field_simp [hn]

private lemma floor_div_mul_tendsto {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k)
    (hzero : Tendsto a atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => a k * (Nat.floor (t / a k) : ℝ)) atTop (𝓝 t) := by
  have hlow : ∀ k, t - a k ≤ a k * (Nat.floor (t / a k) : ℝ) := fun k => by
    have h1 : t / a k - 1 < (Nat.floor (t / a k) : ℝ) := Nat.sub_one_lt_floor (t / a k)
    have h2 := mul_lt_mul_of_pos_left h1 (hpos k)
    have hmul : a k * (t / a k - 1) = t - a k := by field_simp [(hpos k).ne']
    linarith
  have hhi : ∀ k, a k * (Nat.floor (t / a k) : ℝ) ≤ t := fun k => by
    have h1 : (Nat.floor (t / a k) : ℝ) ≤ t / a k := Nat.floor_le (div_nonneg ht (hpos k).le)
    have h2 := mul_le_mul_of_nonneg_left h1 (hpos k).le
    have hmul : a k * (t / a k) = t := mul_div_cancel₀ t (hpos k).ne'
    linarith
  have hleft : Tendsto (fun k => t - a k) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hleft tendsto_const_nhds hlow hhi

private lemma osEmbed_center_corr_eq (S : DiscreteOSSystem) (F : S.Obs) (n : ℕ) :
    inner ℝ (osEmbed S (osCenter S F)) ((osTransfer S)^[n] (osEmbed S (osCenter S F))) =
      S.osForm F (S.shift^[n] F) - S.osForm F S.vac * S.osForm S.vac F := by
  rw [osEmbed_center_iter_eq]
  rfl

private lemma osContEmbed_center_corr_eq (S : ContinuousOSSystem) (F : S.Obs) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ (osContEmbed S (osContCenter S F))
        (osContSemigroup S t (osContEmbed S (osContCenter S F))) =
      S.osForm F (S.shift t F) - S.osForm F S.vac * S.osForm S.vac F := by
  rw [osContSemigroup_embed S ht, osContEmbed_inner]
  have hsh : S.shift t (osContCenter S F) = S.shift t F - S.osForm F S.vac • S.vac := by
    unfold osContCenter
    rw [map_sub, map_smul, S.shift_vac ht]
  have hvac_t : S.osForm S.vac (S.shift t F) = S.osForm F S.vac := by
    rw [← S.shift_symm ht S.vac F, S.shift_vac ht, S.osForm_symm]
  rw [hsh]
  unfold osContCenter
  have h1 := psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left
    F (S.osForm F S.vac • S.vac) (S.shift t F - S.osForm F S.vac • S.vac)
  have h2 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    F (S.shift t F) (S.osForm F S.vac • S.vac)
  have h3 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    (S.osForm F S.vac • S.vac) (S.shift t F) (S.osForm F S.vac • S.vac)
  rw [h1, h2, h3, S.osForm_smul_left, S.osForm_smul_left,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    hvac_t, S.osForm_vac, S.osForm_symm S.vac F]
  ring

theorem detector_survival_bounds_physical_mass
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (h : Scaling S D a) (F : S.Obs)
    (ν : ℕ → Measure I01) [∀ k, IsFiniteMeasure (ν k)]
    (hν : ∀ k n, moment (ν k) n =
      inner ℝ (osEmbed (D k) (osCenter (D k) (h.embed k F)))
        ((osTransfer (D k))^[n] (osEmbed (D k) (osCenter (D k) (h.embed k F)))))
    (hr_pos : ∀ k, 0 < rEdge (ν k))
    {t δ : ℝ} (ht : 0 < t)
    (hc : Real.exp (-δ * t) * ‖osContEmbed S (osContCenter S F)‖ ^ 2 <
      inner ℝ (osContEmbed S (osContCenter S F))
        (osContSemigroup S t (osContEmbed S (osContCenter S F)))) :
    ∀ᶠ k in atTop, -Real.log (rEdge (ν k)) / a k < δ := by
  have hvac_R : Tendsto (fun k => (D k).osForm (h.embed k F) (D k).vac) atTop
      (𝓝 (S.osForm F S.vac)) := by
    have h0 := h.corr F S.vac le_rfl
    simpa only [zero_div, Nat.floor_zero, Function.iterate_zero_apply, h.vacuum,
      S.shift_vac le_rfl] using h0
  have hvac_L : Tendsto (fun k => (D k).osForm (D k).vac (h.embed k F)) atTop
      (𝓝 (S.osForm S.vac F)) := by
    have h0 := h.corr S.vac F le_rfl
    simpa only [zero_div, Nat.floor_zero, Function.iterate_zero_apply, h.vacuum,
      S.shift_zero, LinearMap.id_apply] using h0
  have hcorr_t : Tendsto (fun k =>
      inner ℝ (osEmbed (D k) (osCenter (D k) (h.embed k F)))
        ((osTransfer (D k))^[Nat.floor (t / a k)] (osEmbed (D k) (osCenter (D k) (h.embed k F)))))
      atTop
      (𝓝 (inner ℝ (osContEmbed S (osContCenter S F))
        (osContSemigroup S t (osContEmbed S (osContCenter S F))))) := by
    simp_rw [osEmbed_center_corr_eq, osContEmbed_center_corr_eq S F ht.le]
    exact (h.corr F F ht.le).sub (hvac_R.mul hvac_L)
  have hnorm0 : Tendsto (fun k => ‖osEmbed (D k) (osCenter (D k) (h.embed k F))‖ ^ 2) atTop
      (𝓝 (‖osContEmbed S (osContCenter S F)‖ ^ 2)) := by
    have hsub := (h.corr F F le_rfl).sub (hvac_R.mul hvac_L)
    have htarget : S.osForm F (S.shift 0 F) - S.osForm F S.vac * S.osForm S.vac F =
        ‖osContEmbed S (osContCenter S F)‖ ^ 2 := by
      rw [← osContEmbed_center_corr_eq S F le_rfl, osContSemigroup_zero,
        ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    rw [htarget] at hsub
    refine hsub.congr fun k => ?_
    rw [← real_inner_self_eq_norm_sq]
    simpa only [zero_div, Nat.floor_zero, Function.iterate_zero_apply] using
      (osEmbed_center_corr_eq (D k) (h.embed k F) 0).symm
  by_contra hn
  have hfreq : ∃ᶠ k in atTop, δ ≤ -Real.log (rEdge (ν k)) / a k :=
    (not_eventually.mp hn).mono fun _ hk => le_of_not_gt hk
  choose φ hφ hδφ using frequently_atTop.mp hfreq
  have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hL := hcorr_t.comp hφ_top
  have htime : Tendsto (fun j => a (φ j) * (Nat.floor (t / a (φ j)) : ℝ)) atTop (𝓝 t) :=
    (floor_div_mul_tendsto h.pos h.zero ht.le).comp hφ_top
  have hR : Tendsto (fun j => Real.exp (-δ * (a (φ j) * (Nat.floor (t / a (φ j)) : ℝ))) *
        ‖osEmbed (D (φ j)) (osCenter (D (φ j)) (h.embed (φ j) F))‖ ^ 2)
      atTop (𝓝 (Real.exp (-δ * t) * ‖osContEmbed S (osContCenter S F)‖ ^ 2)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (htime.const_mul (-δ))).mul
      (hnorm0.comp hφ_top)
  have hle : ∀ j,
      inner ℝ (osEmbed (D (φ j)) (osCenter (D (φ j)) (h.embed (φ j) F)))
        ((osTransfer (D (φ j)))^[Nat.floor (t / a (φ j))]
          (osEmbed (D (φ j)) (osCenter (D (φ j)) (h.embed (φ j) F)))) ≤
      Real.exp (-δ * (a (φ j) * (Nat.floor (t / a (φ j)) : ℝ))) *
        ‖osEmbed (D (φ j)) (osCenter (D (φ j)) (h.embed (φ j) F))‖ ^ 2 := by
    intro j
    let k := φ j
    let n := Nat.floor (t / a k)
    have hmom : moment (ν k) n ≤ rEdge (ν k) ^ n * moment (ν k) 0 := moment_le_rEdge_pow n
    rw [hν k n, hν k 0, Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at hmom
    have hlog : Real.log (rEdge (ν k)) ≤ -δ * a k := by
      have ha : 0 < a k := h.pos k
      have hd := (le_div_iff₀ ha).mp (hδφ j)
      linarith
    have hrpow : rEdge (ν k) ^ n ≤ Real.exp (-δ * (a k * (n : ℝ))) := by
      rw [← Real.exp_log (hr_pos k), ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)
      linarith
    exact hmom.trans (mul_le_mul_of_nonneg_right hrpow (sq_nonneg _))
  have hlim_le := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hle)
  exact hc.not_ge hlim_le

theorem physical_mass_gap_of_frequent_total_rEdge
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a r : ℕ → ℝ}
    (h : Scaling S D a)
    (hr_pos : ∀ k, 0 < r k) (hr_lt : ∀ k, r k < 1)
    (P : ∀ k, Set (OSHilbert (D k)))
    (hP_dense : ∀ k, Dense (Submodule.span ℝ (P k) : Set (OSHilbert (D k))))
    (hP_edge : ∀ k, ∀ v ∈ P k,
      let ψ := Transfer.center (osVac (D k)) v
      ∀ (ν : Measure I01) [IsFiniteMeasure ν],
        (∀ n, moment ν n = inner ℝ ψ ((osTransfer (D k))^[n] ψ)) → rEdge ν ≤ r k)
    {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∃ᶠ k in atTop, δ ≤ -Real.log (r k) / a k) :
    HasContinuousGap (osContSemigroup S) (osContVac S) δ := by
  have hgap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (-Real.log (r k)) := by
    intro k
    have hm_pos : 0 < -Real.log (r k) := neg_pos.mpr (Real.log_neg (hr_pos k) (hr_lt k))
    have hexp : Real.exp (-(-Real.log (r k))) = r k := by rw [neg_neg, Real.exp_log (hr_pos k)]
    refine (hasTransferGap_iff_total_rEdge (discreteOS_block (D k)) (hP_dense k)).mpr ⟨hm_pos, ?_⟩
    intro v hv ν hfin hmom
    rw [hexp]
    exact hP_edge k v hv ν hmom
  have hfreq' : ∃ᶠ k in atTop, δ * a k ≤ -Real.log (r k) :=
    hfreq.mono fun k hk => (le_div_iff₀ (h.pos k)).mp hk
  exact Survival.of_frequent h hgap hδ hfreq'

theorem physical_mass_gap_of_total_propagated_susceptibility
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (h : Scaling S D a)
    (P : ∀ k, Set (OSHilbert (D k)))
    (hP_dense : ∀ k, Dense (Submodule.span ℝ (P k) : Set (OSHilbert (D k))))
    (b N : ℕ → ℕ) (hb : ∀ k, 0 < b k) (hN : ∀ k, 0 < N k)
    (C : ℕ → ℝ) (hC_pos : ∀ k, 0 < C k) (hC_lt : ∀ k, C k < 2 * (N k : ℝ))
    (hprop : ∀ k, ∀ v ∈ P k,
      let ψ := Transfer.center (osVac (D k)) v
      ∃ᶠ w : ℕ in atTop,
        ∑ j ∈ Finset.range (2 * (b k * N k) + 1),
          inner ℝ ((osTransfer (D k))^[w] ψ) ((osTransfer (D k))^[j] ((osTransfer (D k))^[w] ψ)) ≤
          C k * (b k : ℝ) * ‖(osTransfer (D k))^[w] ψ‖ ^ 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∃ᶠ k in atTop,
      δ ≤ -Real.log ((C k / (2 * (N k : ℝ))) ^ (1 / ((2 * (b k * N k) : ℕ) : ℝ))) / a k) :
    HasContinuousGap (osContSemigroup S) (osContVac S) δ := by
  let r : ℕ → ℝ := fun k => (C k / (2 * (N k : ℝ))) ^ (1 / ((2 * (b k * N k) : ℕ) : ℝ))
  have hr_pos : ∀ k, 0 < r k := fun k =>
    Real.rpow_pos_of_pos (div_pos (hC_pos k) (by have := hN k; positivity)) _
  have hr_lt : ∀ k, r k < 1 := fun k => by
    have h2N : (0 : ℝ) < 2 * (N k : ℝ) := by have := hN k; positivity
    exact Real.rpow_lt_one (div_nonneg (hC_pos k).le h2N.le) ((div_lt_one h2N).mpr (hC_lt k))
      (by have := hb k; have := hN k; positivity)
  refine physical_mass_gap_of_frequent_total_rEdge h hr_pos hr_lt P hP_dense ?_ hδ hfreq
  intro k v hv ψ ν _ hmom
  exact (rEdge_le_of_propagated_finite_block (discreteOS_block (D k)) (hb k) (hN k)
    (hC_pos k).le (hC_lt k) (hprop k v hv) hmom).1

theorem paper_susceptibility_vs_lean_consequences :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        {T : H →L[ℝ] H} {Ω f : H} {M : ℝ}, Transfer.Block T Ω →
        Susceptibility.Integrated T f M →
        (∀ b N : ℕ, ‖f - (Susceptibility.series T f b N - T^[b] (Susceptibility.series T f b N))‖ ≤
          Real.sqrt (M / ((2 : ℝ) * b * N + 1)) * ‖f‖) ∧
        (∀ (ν : Measure I01) [IsFiniteMeasure ν],
          (∀ k, moment ν k = inner ℝ f (T^[k] f)) → ν {⟨1, zero_le_one, le_rfl⟩} = 0)) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
        Transfer.Block T Ω ∧
        inner ℝ ψ Ω = 0 ∧ ‖ψ‖ = 1 ∧ IsProbabilityMeasure ν ∧
        (∀ k : ℕ, moment ν k = inner ℝ ψ (T^[k] ψ)) ∧
        Susceptibility.Integrated T ψ 4 ∧
        (∫ x : I01, (1 - (x : ℝ))⁻¹ ∂ν) = 4 ∧
        rEdge ν = 1 ∧
        Tendsto (fun k : ℕ => Real.log (inner ℝ ψ (T^[k] ψ)) / (k : ℝ)) atTop (𝓝 0) ∧
        (∀ Δ : ℝ, 0 < Δ → ¬ HasTransferGap T Ω Δ)) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
        Transfer.Block T Ω ∧
        inner ℝ ψ Ω = 0 ∧ ψ ≠ 0 ∧ IsFiniteMeasure ν ∧
        (∀ k, moment ν k = inner ℝ ψ (T^[k] ψ)) ∧
        rEdge ν = 1 / 4 ∧
        HasTransferGap T Ω (-Real.log (1 / 2)) ∧
        ¬ HasTransferGap T Ω (-Real.log (1 / 4))) := by
  refine ⟨?_, susceptibility_upgrade_obstruction, overlap_strategy_counterexample⟩
  intro H _ _ T Ω f M B hInt
  refine ⟨fun b N => Susceptibility.residual B hInt b N, fun ν _ hmom => ?_⟩
  exact (integrated_implies_no_atom_one B hInt hmom).1

end YMMassGap.PlaquetteDecay
end
