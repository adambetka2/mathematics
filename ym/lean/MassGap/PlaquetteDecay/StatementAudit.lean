import MassGap.PlaquetteDecay

noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory Set
open Gromov.Quantum YMMassGap YMMassGap.Excitation YMMassGap.Survival
open YMMassGap.ContinuumTarget YMMassGap.PlaquetteDecay

example (L T : ℕ) [NeZero L] [NeZero T] (β_Ch : ℝ) (F : Config4 L T → ℝ) :
    chatterjeeExpect4 L T β_Ch F = wilsonExpect4 L T (2 * β_Ch) F :=
  chatterjeeExpect4_eq_wilsonExpect4 L T β_Ch F

example (K : ℕ) (β_Ch : ℝ) (F : ConfigZ4 → ℝ) :
    chatterjeeCubeExpect K β_Ch F = wilsonCubeExpect K (2 * β_Ch) F :=
  chatterjeeCubeExpect_eq_wilsonCubeExpect K β_Ch F

example (β_Ch : ℝ) (hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72) (p q : PlaqZ4) :
    wilson4DInfExpect (2 * β_Ch) hβ (fun U => (2 * plaqNormTraceZ4 p U) * (2 * plaqNormTraceZ4 q U)) -
      wilson4DInfExpect (2 * β_Ch) hβ (fun U => 2 * plaqNormTraceZ4 p U) *
        wilson4DInfExpect (2 * β_Ch) hβ (fun U => 2 * plaqNormTraceZ4 q U) =
    4 * (wilson4DInfExpect (2 * β_Ch) hβ (fun U => plaqNormTraceZ4 p U * plaqNormTraceZ4 q U) -
      wilson4DInfExpect (2 * β_Ch) hβ (plaqNormTraceZ4 p) *
        wilson4DInfExpect (2 * β_Ch) hβ (plaqNormTraceZ4 q)) :=
  chatterjeeInfCov_eq_four_mul β_Ch hβ p q

example (x : Fin 4 → ℝ) : euclNorm4 x = ‖WithLp.toLp 2 x‖ :=
  euclNorm4_eq_euclideanSpace_norm x

example (y : ℝ) : Real.log y = Real.log |y| :=
  lean_real_log_eq_log_abs y

example : 0 < betaAniso := betaAniso_pos

example : ∃ pick : (Fin 4 → ℝ) → PlaqZ4, IsValidNearestRule pick := by
  have hex : ∀ x : Fin 4 → ℝ, ∃ p : PlaqZ4, ∀ q : PlaqZ4,
      euclDistSq4 x (plaqCenter p) ≤ euclDistSq4 x (plaqCenter q) := by
    intro x
    let pRef : PlaqZ4 := ⟨(⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋, ⌊x 3⌋), 0, 1, by decide⟩
    have href : euclDistSq4 x (plaqCenter pRef) ≤ 4 := by
      unfold euclDistSq4 plaqCenter
      rw [Fin.sum_univ_four]
      have h0 : (x 0 - ((⌊x 0⌋ : ℝ) + 1 / 2 + 0)) ^ 2 ≤ 1 := by
        have hfl := Int.floor_le (x 0); have hlt := Int.lt_floor_add_one (x 0)
        nlinarith
      have h1 : (x 1 - ((⌊x 1⌋ : ℝ) + 0 + 1 / 2)) ^ 2 ≤ 1 := by
        have hfl := Int.floor_le (x 1); have hlt := Int.lt_floor_add_one (x 1)
        nlinarith
      have h2 : (x 2 - ((⌊x 2⌋ : ℝ) + 0 + 0)) ^ 2 ≤ 1 := by
        have hfl := Int.floor_le (x 2); have hlt := Int.lt_floor_add_one (x 2)
        nlinarith
      have h3 : (x 3 - ((⌊x 3⌋ : ℝ) + 0 + 0)) ^ 2 ≤ 1 := by
        have hfl := Int.floor_le (x 3); have hlt := Int.lt_floor_add_one (x 3)
        nlinarith
      dsimp only [pRef, siteToR4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]
      linarith
    let rng (i : Fin 4) : Finset ℤ := Finset.Icc (⌊x i⌋ - 3) (⌊x i⌋ + 3)
    let sites : Finset SiteZ4 :=
      ((rng 0 ×ˢ rng 1) ×ˢ (rng 2 ×ˢ rng 3)).image fun t => (t.1.1, t.1.2, t.2.1, t.2.2)
    let dirs : Finset { d : Fin 4 × Fin 4 // d.1 < d.2 } := Finset.univ
    let S : Finset PlaqZ4 :=
      (sites ×ˢ dirs).image fun sd => ⟨sd.1, sd.2.1.1, sd.2.1.2, sd.2.2⟩
    have hS_ne : S.Nonempty := by
      refine ⟨pRef, Finset.mem_image.mpr ⟨(pRef.site, ⟨(0, 1), by decide⟩), ?_, rfl⟩⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨((⌊x 0⌋, ⌊x 1⌋), (⌊x 2⌋, ⌊x 3⌋)), ?_, rfl⟩
      simp only [Finset.mem_product, rng, Finset.mem_Icc]
      omega
    obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun q => euclDistSq4 x (plaqCenter q)) hS_ne
    refine ⟨p, fun q => ?_⟩
    by_cases hqS : q ∈ S
    · exact hpmin q hqS
    · have hp_le4 : euclDistSq4 x (plaqCenter p) ≤ 4 := by
        refine (hpmin pRef ?_).trans href
        refine Finset.mem_image.mpr ⟨(pRef.site, ⟨(0, 1), by decide⟩), ?_, rfl⟩
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_image.mpr ⟨((⌊x 0⌋, ⌊x 1⌋), (⌊x 2⌋, ⌊x 3⌋)), ?_, rfl⟩
        simp only [Finset.mem_product, rng, Finset.mem_Icc]
        omega
      have hq_out : ¬ (∀ i : Fin 4, siteCoordZ4 q.site i ∈ rng i) := by
        intro hall
        apply hqS
        refine Finset.mem_image.mpr ⟨(q.site, ⟨(q.μ, q.ν), q.hlt⟩), ?_, by cases q; rfl⟩
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_image.mpr ⟨((q.site.1, q.site.2.1), (q.site.2.2.1, q.site.2.2.2)), ?_, rfl⟩
        simp only [Finset.mem_product]
        exact ⟨⟨hall 0, hall 1⟩, ⟨hall 2, hall 3⟩⟩
      push Not at hq_out
      obtain ⟨i, hi⟩ := hq_out
      have hterm : 4 ≤ (x i - plaqCenter q i) ^ 2 := by
        have hfl := Int.floor_le (x i); have hlt := Int.lt_floor_add_one (x i)
        have hcen : (siteCoordZ4 q.site i : ℝ) ≤ plaqCenter q i ∧
            plaqCenter q i ≤ (siteCoordZ4 q.site i : ℝ) + 1 := by
          unfold plaqCenter
          rw [siteToR4_apply]
          split_ifs <;> constructor <;> linarith
        simp only [rng, Finset.mem_Icc, not_and_or, not_le] at hi
        rcases hi with hlo | hhi
        · have hz : siteCoordZ4 q.site i + 4 ≤ ⌊x i⌋ := by omega
          have hr : (siteCoordZ4 q.site i : ℝ) + 4 ≤ (⌊x i⌋ : ℝ) := by exact_mod_cast hz
          nlinarith
        · have hz : ⌊x i⌋ + 4 ≤ siteCoordZ4 q.site i := by omega
          have hr : (⌊x i⌋ : ℝ) + 4 ≤ (siteCoordZ4 q.site i : ℝ) := by exact_mod_cast hz
          nlinarith
      have hq_ge4 : 4 ≤ euclDistSq4 x (plaqCenter q) := by
        unfold euclDistSq4
        exact hterm.trans (Finset.single_le_sum (f := fun j => (x j - plaqCenter q j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      linarith
  choose pick hpick using hex
  exact ⟨pick, Or.inl hpick⟩

example {pick : (Fin 4 → ℝ) → PlaqZ4} (hpick : IsValidNearestRule pick) (p : PlaqZ4) :
    pick (plaqCenter p) = p :=
  validNearestRule_at_center hpick p

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (k : ℕ) :
    inner ℝ (plaqExcitedVec β hβ) ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) =
      wilson4DInfCov β hβ originSpatialPlaq (timeShiftPlaq (k : ℤ) originSpatialPlaq) :=
  wilson4DInfOS_spatial_offset_zero hβ k

example {β_Ch : ℝ} (hβ0 : 0 < β_Ch) (hβ_aniso : β_Ch < betaAniso)
    {pick : (Fin 4 → ℝ) → PlaqZ4} (hpick : IsValidNearestRule pick) :
    let hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72 := (two_mul_beta_lt_of_lt_betaAniso hβ0 hβ_aniso).1
    let f : (Fin 4 → ℝ) → ℝ := fun x =>
      wilson4DInfExpect (2 * β_Ch) hβ (fun U => plaqTraceZ4 (pick 0) U * plaqTraceZ4 (pick x) U) -
        wilson4DInfExpect (2 * β_Ch) hβ (plaqTraceZ4 (pick 0)) *
          wilson4DInfExpect (2 * β_Ch) hβ (plaqTraceZ4 (pick x))
    ∀ ξ : ℝ,
      ¬ (0 < ξ ∧ Tendsto (fun x : Fin 4 → ℝ => Real.log (f x) / ‖WithLp.toLp 2 x‖)
          (Filter.comap (fun x : Fin 4 → ℝ => ‖WithLp.toLp 2 x‖) atTop) (𝓝 (-(1 / ξ)))) ∧
      ¬ (0 < ξ ∧ (∃ R : ℝ, ∀ x : Fin 4 → ℝ, R ≤ ‖WithLp.toLp 2 x‖ → 0 < f x) ∧
          Tendsto (fun x : Fin 4 → ℝ => Real.log (f x) / ‖WithLp.toLp 2 x‖)
          (Filter.comap (fun x : Fin 4 → ℝ => ‖WithLp.toLp 2 x‖) atTop) (𝓝 (-(1 / ξ)))) := by
  intro hβ f ξ
  simp_rw [← euclNorm4_eq_euclideanSpace_norm]
  exact chatterjee_problem_5_1_radial_limit_false hβ0 hβ_aniso hpick ξ

example {k : ℕ} (hk1 : 1 ≤ k) {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (hβ_small : β ≤ 1 / 27648) :
    |wilson4DInfCov β hβ originSpatialPlaq
        ⟨(0, 0, (k : ℤ), (k : ℤ)), 0, 1, by decide⟩| ≤
      8 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) :=
  wilson4DInfCov_diag_upper hk1 hβ hβ_small

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (σ : Equiv.Perm (Fin 4))
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (permConfigZ4 σ U)) = wilson4DInfExpect β hβ F :=
  wilson4DInfExpect_perm hβ σ hF

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (v : SiteZ4)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (siteShiftZ4 v U)) = wilson4DInfExpect β hβ F :=
  wilson4DInfExpect_siteShift hβ v hF

example : Finite Q8 ∧ CompactSpace Q8 ∧ (∃ a b : Q8, a * b ≠ b * a) ∧
    (∀ g : Q8, g ≠ 1 → (1 : ℝ) ≤ 1 - SU2.normTrace (g : SU2)) :=
  Q8_scope_properties

example {ξ : ℝ → ℝ} {c β₀ : ℝ} (hc : 0 < c)
    (hpos : ∀ β, β₀ ≤ β → 0 < ξ β) (hlin : ∀ β, β₀ ≤ β → c * β ≤ 1 / ξ β) :
    Tendsto ξ atTop (𝓝 0) ∧ ¬ Tendsto ξ atTop atTop :=
  finite_group_linear_decay_refutes_diverging_xi hc hpos hlin

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Transfer.Block T Ω) (ψ : H) :
    ∃ ν : Measure I01, IsFiniteMeasure ν ∧
      ν Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) ∧
      ∀ k : ℕ, moment ν k = inner ℝ ψ (T^[k] ψ) :=
  exists_spectralMeasure B ψ

example {ν : Measure I01} [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) :
    (∀ k : ℕ, 1 ≤ k → (moment ν k) ^ 2 ≤ moment ν (k - 1) * moment ν (k + 1)) ∧
    Monotone (fun k : ℕ => moment ν (k + 1) / moment ν k) ∧
    Tendsto (fun k : ℕ => moment ν (k + 1) / moment ν k) atTop (𝓝 (rEdge ν)) ∧
    Tendsto (fun k : ℕ => Real.log (moment ν k) / (k : ℝ)) atTop (𝓝 (Real.log (rEdge ν))) :=
  ⟨fun _ hk => moment_log_convex hk, moment_ratio_mono hpos,
    moment_ratio_tendsto_rEdge hpos, tendsto_log_moment_div_eq_log_rEdge hpos⟩

example : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
    Transfer.Block T Ω ∧ inner ℝ ψ Ω = 0 ∧ ψ ≠ 0 ∧ IsFiniteMeasure ν ∧
    (∀ k, moment ν k = inner ℝ ψ (T^[k] ψ)) ∧ rEdge ν = 1 / 4 ∧
    HasTransferGap T Ω (-Real.log (1 / 2)) ∧ ¬ HasTransferGap T Ω (-Real.log (1 / 4)) :=
  overlap_strategy_counterexample

example : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
    Transfer.Block T Ω ∧ inner ℝ ψ Ω = 0 ∧ ‖ψ‖ = 1 ∧ IsProbabilityMeasure ν ∧
    (∀ k : ℕ, moment ν k = inner ℝ ψ (T^[k] ψ)) ∧
    Susceptibility.Integrated T ψ 4 ∧
    (∫ x : I01, (1 - (x : ℝ))⁻¹ ∂ν) = 4 ∧
    rEdge ν = 1 ∧
    Tendsto (fun k : ℕ => Real.log (inner ℝ ψ (T^[k] ψ)) / (k : ℝ)) atTop (𝓝 0) ∧
    (∀ Δ : ℝ, 0 < Δ → ¬ HasTransferGap T Ω Δ) :=
  susceptibility_upgrade_obstruction

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Transfer.Block T Ω) {ψ : H}
    {b N : ℕ} (hb : 0 < b) (hN : 0 < N) {C : ℝ} (hC : 0 ≤ C) (hC_lt : C < 2 * (N : ℝ))
    (hfreq : ∃ᶠ w : ℕ in atTop,
      ∑ k ∈ Finset.range (2 * (b * N) + 1), inner ℝ (T^[w] ψ) (T^[k] (T^[w] ψ)) ≤
        C * (b : ℝ) * ‖T^[w] ψ‖ ^ 2)
    {ν : Measure I01} [IsFiniteMeasure ν] (hmom : ∀ k : ℕ, moment ν k = inner ℝ ψ (T^[k] ψ)) :
    rEdge ν ≤ (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) ∧
      (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) < 1 :=
  rEdge_le_of_propagated_finite_block B hb hN hC hC_lt hfreq hmom

example (L M : ℕ) [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L (2 * M) → ℝ} (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)), F (gaugeTransform4 g U) = F U) :
    0 ≤ wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane (by omega : 1 ≤ M) U)) :=
  wilson4D_periodic_link_reflection_positive L M hM2 hβ hF_meas hF_bd hF_dep hF_ginv

example (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤
      wilsonPeriodicBoxExpect N β (fun U =>
        plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 (timeShiftPlaq 1 originSpatialPlaq) U) -
      (wilsonPeriodicBoxExpect N β (plaqNormTraceZ4 originSpatialPlaq)) ^ 2 :=
  wilsonPeriodicBoxExpect_plaq_one_step_lower_all_beta N hβ

example (β : ℝ) : ∃ μ : ProbabilityMeasure ConfigZ4, IsWilson4DPeriodicLimit β μ :=
  exists_wilson4D_periodic_subseq_limit β

example {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit β μ) :
    let f : ℕ → ℝ := fun k =>
      (∫ U, plaqTraceZ4 originSpatialPlaq U *
          plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4)) -
        (∫ U, plaqTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4)) *
          (∫ U, plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4))
    ∃! ν : Measure I01, ∃ (_ : IsFiniteMeasure ν),
      (∀ k : ℕ, f k = ∫ x : I01, (x : ℝ) ^ k ∂ν) ∧
      (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ rEdge ν ∧
      0 < rEdge ν ∧
      rEdge ν ≤ 1 ∧
      (∀ k : ℕ, 0 < f k) ∧
      (∀ k : ℕ, 1 ≤ k → (f k) ^ 2 ≤ f (k - 1) * f (k + 1)) ∧
      Monotone (fun k : ℕ => f (k + 1) / f k) ∧
      Tendsto (fun k : ℕ => f (k + 1) / f k) atTop (𝓝 (rEdge ν)) ∧
      Tendsto (fun k : ℕ => Real.log (f k) / (k : ℝ)) atTop (𝓝 (Real.log (rEdge ν))) :=
  wilson4D_salvaged_time_axis_all_beta hβ hμ

example {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit 0 μ) :
    periodicPlaqTimeCov μ 0 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → periodicPlaqTimeCov μ k = 0) ∧
    (∀ (ν : Measure I01) [IsFiniteMeasure ν],
      (∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k) → rEdge ν = 0) :=
  wilson4D_beta_zero_calibration hμ

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) :
    ∃ (ν : Measure I01) (_ : IsFiniteMeasure ν) (ξ_axis : ℝ),
      (∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k) ∧
      (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ rEdge ν ∧
      0 < rEdge ν ∧
      rEdge ν ≤ 72 * β ∧
      rEdge ν < 1 ∧
      0 < ξ_axis ∧
      ξ_axis = (-Real.log (rEdge ν))⁻¹ ∧
      (∀ k : ℕ, 0 < periodicPlaqTimeCov μ k) ∧
      Tendsto (fun k : ℕ => Real.log (periodicPlaqTimeCov μ k) / (k : ℝ))
        atTop (𝓝 (-1 / ξ_axis)) :=
  wilson4D_strong_coupling_time_axis_xi hβ hμ

example {m : ℝ} (hm : 0 < m) :
    (∃ a ξ : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
        Tendsto (fun n => a n * ξ n) atTop (𝓝 0) ∧
        Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop atTop) ∧
    (∃ a ξ : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
        Tendsto (fun n => a n * ξ n) atTop (𝓝 (1 / m)) ∧
        Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop (𝓝 m)) ∧
    (∃ a ξ : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n, 0 < ξ n) ∧ Tendsto ξ atTop atTop ∧
        Tendsto (fun n => a n * ξ n) atTop atTop ∧
        Tendsto (fun n => -Real.log (Real.exp (-(1 / ξ n))) / a n) atTop (𝓝 0)) :=
  xi_divergence_underdetermines_physical_mass hm

example {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (h : Scaling S D a) (F : S.Obs) (ν : ℕ → Measure I01) [∀ k, IsFiniteMeasure (ν k)]
    (hν : ∀ k n, moment (ν k) n =
      inner ℝ (osEmbed (D k) (osCenter (D k) (h.embed k F)))
        ((osTransfer (D k))^[n] (osEmbed (D k) (osCenter (D k) (h.embed k F)))))
    (hr_pos : ∀ k, 0 < rEdge (ν k)) {t δ : ℝ} (ht : 0 < t)
    (hc : Real.exp (-δ * t) * ‖osContEmbed S (osContCenter S F)‖ ^ 2 <
      inner ℝ (osContEmbed S (osContCenter S F))
        (osContSemigroup S t (osContEmbed S (osContCenter S F)))) :
    ∀ᶠ k in atTop, -Real.log (rEdge (ν k)) / a k < δ :=
  detector_survival_bounds_physical_mass h F ν hν hr_pos ht hc

example :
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
        ¬ HasTransferGap T Ω (-Real.log (1 / 4))) :=
  paper_susceptibility_vs_lean_consequences

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ x ∈ P, ∃ A : ℝ, 0 ≤ A ∧ ∀ R₀ : ℝ, ∃ t : ℝ, max R₀ 0 ≤ t ∧
      ∃ (H_lat : ℕ → Type)
        (_ : ∀ n, NormedAddCommGroup (H_lat n))
        (_ : ∀ n, InnerProductSpace ℝ (H_lat n))
        (T_lat : ∀ n, H_lat n →L[ℝ] H_lat n)
        (Ω_lat : ∀ n, H_lat n)
        (ψ_lat : ∀ n, H_lat n)
        (a_lat C_lat : ℕ → ℝ) (b_lat N_lat k_lat : ℕ → ℕ),
        (∀ n, Transfer.Block (T_lat n) (Ω_lat n)) ∧
        (∀ n, ‖ψ_lat n‖ ^ 2 ≤ A) ∧
        (∀ n, 0 < a_lat n) ∧
        (∀ n, 0 < b_lat n) ∧
        (∀ n, 0 < N_lat n) ∧
        (∀ n, 0 < C_lat n) ∧
        (∀ n, C_lat n < 2 * (N_lat n : ℝ)) ∧
        (∀ n, ∃ᶠ w : ℕ in atTop,
          ∑ j ∈ Finset.range (2 * (b_lat n * N_lat n) + 1),
            inner ℝ ((T_lat n)^[w] (ψ_lat n)) ((T_lat n)^[j] ((T_lat n)^[w] (ψ_lat n))) ≤
            C_lat n * (b_lat n : ℝ) * ‖(T_lat n)^[w] (ψ_lat n)‖ ^ 2) ∧
        (∀ n, δ ≤ -Real.log ((C_lat n / (2 * (N_lat n : ℝ))) ^
            (1 / ((2 * (b_lat n * N_lat n) : ℕ) : ℝ))) / a_lat n) ∧
        Tendsto (fun n : ℕ => (k_lat n : ℝ) * a_lat n) atTop (𝓝 t) ∧
        Tendsto (fun n : ℕ => inner ℝ (ψ_lat n) ((T_lat n)^[k_lat n] (ψ_lat n))) atTop
          (𝓝 ((inner ℂ (Q.sector.center x) (Q.sector.T t (Q.sector.center x))).re))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  final_mass_gap_of_total_lattice_propagated_susceptibility Q hd hδ hlattice
