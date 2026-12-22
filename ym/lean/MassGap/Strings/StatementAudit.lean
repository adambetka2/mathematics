import MassGap.Strings

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set
open YMMassGap YMMassGap.Strings YMMassGap.ContinuumTarget
open Gromov.Quantum

example {L T : ℕ} [NeZero L] [NeZero T] (R T' : ℕ) (σ : Link4 L T → Bool) (U : Config4 L T) :
    wilsonLoop4 U (0, 0, 0, 0) (revSteps (rectLoopSteps R T')) =
      wilsonLoop4 U (0, 0, 0, 0) (rectLoopSteps R T') ∧
    4 * (wilsonLoop4 (fun e => (if σ e then SU2.negOne else 1) * U e)
          (0, 0, 0, 0) (rectLoopSteps R T')) ^ 2 - 1 =
      4 * (wilsonLoop4 U (0, 0, 0, 0) (rectLoopSteps R T')) ^ 2 - 1 :=
  ⟨rectWilsonLoop4_reverse_eq R T' U, adjRectWilsonLoop4_center_invariant R T' σ U⟩

example {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    IsPeriodicInfLimit β (wilson4DInfExpect β hβ) :=
  wilson4DInfExpect_isPeriodicInfLimit hβ

example (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    0 ≤ wilsonSingleTwistPartition4 (2 * m) (2 * M) β ∧
    |wilsonSingleTwistPartition4 (2 * m) (2 * M) β| ≤ wilsonPartition4 (2 * m) (2 * M) β :=
  ⟨wilson4D_single_twist_nonneg m M hm hM β, wilson4D_single_twist_abs_le m M hm hM β⟩

example (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ 2 * M) :
    |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        ((wilsonPartition4 (2 * m) (2 * M) β - wilsonSingleTwistPartition4 (2 * m) (2 * M) β) /
         (wilsonPartition4 (2 * m) (2 * M) β + wilsonSingleTwistPartition4 (2 * m) (2 * M) β)) ^
          (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) := by
  simpa only [wilsonVortexRatio_eq] using
    wilson4D_rect_loop_le_flux_ratio m M hm hM β R T' hR hT'

example (m : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] (β : ℝ) (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ m) :
    |wilsonExpect4 (2 * m) (2 * m) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ (((min R T' : ℕ) : ℝ) / (2 * m : ℝ)) *
        ((wilsonPartition4 (2 * m) (2 * m) β - wilsonSingleTwistPartition4 (2 * m) (2 * m) β) /
         (wilsonPartition4 (2 * m) (2 * m) β + wilsonSingleTwistPartition4 (2 * m) (2 * m) β)) ^
          (((R * T' : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ)) := by
  simpa only [wilsonVortexRatio_eq] using
    wilson4D_rect_loop_le_flux_ratio_symm m hm β R T' hR hT'

example {β σ C₀ : ℝ} (hσ : 0 < σ) (hC₀ : 0 < C₀)
    {m M : ℕ → ℕ} [∀ k, NeZero (m k)] [∀ k, NeZero (M k)]
    (hm : Tendsto m atTop atTop) (hM : Tendsto M atTop atTop)
    {ω : (ConfigZ4 → ℝ) → ℝ}
    (hlim : ∀ {F : ConfigZ4 → ℝ}, IsLocalObs4 F →
      Tendsto (fun k =>
        wilsonExpect4 (2 * m k) (2 * M k) β
          (fun U => F (pullbackConfig (projPeriodic (2 * m k) (2 * M k)) U)))
      atTop (𝓝 (ω F)))
    (hvortex : ∀ᶠ k in atTop,
      (wilsonPartition4 (2 * m k) (2 * M k) β -
          wilsonSingleTwistPartition4 (2 * m k) (2 * M k) β) /
        (wilsonPartition4 (2 * m k) (2 * M k) β +
          wilsonSingleTwistPartition4 (2 * m k) (2 * M k) β) ≤
        C₀ * Real.exp (-σ * ((4 * m k * M k : ℕ) : ℝ)))
    (R T' : ℕ) (hR : 1 ≤ R) (hT' : 1 ≤ T') :
    |ω (rectWilsonLoopZ4 R T')| ≤ Real.exp (-σ * (R : ℝ) * (T' : ℝ)) := by
  refine wilson4D_area_law_of_vortex_decay hσ hC₀ hm hM hlim ?_ R T' hR hT'
  simpa only [wilsonVortexRatio_eq] using hvortex

example {N R : FluxPair.Boxes} {c_fn : ℕ → ℕ → ℕ → ℝ} (h : FluxPair.Law N R c_fn)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : FluxPair.cost N R t ≤ 1 / 1000)
    {a b c m : ℝ} (ha : 0 ≤ a) (ha_mag : a ≤ 1 / 2)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3 * a + 3 * b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8 * m)
    (hprod : 6 * a * m ≤ R n n n n / N n n n n ^ 2)
    (hq_ge : 1 ≤ 1 + 3 * a + 3 * b + c) :
    ((1 + 3 * a + 3 * b + c) - (1 + a - b - c)) /
        ((1 + 3 * a + 3 * b + c) + (1 + a - b - c)) ≤
      (64 / 3) * Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ))) :=
  flux_pair_magnetic_implies_linear_vortex_decay h ht hn hs ha ha_mag h₂ h₃ hm hprod hq_ge

example :
    FluxPair.Law N_model R_model c_model ∧
      FluxPair.cost N_model R_model 3 ≤ 1 / 1000 ∧
      Tendsto (fun n : ℕ => cubeVortexRatio (a_el n) (b_el n) (c_el n)) atTop (𝓝 1) := by
  obtain ⟨hlaw, hcost, _, _, hvr⟩ := strictly_positive_electric_countermodel
  exact ⟨hlaw, hcost, hvr⟩

example :
    FluxPair.Law N_model R_model c_model ∧
      FluxPair.cost N_model R_model 3 ≤ 1 / 1000 ∧
      (∀ n : ℕ, 3 ≤ n → a_mag n ≤ 1 / 2) ∧
      (∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        Tendsto (fun m : ℕ =>
          (cubeVortexRatio (a_mag (2 * m)) 0 0) ^
            (((R * T : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ))) atTop (𝓝 1)) := by
  obtain ⟨hlaw, hcost, hper, _, hcoll, _⟩ := magnetic_linear_decay_countermodel
  exact ⟨hlaw, hcost, fun n hn => (hper n hn).1, hcoll⟩

example {m2 s2 m3 s3 lam : ℝ} (hs2 : 0 < s2) (hs3 : 0 < s3) (hm3 : 0 < m3) (hlam : 0 < lam) :
    (eta (suNCasimir 2 (by omega)) m2 s2 = eta (suNCasimir 3 (by omega)) m3 s3 ↔
      (m2 ^ 2 / s2) / (m3 ^ 2 / s3) = 32 / 27) ∧
    eta (suNCasimir 2 (by omega)) (m2 / lam) (s2 / lam ^ 2) =
      eta (suNCasimir 2 (by omega)) m2 s2 :=
  ⟨su2_su3_casimir_ratio hs2 hs3 hm3,
    eta_physical_scale_invariant (suNCasimir 2 (by omega)) hlam m2 s2⟩

example :
    ∃ (m σ : ℕ → ℝ),
      (∀ N : ℕ, 2 ≤ N → 0 < m N ∧ 0 < σ N) ∧
      eta (suNCasimir 2 (by omega)) (m 2) (σ 2) =
        eta (suNCasimir 3 (by omega)) (m 3) (σ 3) ∧
      eta (suNCasimir 4 (by omega)) (m 4) (σ 4) ≠
        eta (suNCasimir 2 (by omega)) (m 2) (σ 2) :=
  two_groups_not_universality

example {c : ℝ} (hc : 0 < c) :
    (∃ W : ℝ → ℝ → ℝ, HasAreaUpperBound W c 1 ∧ ¬ ∃ σ : ℝ, HasSharpStringTension W σ) ∧
    (∃ W : ℝ → ℝ → ℝ, HasAreaUpperBound W c 1 ∧
      Tendsto (fun p : ℝ × ℝ => -Real.log |W p.1 p.2| / (p.1 * p.2)) (atTop ×ˢ atTop) atTop ∧
      ¬ ∃ σ : ℝ, HasSharpStringTension W σ) :=
  ⟨⟨_, area_bound_no_limit hc⟩, ⟨_, area_bound_superlinear hc⟩⟩

example {g : Gauge} {R : Reference g} (Q : Theory R) {m : ℝ} (hm : YMMassGap.Final.AtMass Q m) :
    (∃ h : Test, Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0) ∧
    m ≤ scalarTraceEdge Q :=
  ⟨exists_nonzero_centered_trace Q, global_mass_le_scalar_trace_edge Q hm⟩

example {m₀ α c : ℝ} (hm₀ : 0 < m₀) (hα : 0 < α) (hc : 0 < c) :
    let S := continuousThresholdSpectrum m₀ α c hm₀ hα hc
    S.edge = m₀ ∧ S.Excited ∧ (∀ E : ℝ, S.μ {E} = 0) ∧ ¬ ∃ m : ℝ, HasIsolatedScalarPole S.μ m :=
  continuous_threshold_no_particle_pole hm₀ hα hc

example {Mneg M0 M1 s₁ : ℝ} (hMneg : 0 < Mneg) (hM0 : 0 < M0) (hM1 : 0 < M1)
    (hgap : M0 ^ 2 < Mneg * M1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < M0 / Mneg) :
    (∃ (w₁ w₂ s₂ : ℝ),
      0 < w₁ ∧ 0 < w₂ ∧ M0 / Mneg < s₂ ∧ s₁ < s₂ ∧
      let ρ : Measure ℝ :=
        ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂
      HasIsolatedScalarPole ρ s₁ ∧
      spectralMoment ρ (-1) = Mneg ∧ spectralMoment ρ 0 = M0 ∧ spectralMoment ρ 1 = M1) ∧
    (∃ ρ : Measure ℝ,
      (∀ s : ℝ, ρ {s} = 0) ∧ (¬ ∃ m : ℝ, HasIsolatedScalarPole ρ m) ∧
      ρ (Iic 0) = 0 ∧ (∀ ε : ℝ, 0 < ε → 0 < ρ (Ioo 0 ε)) ∧
      spectralMoment ρ (-1) = Mneg ∧ spectralMoment ρ 0 = M0 ∧ spectralMoment ρ 1 = M1) := by
  refine ⟨two_peak_matches_three_moments_any_low_mass hMneg hM0 hM1 hgap hs₁_pos hs₁_lt, ?_⟩
  obtain ⟨ρ, hatom, hnopole, hzero, hpos, _, _, _, h1, h2, h3⟩ :=
    gapless_continuum_matches_moments hMneg hM0 hM1 hgap
  exact ⟨ρ, hatom, hnopole, hzero, hpos, h1, h2, h3⟩

example (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ 2 * M)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        (wilsonVortexRatio m M β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) ∧
    (wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F) ^ 2 ≤
      wilsonVortexRatio m M β *
        wilsonExpect4 (2 * m) (2 * M) β (fun U => F U * F (thetaLinkSite0 hm U)) :=
  ⟨wilson4D_rect_loop_le_flux_ratio m M hm hM β R T' hR hT',
    wilson4D_periodic_vs_neutral_sq_le_sharp m M hm hM β hF_meas hF_bd hF_dep⟩

example {g : Gauge} {R : Reference g} (Q : Theory R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (m M : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k) (hM : ∀ k, 1 ≤ M k)
    [∀ k, NeZero (2 * m k)] [∀ k, NeZero (2 * M k)]
    (β : ℕ → ℝ)
    (hvr : Tendsto (fun k => wilsonVortexRatio (m k) (M k) (β k)) atTop (𝓝 0))
    (F : ∀ k, Q.H → ℝ → Config4 (2 * m k) (2 * M k) → ℝ)
    (hF_meas : ∀ k y t, Measurable (F k y t))
    (hF_bd : ∀ k y t, ∃ C : ℝ, ∀ U, |F k y t U| ≤ C)
    (hF_dep : ∀ k y t U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F k y t U = F k y t V)
    (hQ_bdd : ∀ y ∈ YMMassGap.Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ),
      ∃ B : ℝ, ∀ᶠ k in atTop, wilsonNeutralReturn4 (m k) (M k) (hm k) (β k) (F k y t) ≤ B)
    (hper_lim : ∀ y ∈ YMMassGap.Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ),
      Tendsto (fun k => wilsonExpect4 (2 * m k) (2 * M k) (β k) (F k y t))
        atTop (𝓝 (inner ℂ y (Q.sector.T t y)).re))
    (hproj_linked : ∀ y ∈ YMMassGap.Final.probes Q, ∀ᶠ k in atTop,
      YMMassGap.Periods.Linked
        (wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y s) -
          wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + h)))
        (wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + h)) -
          wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + 2 * h)))) :
    ∃ m_gap : ℝ, YMMassGap.Final.AtMass Q m_gap ∧ Real.log (125 / 98) / h ≤ m_gap :=
  continuum_mass_gap_of_wilson_flux_refinement Q hs hh m M hm hM β hvr F
    hF_meas hF_bd hF_dep hQ_bdd hper_lim hproj_linked

example {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hσ : 0 < σ) :
    let S := multiChannelSector m₀ hm₀
    let ψ_scalar : ChannelHilbert := lp.single 2 (1 : ℕ) (1 : ℂ)
    let W : ℝ → ℝ → ℝ := fun R T => Real.exp (-σ * R * T)
    S.center ψ_scalar = ψ_scalar ∧
    (∃ hψ : S.center ψ_scalar ≠ 0,
      (YMMassGap.Vacuum.detector S hψ).edge = m₀ ∧
      (YMMassGap.Vacuum.detector S hψ).μ {m₀} = 1 ∧
      (YMMassGap.Vacuum.detector S hψ).μ (Set.Iio m₀) = 0 ∧
      (YMMassGap.Vacuum.detector S hψ).μ (Set.Ioi m₀) = 0) ∧
    HasExactAreaLaw W σ ∧
    (∀ δ : ℝ, ¬ S.HasGap δ) :=
  single_channel_gap_leaves_other_channels_open hm₀ hσ
