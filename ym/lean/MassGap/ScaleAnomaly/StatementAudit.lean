import MassGap.ScaleAnomaly

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open MeasureTheory Set Real Topology Filter Metric
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ClayTrack YMMassGap.StripResponse YMMassGap.Compensation
open YMMassGap.MasterAssembly.VarianceShield YMMassGap.ScaleAnomaly
open Gromov.Physics Gromov.Physics.YangMills YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.CouplingFlowStrain

section LandauAndHaarCancellation

example {P P' P'' : ℝ → ℝ} {b h D : ℝ} (hh : 0 < h)
    (dP : ∀ x ∈ Icc (b - h) b, HasDerivAt P (P' x) x)
    (dP' : ∀ x ∈ Icc (b - h) b, HasDerivAt P' (P'' x) x)
    (hnonneg : 0 ≤ P (b - h))
    (hcurv : ∀ x ∈ Icc (b - h) b, P'' x ≤ D) :
    P' b ≤ P b / h + h / 2 * D :=
  landau_kolmogorov_one_sided hh dP dP' hnonneg hcurv

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) (k : ℕ) (b : ℝ) :
    0 ≤ reading A ν k b :=
  reading_nonneg_all (ν := ν) A k b

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G) (k : ℕ) :
    scaleHeatDefect A ν k 0 = 0 :=
  scaleHeatDefect_at_zero_eq_zero (ν := ν) A k

end LandauAndHaarCancellation

section CorridorClayAndShiftEndpoints

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {B C : ℝ} (hC : 0 < C)
    (hS : ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Torus.Passes A ν :=
  passes_of_log_sq_scaleHeatDefect (ν := ν) A hC hS hb

example (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), ScaleAnomalyGroupCompletion Q) :
    Final.Problem tables :=
  clay_problem_of_scale_anomaly_bound tables present build

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 2000 ≤ t ∧ t ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧ 2 * (b.t p N : ℝ) = b.R p * D N ∧
        ThermalBridge.pressure (table (b.action p N) ν) t ≤ 151 / 100000) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) :=
  shift_pass_of_subscale_pressure (ν := ν) hl D b test

end CorridorClayAndShiftEndpoints

section StrainAndVariationalCompensation

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E B : H →L[ℝ] H} {S₀ S₁ : Branch (family E B)}
    (hground : IsGroundBranch S₀) (lam : ℝ) {d : ℝ} (hd : 0 < d) :
    mean B (S₀.vec lam) - mean B (S₁.vec lam) ≤
      gap S₀ S₁ lam / d + (mean B (S₀.vec lam) - mean B (S₀.vec (lam + d))) :=
  variational_giveback_upper hground lam hd

example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (F : StrainFlow G) {h : H} {f : ℝ} (heig : L h = f • h) :
    2 * ⟪G h, F.D_grad (G h)⟫ - 2 * f * ⟪h, F.D h⟫ = -(2 * ⟪G h, F.strain (G h)⟫) :=
  strain_hessian_cancellation hDir F heig

end StrainAndVariationalCompensation

section DynamicalVerdictChecks

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {D : ℕ → ℝ} (hD : ∀ k, 0 < D k) :
    0 < strongShieldRadius 2 ∧
    ScaleAnomalyShield MasterAssembly.SU2Faithful.su2Fund (Torus.haar su2Gauge.G)
      (strongShieldRadius 2) D :=
  su2Fund_scaleAnomalyShield_strong_coupling hD

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {k₀ : ℕ} {β₀ B : ℝ} {D : ℕ → ℝ}
    (hanchor : reading A ν k₀ β₀ ≤ 3 / 2000)
    (hdiv : ¬ Summable fun k => 1 / Real.sqrt (3 * D (k₀ + 1 + k) / 1000))
    (hW : WeakCouplingScaleAnomalyShield A ν β₀ B D)
    {b : ℝ} (hb : b ∈ Icc β₀ B) :
    b ∈ Torus.Passes A ν :=
  passes_of_weak_coupling_scale_anomaly (ν := ν) A hanchor hdiv hW hb

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {B b_star f₀ q : ℝ} {r : ℕ → ℝ}
    (hb : b_star ∈ Icc 0 B)
    (hq : Real.exp (3 / 160000) < q)
    (hcoex : ∀ n : ℕ, 3 ≤ n →
      table (A.at b_star) ν n n n n = f₀ * ((2 * n : ℕ) : ℝ) ^ 4 + Real.log q + r n)
    (hr : Tendsto r atTop (nhds 0)) :
    Tendsto (fun k => reading A ν k b_star) atTop (nhds (80 * Real.log q)) ∧
    b_star ∉ Torus.Passes A ν ∧
    (∀ C : ℝ, 0 < C →
      ¬ ScaleAnomalyShield A ν B (fun k => C * ((k : ℝ) + 1) ^ 2)) ∧
    (∀ D₀ : ℝ, 0 < D₀ → ¬ UniformScaleAnomalyShield A ν B D₀) :=
  bulk_coexistence_disproves_scaleAnomalyShield (ν := ν) A hb hq hcoex hr

example (g : Gauge) {A : Torus.Action g.G} (H : Torus.Sized A (Torus.haar g.G)) :
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B
          (fun k => C * ((k : ℝ) + 1) ^ 2)) ↔
      (∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C))) ∧
    ((∀ B : ℝ, 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ScaleAnomalyShield A (Torus.haar g.G) B (fun _ => C)) ↔
      (∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G))) ∧
    ((∀ b : ℝ, 0 ≤ b → b ∈ Torus.Passes A (Torus.haar g.G)) ↔
      (∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop)) ∧
    ((∃ Cal : Torus.Calibration A (Torus.haar g.G), Tendsto Cal.b atTop atTop) ↔
      StripResponse.Reached g A) :=
  clay_sized_scaleAnomalyShield_five_way_iff g H

end DynamicalVerdictChecks

section GromovStrainAuditChecks

example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {G_adj : K →L[ℝ] H}
    (hadj : ∀ (x : H) (v : K), ⟪x, G_adj v⟫ = ⟪G x, v⟫)
    (Ω : H) {f₀ ε : ℝ} (hf₀ : 0 < f₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((∀ s : H, ⟪s, Ω⟫ = 0 →
        ∃ v : K, ‖s - G_adj v‖ ≤ ε * ‖s‖ ∧ Real.sqrt f₀ * ‖v‖ ≤ (1 - ε) * ‖s‖) →
      (∀ x : H, ⟪x, Ω⟫ = 0 → f₀ * ‖x‖ ^ 2 ≤ ‖G x‖ ^ 2)) ∧
    (((∀ x : H, ⟪x, Ω⟫ = 0 → f₀ * ‖x‖ ^ 2 ≤ ‖G x‖ ^ 2) ∧
        (∀ s : H, ⟪s, Ω⟫ = 0 → ∃ u : H, ⟪u, Ω⟫ = 0 ∧ G_adj (G u) = s)) →
      (∀ s : H, ⟪s, Ω⟫ = 0 →
        ∃ v : K, ‖s - G_adj v‖ ≤ ε * ‖s‖ ∧ Real.sqrt f₀ * ‖v‖ ≤ (1 - ε) * ‖s‖)) :=
  gromov_continuity_repair_iff_poincare_gap hadj Ω hf₀ hε0 hε1

example :
    (8 / 3 : ℝ) < YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate 2 ∧
    YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate 2 < (8 / 3 : ℝ) + 3 / 100 :=
  su2_horizontal_floor_razor_margin

example :
    (∀ N : ℕ, 2 ≤ N → 2 * YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate N <
      (24 : ℝ) / ((N : ℝ) ^ 2 - 1)) ∧
    ((8 / 3 : ℝ) < (1 / 2) * (2 * YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate 2)) ∧
    ((2 * YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate 2 - (8 / 3 : ℝ)) /
      (2 * YMMassGap.QuantumRigidity.WeakCouplingScaling.suNAsympRate 2) > 1 / 2) :=
  su2_langevin_horizontal_headroom

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C)
    {P P_T u_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_T = (1 / β) • (P_T - P)) :
    let v_T : LieAxis Link d → A := fun i => C.X i u_T
    (-lieDiv C v_T = (P - P_T) - lap C.X u_T) ∧
    (C.avg (P_T - P) = -C.avg (lap C.X u_T)) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_T h +
        C.avg ((grad C.X h h - f • (h * h)) * (P_T - C.avg P_T • (1 : A))) +
        C.avg ((grad C.X h h - f • (h * h)) * (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)))) ∧
    (∀ {c_T c_L : ℝ}, P_T = c_T • (1 : A) → lap C.X u_T = c_L • (1 : A) →
      -lieDiv C v_T = P - C.avg P • (1 : A)) :=
  integrated_wilson_flow_continuity_and_sd hF hβ hscore htelescope

example {f_Lang lam D₀ E_slice C β : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD₀ : 0 < D₀)
    (hC : 0 < C) (hβ : 0 < β) (hf : 0 ≤ f_Lang)
    (hsusc : f_Lang * (((1 + lam) / (1 - lam)) * D₀) ≤ E_slice)
    (hIR : E_slice ≤ C * β * (1 - lam) * D₀) :
    Real.sqrt (f_Lang / (C * β)) ≤ 1 - lam :=
  langevin_sqrt_mass_recovery hlam0 hlam1 hD₀ hC hβ hf hsusc hIR

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) {P : A} {β : ℝ}
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (f : A) :
    lieDiv C (swirlBracketField L C f P) = 0 :=
  swirlBracketField_lieDiv_zero hF hscore f

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) {P u_diff R_T : A} {β : ℝ}
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hdiff : C.H u_diff = (P - C.avg P • (1 : A)) - R_T)
    (f : A) (α : ℝ) :
    let v_hyb : LieAxis Link d → A :=
      fun i => C.X i u_diff + α • swirlBracketField L C f P i
    (-lieDiv C v_hyb = (P - C.avg P • (1 : A)) - R_T) ∧
    (C.avg R_T = 0) ∧
    (∀ {h : A} {lam : ℝ}, C.H h = lam • h →
      C.avg ((grad C.X h h - lam • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_hyb h +
        C.avg ((grad C.X h h - lam • (h * h)) * R_T)) :=
  diffusive_iwf_continuity_and_strain hF hscore hdiff f α

example :
    (∀ x T : ℝ, 0 ≤ x → 0 < T → x * Real.exp (-(T * x)) ≤ 1 / (Real.exp 1 * T)) ∧
    (∀ T : ℝ, 0 < T → (1 / T) * Real.exp (-(T * (1 / T))) = 1 / (Real.exp 1 * T)) ∧
    (∀ f T : ℝ, 0 ≤ f → 0 ≤ T → Real.exp (-(2 * T * f)) ≤ 1) :=
  heat_kernel_gap_free_smoothing_bound

example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ {γ : ℝ} (_hγ : 0 < γ) {f : ℕ → ℝ} (_hf : ∀ L, γ ≤ f L),
      let T_star : ℝ := (1 / γ) * Real.log (1 / ε)
      0 < T_star ∧ ∀ L : ℕ, Real.exp (-(T_star * f L)) ≤ ε) ∧
    (∀ {C : ℝ} (_hC : 0 < C) {f : ℕ → ℝ}
      (_hf0 : ∀ L : ℕ, 0 ≤ f L) (_hfC : ∀ L : ℕ, 1 ≤ L → f L ≤ C / (L : ℝ) ^ 2),
      (∀ T : ℝ, 0 ≤ T → Tendsto (fun L : ℕ => Real.exp (-(T * f L))) atTop (𝓝 1)) ∧
      (∀ (L : ℕ) (_hL : 1 ≤ L) (T : ℝ),
        Real.exp (-(T * f L)) ≤ ε → ((L : ℝ) ^ 2 / C) * Real.log (1 / ε) ≤ T)) :=
  diffusive_screening_time_dichotomy hε0 hε1

example (g : Gauge)
    {κ β β_KP γ_min C_KP : ℝ}
    (hκ : 0 < κ) (hβ : β_KP ≤ β) (hγ : 0 < γ_min) (hCKP : 0 < C_KP)
    {C γ_fluct : ℕ → ℝ} (K : ℕ)
    (hK_le : (K : ℝ) ≤ (β - β_KP) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + 4 * C (j + 1))
    (hfloor : ∀ j < K, γ_min ≤ γ_fluct j)
    (hbasin : C K ≤ C_KP) (hC0_pos : 0 < C 0) :
    let c₀ : ℝ := 1 / (4 * (C_KP + 1 / (3 * γ_min)))
    0 < c₀ ∧ c₀ * Real.exp (-((β - β_KP) / (κ * afBetaSlope g))) ≤ 1 / C 0 :=
  multiscale_langevin_af_scaling_exact g hκ hβ hγ hCKP K hK_le hstep hfloor hbasin hC0_pos

example (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    -(2 * ((n : ℝ) - 1) * Real.tan (r / 2)) ≤ -(((n : ℝ) - 1) * r) ∧
    (n = 1 → -(2 * ((n : ℝ) - 1) * Real.tan (r / 2)) = 0) :=
  kendall_cranston_sphere_curvature_drift n hn hr0 hrpi

example {a ux uy uz wx wy wz : ℝ}
    (hunit : a ^ 2 + ux ^ 2 + uy ^ 2 + uz ^ 2 = 1)
    (him : ux ^ 2 + uy ^ 2 + uz ^ 2 ≠ 0) :
    zeroTrigLC a ux uy uz ux uy uz = (ux, uy, uz) ∧
    (let res := zeroTrigLC a ux uy uz wx wy wz
     res.1 ^ 2 + res.2.1 ^ 2 + res.2.2 ^ 2 = wx ^ 2 + wy ^ 2 + wz ^ 2) :=
  zero_trig_levi_civita_pt_isometry hunit him

example (q ε : Fin 4 → ℝ) (hq_nn : ∀ μ, 0 ≤ q μ) (hq_sum : ∑ μ : Fin 4, q μ = 1) :
    let μ_q : ℝ := ∑ ν : Fin 4, q ν * ε ν
    (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = ∑ μ : Fin 4, q μ * (ε μ - μ_q) ^ 2) ∧
    (0 ≤ ∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2) ∧
    ((∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2 = 0) ↔ (∀ μ : Fin 4, 0 < q μ → ε μ = μ_q)) ∧
    ((ε 0 = 1 ∧ ε 1 = 0 ∧ ε 2 = 0 ∧ ε 3 = 0 ∧ 0 < q 0 ∧ q 0 < 1) →
      6 * (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2) = 6 * q 0 * (1 - q 0) ∧
      0 < 6 * (∑ μ : Fin 4, q μ * (ε μ) ^ 2 - μ_q ^ 2)) :=
  oneill_4d_transverse_variance_theorem q ε hq_nn hq_sum

example (g : Gauge) {κ β β_KP β_basin : ℝ} (hκ : 0 < κ) (hlift : β_KP < β_basin) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    0 < Δβ ∧
    (β - β_basin) / Δβ + (β_basin - β_KP) / Δβ = (β - β_KP) / Δβ ∧
    (β - β_basin) / Δβ < (β - β_KP) / Δβ :=
  deturck_basin_shrinks_middle_window g hκ hlift

example :
    (∀ (n : ℕ) (α : ℝ), α < 3 / 4 →
      0 < ape4DMinGram n α ∧
      ape4DThetaHard n α = 1 / (2 * (1 - (4 / 3 : ℝ) * α) ^ (2 * n))) ∧
    (∀ α : ℝ, ape4DThetaHard 0 α = 1 / 2) ∧
    (∀ α : ℝ, α < 3 / 4 →
      (ape4DThetaHard 2 α ≤ 4 ↔ (1 / 8 : ℝ) ≤ (1 - (4 / 3 : ℝ) * α) ^ 4)) ∧
    (ape4DMinGram 2 (3 / 10) = 162 / 625 ∧
      ape4DThetaHard 2 (3 / 10) = 625 / 162 ∧
      ape4DThetaHard 2 (3 / 10) < 4) ∧
    (4 < ape4DThetaHard 2 (8 / 25)) :=
  ape_4d_hard_blocking_exact_formula

example (v : Fin 4 → ℝ) (lam : ℝ) :
    let u₀ : Fin 16 → Fin 4 → ℝ := fun _ μ => (1 / 2 : ℝ) * v μ
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, u₀ s₁ μ - u₀ s₂ μ = 0) ∧
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, u₀ s₁ μ + u₀ s₂ μ = v μ) ∧
    (∀ s₁ s₂ : Fin 16, ∀ μ : Fin 4, lam * ((u₀ s₁ μ + u₀ s₂ μ) - v μ) = 0) ∧
    (∑ s : Fin 16, ∑ μ : Fin 4, (u₀ s μ) ^ 2 = 4 * ∑ μ : Fin 4, (v μ) ^ 2) :=
  soft_block_spin_k0_variational_theta_four v lam

example {A_P c_P A_I : ℝ} (hAP : 0 ≤ A_P) (hcP : 0 < c_P) (hAI : 0 ≤ A_I) (k : ℕ) :
    (∀ β : ℝ, 0 ≤ β → 0 ≤ A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k)) ∧
    Tendsto (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k)) atTop (𝓝 0) ∧
    (∀ {c₁ ε : ℝ}, 0 < c₁ → 0 < ε →
      ∃ β_UV : ℝ, 0 < β_UV ∧ ∀ β : ℝ, β_UV ≤ β →
        A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) ≤ ε ∧
        1 / (c₁ * β) + A_P * Real.exp (-(c_P * β)) * (A_I * β ^ k) ≤ 2 * ε) :=
  peierls_beats_polynomial_island_gap hAP hcP hAI k

example {A_P c_0 c_P c_B : ℝ} (hAP : 0 < A_P) (hc0 : 0 < c_0) (hgap : c_P < c_B) :
    Tendsto (fun β : ℝ => A_P * Real.exp (-(c_P * β)) * (c_0 * Real.exp (c_B * β)))
      atTop atTop :=
  exponential_barrier_defeats_peierls hAP hc0 hgap

example (ξ : Lat4 → Fin 4 → ℝ) (x : Lat4) (μ : Fin 4) :
    lat4WilsonOp ξ x μ + lat4DeTurckOp ξ x μ = lat4ScalarLinkLap ξ x μ :=
  hodge_deturck_cancels_all_twelve_perpendicular_links ξ x μ

example {E : Type*} [Fintype E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (adj : E → E → Prop) [DecidableRel adj]
    (hadj_symm : ∀ e e' : E, adj e e' ↔ adj e' e)
    (P : E → E → V → V) (hP_iso : ∀ e e' : E, ∀ w : V, ‖P e e' w‖ = ‖w‖) (ξ : E → V) :
    0 ≤ ∑ e : E, ⟪unitDir (ξ e), ∑ e' ∈ Finset.univ.filter (adj e), (ξ e - P e e' (ξ e'))⟫ :=
  covariant_laplacian_l1_nonexpansive adj hadj_symm P hP_iso ξ

example {C γ_fluct : ℕ → ℝ} {B D C_UV : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (K : ℕ)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + 4 * C (j + 1))
    (hlin : ∀ j < K, 1 / γ_fluct j ≤ B + ((K - 1 - j : ℕ) : ℝ) * D)
    (hanchor : C K ≤ C_UV) :
    C 0 ≤ (4 : ℝ) ^ K * (C_UV + B / 3 + D / 9) :=
  multiscale_linear_inv_gap_recursion hB hD K hstep hlin hanchor

example :
    (∀ r : ℝ,
      HasDerivAt chordalS3 (Real.cos (r / 2)) r ∧
      HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-(1 / 2) * Real.sin (r / 2)) r) ∧
    (∀ r : ℝ, 0 < r → r < Real.pi →
      4 * (-(1 / 2) * Real.sin (r / 2)) - 4 * Real.tan (r / 2) * Real.cos (r / 2) =
        -(3 * chordalS3 r) ∧
      4 * (-(1 / 2) * Real.sin (r / 2)) = -(1 * chordalS3 r)) ∧
    (∀ β : ℝ, (0 < 3 - 24 * β) ↔ β < 1 / 8) ∧
    (∀ β : ℝ, (0 < 3 - 20 * β) ↔ β < 3 / 20) :=
  s3_chordal_reflection_eigenfunction_exact

example {β lam ric m_comm : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hric : 0 < ric) (hm : 0 ≤ m_comm) :
    thetaBEk0 β lam 0 0 = 4 ∧
    0 < thetaBEk0 β lam ric m_comm ∧
    thetaBEk0 β lam ric m_comm < 4 ∧
    (2 - Real.sqrt (thetaBEk0 β lam ric m_comm) =
      (8 * (ric + β * m_comm)) / (lam * β + 4 * (ric + β * m_comm))) ∧
    (0 < m_comm → thetaBEk0 β lam ric m_comm < thetaBEk0 β lam ric 0) :=
  su2_ricci_pushes_theta_strictly_below_four hβ hlam hric hm

example {g_coarse d_lift c_resid θ_lift σ_R γ_V E_fine : ℝ}
    (hθ : 0 ≤ θ_lift) (hσ : 0 ≤ σ_R) (hγ : 0 < γ_V) (hEf : 0 ≤ E_fine)
    (hsplit : g_coarse = d_lift + c_resid)
    (hd : d_lift ^ 2 ≤ θ_lift * E_fine)
    (hc : c_resid ^ 2 ≤ (σ_R / γ_V) ^ 2 * E_fine) :
    g_coarse ^ 2 ≤ (Real.sqrt θ_lift + σ_R / γ_V) ^ 2 * E_fine ∧
    (σ_R / γ_V ≤ 2 - Real.sqrt θ_lift → g_coarse ^ 2 ≤ 4 * E_fine) :=
  nonlinear_soft_block_coarse_grad_bound hθ hσ hγ hEf hsplit hd hc

example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ : H} (hPois : L u_ξ = g_ξ) :
    ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ ∧
    (∀ f : H, ⟪f, g_ξ⟫ ^ 2 ≤ ‖G f‖ ^ 2 * ⟪u_ξ, g_ξ⟫) ∧
    ⟪u_ξ, g_ξ⟫ ^ 2 = ‖G u_ξ‖ ^ 2 * ⟪u_ξ, g_ξ⟫ :=
  quantum_greenkubo_coarse_dirichlet_exact hDir hPois

example {C γ_fluct β_seq : ℕ → ℝ} {c₀ C_UV : ℝ}
    (hc₀ : 0 < c₀) (K : ℕ)
    (hβ_pos : ∀ j ≤ K, 0 < β_seq j)
    (hstep : ∀ j < K, C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j)) * C (j + 1))
    (hlin : ∀ j < K, c₀ * β_seq j ≤ γ_fluct j)
    (hanchor : C K ≤ C_UV) :
    β_seq 0 * C 0 ≤ (4 : ℝ) ^ K * (β_seq K * C_UV + 1 / (3 * c₀)) :=
  af_weighted_poincare_recursion hc₀ K hβ_pos hstep hlin hanchor

example :
    (538 / 100 : ℝ) < 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) :=
  su2_subexp_barrier_ceiling_gt_five

example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ r_ξ : H} {W : K} {γ_fluct E_W E_r normXiSq : ℝ}
    (hγ : 0 < γ_fluct) (hEW : 0 ≤ E_W) (hEr : 0 ≤ E_r) (hXi : 0 ≤ normXiSq)
    (hPois : L u_ξ = g_ξ)
    (hDiv : ⟪u_ξ, g_ξ⟫ = ⟪G u_ξ, W⟫ + ⟪u_ξ, r_ξ⟫)
    (hPoinc : γ_fluct * ‖u_ξ‖ ^ 2 ≤ ‖G u_ξ‖ ^ 2)
    (hW : ‖W‖ ^ 2 ≤ E_W * normXiSq)
    (hr : ‖r_ξ‖ ^ 2 ≤ E_r * normXiSq) :
    ⟪u_ξ, g_ξ⟫ ≤ (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 * normXiSq :=
  dual_thomson_greenkubo_bound hDir hγ hEW hEr hXi hPois hDiv hPoinc hW hr

example {a₀ c_spec c β₀ Δβ : ℝ}
    (ha₀ : 0 < a₀) (hc_spec : 0 < c_spec) (hc : 0 < c) (hβ₀ : 0 < β₀) (hΔβ : 0 < Δβ) :
    (∀ k : ℕ,
      Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k) =
        Real.sqrt (c_spec * c / (β₀ + (k : ℝ) * Δβ)) / a₀) ∧
    Tendsto
      (fun k : ℕ =>
        Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 0) ∧
    ∀ m : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ m k ∧ m k ≤ Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ))) →
      Tendsto (fun k : ℕ => m k / (a₀ * (2 : ℝ)⁻¹ ^ k)) atTop (𝓝 0) :=
  unscaled_haar_rg_sqrt_beta_collapse ha₀ hc_spec hc hβ₀ hΔβ

example {Z : ThermalBridge.Table} (H : Gromov.Quantum.Thermal.Tori Z)
    {s t K : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hK : 2 * s ≤ K)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max)
    (hK_large : 2 * (729 / 8 : ℝ) * Real.exp (-(Real.log 2) * (K : ℝ) / (2 * (s : ℝ) ^ 2)) ≤ 1 / 1000) :
    RigidityStep.Test Z (K * t) ∧ ThermalBridge.pressure Z (3 * (K * t)) ≤ 1 / 2000 :=
  ContinuumLog2Wiring.defect_and_pressure_of_log2_threshold H hs ht hK hx_pos hx_lt hcontract hPsi hK_large

example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ : H} {W₀ : K} {normXiSq : ℝ}
    (hPois : L u_ξ = g_ξ) (hGrad : G u_ξ = W₀) (hW₀ : ‖W₀‖ ^ 2 = 4 * normXiSq) :
    ⟪u_ξ, g_ξ⟫ = 4 * normXiSq :=
  u1_zero_mode_greenkubo_exact_four hDir hPois hGrad hW₀

example {Z : ThermalBridge.Table} (H : Gromov.Quantum.Thermal.Tori Z)
    {t : ℕ} (ht : 3 ≤ t)
    (hPsi : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    RigidityStep.Test Z (64 * t) ∧ ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000 :=
  ContinuumLog2Wiring.defect_and_pressure_of_4corner_tenth H ht hPsi

example {u₀ u₁ u₂ u₃ : ℝ} (hs3 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    vec3NormSq (su2WSym1 u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq (su2WSym1Inv u₀ u₁ u₂ u₃) = 1 - (u₂ ^ 2 + u₃ ^ 2) ∧
    vec3NormSq su2X1L = 1 ∧
    vec3NormSq (su2X1R u₀ u₁ u₂ u₃) = 1 :=
  s3_wsym_norm_sq_exact hs3

example (κ u₀ u₁ u₂ u₃ : ℝ) :
    let gradS : Fin 3 → ℝ := ![-κ * u₁, -κ * u₂, -κ * u₃]
    let W : Fin 3 → ℝ := su2WSym1 u₀ u₁ u₂ u₃
    let Winv : Fin 3 → ℝ := su2WSym1Inv u₀ u₁ u₂ u₃
    (κ * u₁ + (gradS 0 * W 0 + gradS 1 * W 1 + gradS 2 * W 2) = 0) ∧
    (κ * u₁ + (gradS 0 * Winv 0 + gradS 1 * Winv 1 + gradS 2 * Winv 2) = 0) :=
  s3_one_link_wsym_zero_residual κ u₀ u₁ u₂ u₃

example {κ : ℝ} (hκ : 0 < κ) :
    su2WSymGibbsEnergy κ = 1 - 2 * YMMassGap.NonabelianRigidity.su2CPerp κ ∧
    1 - 2 * YMMassGap.NonabelianRigidity.su2CPerp κ ≤ 1 - 2 / (2 + Real.sqrt (4 + κ ^ 2)) ∧
    1 / 2 < 1 - 2 * YMMassGap.NonabelianRigidity.su2CPerp κ ∧
    1 - 2 * YMMassGap.NonabelianRigidity.su2CPerp κ < 1 ∧
    (∀ X : ℝ, X ^ 2 = 1 → ((1 / 2 : ℝ) * (X + X)) ^ 2 = 1) :=
  s3_wsym_ricci_drop_vs_u1 hκ

example {c_AF c_g C_r : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hCr : 0 ≤ C_r)
    {E_W E_r γ_fluct : ℝ → ℝ}
    (hEW_le : ∀ β, 0 < β → E_W β ≤ 4 - c_AF / β)
    (hgam_ge : ∀ β, 0 < β → c_g * β ≤ γ_fluct β)
    (hEr_le : ∀ β, 0 < β → E_r β ≤ C_r / β ^ 2) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      (Real.sqrt (E_W β) + Real.sqrt (E_r β / γ_fluct β)) ^ 2 < 4 :=
  dual_thomson_order2_beats_four hcAF hcg hCr hEW_le hgam_ge hEr_le

example {c_AF c_g C₁ : ℝ} (hcAF : 0 < c_AF) (hcg : 0 < c_g) (hC₁ : 0 < C₁)
    (hcomp : c_AF < 4 * Real.sqrt (C₁ / c_g)) :
    ∃ β₁ > 0, ∀ β ≥ β₁,
      4 < (Real.sqrt (4 - c_AF / β) + Real.sqrt ((C₁ / β) / (c_g * β))) ^ 2 :=
  dual_thomson_order1_competes_at_one_div_beta hcAF hcg hC₁ hcomp

example {Z : ThermalBridge.Table} (H : Gromov.Quantum.Thermal.Tori Z)
    {t : ℕ} (ht : 3 ≤ t) (hp : ThermalBridge.pressure Z t ≤ 8 / 135) :
    RigidityStep.Test Z (64 * t) ∧ ThermalBridge.pressure Z (192 * t) ≤ 1 / 2000 :=
  ContinuumLog2Wiring.defect_and_pressure_of_pressure_eight_135 H ht hp

example {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ)
    (hG_sym : ∀ x y : V, G x y = G y x)
    (hCC : ∀ x y : V, ∑ e₀ : E, subGraphCVal src dst G x e₀ * subGraphCVal src dst G y e₀ = G x y)
    (e e' : E) :
    subGraphATot src dst C_A G e e' =
      (if e = e' then subGraphDSym src dst C_A G e else 0) +
      (C_A / 2) * (G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
        G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2) :=
  submersion_laplacian_universal_graph_identity src dst C_A G hG_sym hCC e e'

example {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ)
    (hG_sym : ∀ x y : V, G x y = G y x)
    (hCC : ∀ x y : V, ∑ e₀ : E, subGraphCVal src dst G x e₀ * subGraphCVal src dst G y e₀ = G x y)
    (w u : E → ℝ)
    (hhor : IsPinnedHorizontal src dst G w ∨ IsPinnedHorizontal src dst G u) :
    ∑ e : E, ∑ e' : E, w e * subGraphATot src dst C_A G e e' * u e' =
      ∑ e : E, subGraphDSym src dst C_A G e * w e * u e :=
  submersion_laplacian_horizontal_quadratic_form src dst C_A G hG_sym hCC w u hhor

example {V E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → V) (G : V → V → ℝ)
    (hG_nn : ∀ x y : V, 0 ≤ G x y) :
    (∀ C_A : ℝ, 0 ≤ C_A → ∀ e : E, subGraphDSym src dst C_A G e ≤ -(C_A / 6)) ∧
    ((∀ e e' : E, subGraphATot src dst 0 G e e' = 0) ∧
      (∀ e : E, subGraphDSym src dst 0 G e = 0)) ∧
    (∀ e : E, subGraphDSym src dst 8 G e ≤ -(4 / 3 : ℝ) ∧
      ((0 < G (src e) (src e) ∨ 0 < G (dst e) (dst e)) →
        subGraphDSym src dst 8 G e < -(4 / 3 : ℝ))) ∧
    (∀ N : ℕ, ∀ e : E, subGraphDSym src dst (4 * (N : ℝ)) G e ≤ -(2 * (N : ℝ)) / 3) :=
  submersion_laplacian_m_matrix_and_u1 src dst G hG_nn

example {c₁ C₂ C_r c_γ β E_W E_r γ_fluct : ℝ}
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hcγ : 0 < c_γ)
    (hβ : max (4 * C₂ / c₁) (max (1024 * C_r / (c_γ * c₁ ^ 2)) (c₁ / 2)) ≤ β)
    (hEW_nn : 0 ≤ E_W) (hEW_le : E_W ≤ 4 - c₁ / β + C₂ / β ^ 2)
    (hEr_nn : 0 ≤ E_r) (hEr_le : E_r ≤ C_r / β ^ 2)
    (hgam_ge : c_γ * β ≤ γ_fluct) :
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 - (c₁ / 2) / β ∧
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 :=
  dual_thomson_second_order_strict_below_four hc₁ hC₂ hCr hcγ hβ hEW_nn hEW_le hEr_nn hEr_le hgam_ge

example {Z : ThermalBridge.Table} (H : Gromov.Quantum.Thermal.Tori Z) (K : ℕ) {t_c : ℕ} (ht_c : 3 ≤ t_c)
    (Z_eff : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hmatch1 : Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c =
      Z (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 ^ K * t_c))
    (hmatch2 : Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) =
      Z (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 * (2 ^ K * t_c)))
    (hPsi_eff : 2 * Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c -
        Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) ≤ 1 / 10) :
    RigidityStep.Test Z (64 * (2 ^ K * t_c)) ∧
    ThermalBridge.pressure Z (192 * (2 ^ K * t_c)) ≤ 1 / 2000 :=
  single_box_rg_to_4corner_continuum_gap H K ht_c Z_eff hmatch1 hmatch2 hPsi_eff

example {Z : ThermalBridge.Table} (H : Gromov.Quantum.Thermal.Tori Z) (K : ℕ) {s t_c : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht_c : 3 ≤ t_c)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (Z_eff : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hmatch1 : Z_eff (2 * s * t_c) (2 * s * t_c) (2 * s * t_c) t_c =
      Z (2 * s * (2 ^ K * t_c)) (2 * s * (2 ^ K * t_c)) (2 * s * (2 ^ K * t_c)) (2 ^ K * t_c))
    (hmatch2 : Z_eff (2 * s * t_c) (2 * s * t_c) (2 * s * t_c) (2 * t_c) =
      Z (2 * s * (2 ^ K * t_c)) (2 * s * (2 ^ K * t_c)) (2 * s * (2 ^ K * t_c)) (2 * (2 ^ K * t_c)))
    (hPsi_eff : 2 * Z_eff (2 * s * t_c) (2 * s * t_c) (2 * s * t_c) t_c -
        Z_eff (2 * s * t_c) (2 * s * t_c) (2 * s * t_c) (2 * t_c) ≤ x_max) :
    (RigidityStep.Test Z (14 * s ^ 2 * (2 ^ K * t_c)) ∧
      ThermalBridge.pressure Z (3 * (14 * s ^ 2 * (2 ^ K * t_c))) ≤ 1 / 2000) ∧
    (∀ K_step : ℕ, 2 * s ≤ K_step →
      2 * (729 / 8 : ℝ) * Real.exp (-(Real.log 2) * (K_step : ℝ) / (2 * (s : ℝ) ^ 2)) ≤ 1 / 1000 →
      RigidityStep.Test Z (K_step * (2 ^ K * t_c)) ∧
      ThermalBridge.pressure Z (3 * (K_step * (2 ^ K * t_c))) ≤ 1 / 2000) :=
  single_box_rg_to_log2_continuum_gap H K hs ht_c hx_pos hx_lt hcontract Z_eff hmatch1 hmatch2 hPsi_eff

example (k : Fin 4 → ℝ) (φ : YMMassGap.FrontierVerified.Cell4 → ℂ)
    (hpin : φ YMMassGap.FrontierVerified.cellOrigin = 0) :
    (43 / 100 : ℝ) * ∑ s : YMMassGap.FrontierVerified.Cell4, ‖φ s‖ ^ 2 ≤
      submersionBlochDirichletEnergy k φ ∧
    submersionBlochDirichletEnergy k φ ≤
      16 * ∑ s : YMMassGap.FrontierVerified.Cell4, ‖φ s‖ ^ 2 :=
  submersion_bloch_dirichlet_gap_all_k k φ hpin

example {B c_rem : ℝ} (hB : 2 ≤ B) (hc_pos : 0 < c_rem) (hc_le : c_rem / B ^ 2 ≤ 6 / 100) :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ C_lo < C_hi ∧
      ∀ β₀ : ℝ, B ≤ β₀ →
        ∃ K : ℕ,
          (∀ k < K, B < ((YMMassGap.FrontierVerified.su2RGStep c_rem)^[k] (β₀, 0, 0)).1) ∧
          ((YMMassGap.FrontierVerified.su2RGStep c_rem)^[K] (β₀, 0, 0)).1 ≤ B ∧
          B - 28 / 100 ≤ ((YMMassGap.FrontierVerified.su2RGStep c_rem)^[K] (β₀, 0, 0)).1 ∧
          (∀ k ≤ K, 0 ≤ ((YMMassGap.FrontierVerified.su2RGStep c_rem)^[k] (β₀, 0, 0)).2.2 ∧
            ((YMMassGap.FrontierVerified.su2RGStep c_rem)^[k] (β₀, 0, 0)).2.2 ≤ 2 / 25) ∧
          C_lo * (β₀ ^ ((51 : ℝ) / 121) * Real.exp (-(3 * Real.pi ^ 2 / 11) * β₀)) ≤ (2 : ℝ) ^ (-(K : ℤ)) ∧
          (2 : ℝ) ^ (-(K : ℤ)) ≤ C_hi * (β₀ ^ ((51 : ℝ) / 121) * Real.exp (-(3 * Real.pi ^ 2 / 11) * β₀)) :=
  su2_uv_rg_general_trapping_cone_and_scaling hB hc_pos hc_le

example {β E_W E_r γ_fluct : ℝ}
    (hβ : (385 / 100 : ℝ) ≤ β)
    (hEW_nn : 0 ≤ E_W) (hEW_le : E_W ≤ 4 - (185 / 100 : ℝ) / β + (1 / 4 : ℝ) / β ^ 2)
    (hEr_nn : 0 ≤ E_r) (hEr_le : E_r ≤ (1 : ℝ) / β ^ 3)
    (hgam_ge : 2 + (142 / 100 : ℝ) * β ≤ γ_fluct) :
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤
      4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β ∧
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤
      4 - (44 * Real.log 2 / (3 * Real.pi ^ 2) +
        (4 * (2 * (4 : ℝ) ^ 2 * afBeta1 YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2)) /
          (385 / 100 : ℝ)) / β ∧
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 :=
  brillouin_submersion_certified_B385 hβ hEW_nn hEW_le hEr_nn hEr_le hgam_ge

example (L T : ℕ) [NeZero L] [NeZero T] :
    (1 / 8 : ℝ) * Real.log (12 * (385 / 100 : ℝ)) ≤ wilsonDefFreeEnergy4 (2 * L) (2 * T) (385 / 100) ∧
    wilsonDefFreeEnergy4 (2 * L) (2 * T) (385 / 100) ≤ 34 / 10 ∧
    wilsonExpect4 (2 * L) (2 * T) (385 / 100) avgPlaqDefect4 ≤ 89 / 100 := by
  have hm := bare_wilson_uv_385_unconditional.2.1 L T
  exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

example (k : Fin 4 → ℝ) (A : YMMassGap.FrontierVerified.Cell4 → Fin 4 → ℂ)
    (hdiv : ∀ s : YMMassGap.FrontierVerified.Cell4, s ≠ YMMassGap.FrontierVerified.cellOrigin →
      YMMassGap.FrontierVerified.fbDiv k A s = 0) :
    (142 / 100 : ℝ) * ∑ s : YMMassGap.FrontierVerified.Cell4, ∑ μ : Fin 4, ‖A s μ‖ ^ 2 ≤
      (∑ s : YMMassGap.FrontierVerified.Cell4, ∑ μ : Fin 4,
        star (A s μ) * YMMassGap.FrontierVerified.fbCurlStarCurl k A s μ).re +
        25 * ∑ μ : Fin 4, ‖YMMassGap.FrontierVerified.fbB k (3 / 10) 2 A μ‖ ^ 2 :=
  submersion_bloch_horizontal_hessian_gap_all_k k A hdiv

example (L T : ℕ) [NeZero L] [NeZero T] {η β : ℝ}
    (hη0 : 0 ≤ η) (hβ : 0 < β) (hη_cone : η ≤ (142 / 100 : ℝ) ^ 2 / 1800)
    (U : Config4 (2 * L) (2 * T))
    (hU : U ∈ YMMassGap.QuantumRigidity.Concrete4DWeakLattice.SmallField4 (2 * L) (2 * T) η) :
    2 + (71 / 100 : ℝ) * β ≤ 2 + (142 / 100 - su2WeitzenbockCW * Real.sqrt (2 * η)) * β :=
  (ape2_smallfield_weitzenbock_floor_unconditional_4d L T hη0 hβ hη_cone U hU).2.1

example {β E_W E_r γ_G κ_bad Θ_B : ℝ} (hβ : (385 / 100 : ℝ) ≤ β)
    (hEW0 : 0 ≤ E_W) (hEW : E_W ≤ 4 - (185 / 100 : ℝ) / β + (1 / 4 : ℝ) / β ^ 2)
    (hEr0 : 0 ≤ E_r) (hEr : E_r ≤ (3 / 5 : ℝ) / β ^ 3)
    (hgam : 2 + (71 / 100 : ℝ) * β ≤ γ_G)
    (hbad : κ_bad * (Θ_B - (Real.sqrt E_W + Real.sqrt (E_r / γ_G)) ^ 2) ≤ (3 / 50 : ℝ) / β) :
    (1 - κ_bad) * (Real.sqrt E_W + Real.sqrt (E_r / γ_G)) ^ 2 + κ_bad * Θ_B ≤
      4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β ∧
    (1 - κ_bad) * (Real.sqrt E_W + Real.sqrt (E_r / γ_G)) ^ 2 + κ_bad * Θ_B < 4 :=
  bare_wilson_uv_385_unconditional.2.2.2.2.1 hβ hEW0 hEW hEr0 hEr hgam hbad

example (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)] {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) {β : ℝ} (hβ : (15 : ℝ) ≤ β) :
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
      (1 / 180 : ℝ) ^ A.card ∧
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
      (1 / 300000 : ℝ) ^ A.card :=
  (wilson4D_local_peierls_certified_8_10_12_15 L hL hμν A).2.2.2.2 hβ

example (L T : ℕ) [NeZero L] [NeZero T] (c : Fin 7) (β : ℝ) (U : Config4 (2 * L) (2 * T)) :
    wilsonAction4 β U =
      wilsonAction4Color7Ext c β U + ∑ s : Site4 (2 * L) (2 * T), wilsonAction4Color7Star c s β U :=
  (wilson4D_color7_star_action_factorization L T c β).1 U

example {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L T : ℕ) [NeZero L] [NeZero T] {B : ℝ} (hB : 0 ≤ B)
    (w : Site4 (2 * L) (2 * T) → K)
    (horth : ∀ s₁ s₂ : Site4 (2 * L) (2 * T),
      maskColor7 (torusSiteMask s₁) = maskColor7 (torusSiteMask s₂) → s₁ ≠ s₂ → ⟪w s₁, w s₂⟫ = 0)
    (hnorm : ∀ s : Site4 (2 * L) (2 * T), ‖w s‖ ^ 2 ≤ B) :
    Gromov.Quantum.GTG.Overlap w (7 * B) :=
  (dgtg_7color_star_overlap_budget L T hB w horth hnorm).1

example {L : ℕ} (hL : 2 ≤ L) [NeZero (2 * L)] {μ ν : Fin 4} (hμν : μ < ν)
    (x : Site4 (2 * L) (2 * L)) {β : ℝ} (hβ : (15 : ℝ) ≤ β) :
    6 * wilsonExpect4 (2 * L) (2 * L) β (plaqDefInd4 1 μ ν x) * β ≤ 51 / 100 ∧
    7 * wilsonExpect4 (2 * L) (2 * L) β (plaqDefInd4 (3 / 2) μ ν x) * 1400 * β ≤ 51 / 100 :=
  top_bound.2.2.2.1 hL hμν x hβ

example :
    (8 : ℝ) - 385 / 100 < 17 * (44 * Real.log 2 / (12 * Real.pi ^ 2)) ∧
    (15 : ℝ) - 8 < 28 * (44 * Real.log 2 / (12 * Real.pi ^ 2)) ∧
    (15 : ℝ) - 385 / 100 < 44 * (44 * Real.log 2 / (12 * Real.pi ^ 2)) :=
  top_bound.2.2.2.2.1

example (a : Fin 3) {κ : ℝ} (hκ15 : 15 ≤ κ) :
    let E_W := su2VMExpect κ (fun u => ∑ b : Fin 3, su2PolyFlux κ a b u ^ 2)
    let E_r := su2VMExpect κ (fun u => (κ * su2PolyC1 κ * (1 - u.1 0) ^ 2 * su2Im u a) ^ 2)
    let cAF : ℝ := 44 * Real.log 2 / (3 * Real.pi ^ 2)
    (0 ≤ E_W ∧ E_W ≤ 1 - 2 / κ) ∧
    (0 ≤ E_r ∧ E_r ≤ 228 * su2PolyC1 κ ^ 2 / κ ^ 3 ∧ E_r ≤ 228 / κ ^ 3) ∧
    (∀ γ : ℝ, 2 + (71 / 100 : ℝ) * κ ≤ γ →
      (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤ 1 - 1 / (3 * κ) ∧
      4 * (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤ 4 - 4 / (3 * κ) ∧
      4 * (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 < 4 - cAF / κ) ∧
    (∀ γ : ℝ, κ ≤ γ →
      (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤ 1 - 1 / (2 * κ) ∧
      4 * (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤ 4 - 2 / κ) ∧
    (140 ≤ κ →
      (Real.sqrt E_W + Real.sqrt (E_r / 3)) ^ 2 ≤ 1 - 1 / (2 * κ) ∧
      4 * (Real.sqrt E_W + Real.sqrt (E_r / 3)) ^ 2 < 4 - cAF / κ) :=
  su2_vmf_exact_moments_and_dual_thomson_cert a hκ15

example {κ : ℝ} (hκ8 : 8 ≤ κ) :
    let m : ℝ := s1VMExpect κ Real.cos
    let D_F : ℝ := s1VMExpect κ (fun θ => Real.cos θ ^ 2)
    0 < s1VMNorm κ ∧
    HasDerivAt (fun θ₀ : ℝ => s1VMExpect κ (fun θ => Real.sin (θ + θ₀))) m 0 ∧
    D_F = 1 - m / κ ∧
    0 < D_F ∧
    1 - 4 / κ ^ 2 ≤ m ^ 2 / D_F ∧
    (16 ≤ κ → 4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / κ < 4 * (m ^ 2 / D_F)) :=
  u1_s1_coarse_contraction_no_linear_drop hκ8

example {L T : ℕ} [NeZero L] [NeZero T] (β lam γ : ℝ) (hγ : 0 < γ)
    {B : Config4 (2 * L) (2 * T) → Config4 L T} (hB : Continuous B)
    (V : Config4 L T) (e_c : Link4 L T) (a : Fin 3)
    {XS_tot : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hS_tot : ∀ e b, HasLinkLeftDeriv e b
      (fun U => -wilsonAction4 β U - lam * ∑ e' : Link4 L T, SU2.normTrace ((V e')⁻¹ * B U e')) (XS_tot e b))
    {F : Config4 (2 * L) (2 * T) → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b))
    {W XW : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hW : ∀ e b, HasLinkLeftDeriv e b (W e b) (XW e b))
    (hpoinc : condWilsonVar4 β lam B V F ≤
      (1 / γ) * condWilsonExpect4 β lam B V (fun U => ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, XF e b U ^ 2)) :
    let divW : Config4 (2 * L) (2 * T) → ℝ := fun U =>
      ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, (-XW e b U + XS_tot e b U * W e b U)
    let r : Config4 (2 * L) (2 * T) → ℝ := fun U =>
      lam * su2Im ((V e_c)⁻¹ * B U e_c) a - divW U
    let E_W : ℝ := condWilsonExpect4 β lam B V (fun U => ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, W e b U ^ 2)
    let E_r : ℝ := condWilsonExpect4 β lam B V (fun U => r U ^ 2)
    let D_F : ℝ := condWilsonExpect4 β lam B V (fun U => ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, XF e b U ^ 2)
    (deriv (fun s : ℝ => condWilsonExpect4 β lam B (Function.update V e_c (V e_c * su2ExpAxis a s)) F) 0) ^ 2 ≤
      (Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 * D_F :=
  condWilson4D_dual_thomson_bound β lam γ hγ hB V e_c a hS_tot hF hW hpoinc

example (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ16 : 16 ≤ β)
    (U : Config4 (2 * L) (2 * T))
    (hU_ball : ∀ e : Link4 (2 * L) (2 * T), 1 - SU2.normTrace (U e) ≤ 1 / 1000000)
    (ξ : Link4 (2 * L) (2 * T) → Fin 3 → ℝ)
    (hdiv : ∀ x : Site4 (2 * L) (2 * T),
      x ≠ liftCorner4 (YMMassGap.QuantumRigidity.Concrete4DWeakLattice.blockSite4 x) → torusDiv4R3 ξ x = 0)
    (G : Site4 (2 * L) (2 * T) → Site4 (2 * L) (2 * T) → ℝ)
    (hG_nn : ∀ x y : Site4 (2 * L) (2 * T), 0 ≤ G x y) :
    (∀ r : ℝ, 0 < r → r < Real.pi → (2 / 3 : ℝ) ≤ s3HaarLogPotDeriv2 r) ∧
    (1 - 4 / β ^ 2 ≤ s1VMExpect β Real.cos ^ 2 / s1VMExpect β (fun θ => Real.cos θ ^ 2)) := by
  have hm := bare_wilson L T hβ16 U hU_ball ξ hdiv G hG_nn
  exact ⟨hm.2.1, hm.2.2.2.1.1⟩

example (L T : ℕ) [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T))
    (φ : Site4 (2 * L) (2 * T) → Fin 3 → ℝ)
    (hpin : ∀ x_c : Site4 L T, φ (liftCorner4 x_c) = 0) :
    (∀ e : Link4 (2 * L) (2 * T), isCellTreeLink4 e → fixCellTree4 U e = 1) ∧
    (43 / 100 : ℝ) * ∑ x : Site4 (2 * L) (2 * T), r3NormSq (φ x) ≤ covResGaugeEnergy4 U φ ∧
    (covResGaugeEnergy4 U φ = 0 → ∀ x : Site4 (2 * L) (2 * T), φ x = 0) := by
  have h1 := (cellTreeGauge4_fixes_tree_and_res_gauge_inv L T).1 U
  have h2 := torus4D_covariant_res_gauge_laplacian_no_gribov L T U φ hpin
  exact ⟨h1, h2.2.1, h2.2.2⟩

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (F ℓ : ι → ℝ)
    (K₂ : ι → ι → ℝ) (hK₂_sym : ∀ i j, K₂ i j = K₂ j i)
    (K₃ : ι → ι → ι → ℝ)
    (hK₃_sym12 : ∀ i j k, K₃ i j k = K₃ j i k)
    (hK₃_sym13 : ∀ i j k, K₃ i j k = K₃ k j i) :
    let w₁ : ι → ℝ := fun i => F i / lam i
    let M₂ : ι → ι → ℝ := fun i j => -K₂ i j / (lam i + lam j)
    let M₃ : ι → ι → ι → ℝ := fun i j k => -K₃ i j k / (lam i + lam j + lam k)
    let v₀ : ι → ℝ := fun i => ℓ i / lam i
    let df₁ : (ι → ℝ) → ι → ℝ := fun _ i => w₁ i
    let df₂ : (ι → ℝ) → ι → ℝ := fun c i => ∑ j, M₂ i j * c j
    let df₃ : (ι → ℝ) → ι → ℝ := fun c i => (1 / 2 : ℝ) * ∑ j, ∑ k, M₃ i j k * c j * c k
    let df₀ : (ι → ℝ) → ι → ℝ := fun _ i => v₀ i
    (∀ c : ι → ℝ, ∑ i, (lam i * c i) * df₁ c i = ∑ i, F i * c i) ∧
    (∀ c : ι → ℝ, ∑ i, (lam i * c i) * df₂ c i + (1 / 2 : ℝ) * ∑ i, ∑ j, K₂ i j * c i * c j = 0) ∧
    (∀ c : ι → ℝ, ∑ i, (lam i * c i) * df₃ c i +
      (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, K₃ i j k * c i * c j * c k = 0) ∧
    (∀ c : ι → ℝ, -(∑ i, ℓ i * c i) + ∑ i, (lam i * c i) * df₀ c i = 0) ∧
    ((∀ i j, K₂ i j = 0) → (∀ i j k, K₃ i j k = 0) → (∀ i, ℓ i = 0) →
      ∀ (β : ℝ) (c : ι → ℝ),
        ∑ i, (df₁ c i + df₂ c i + df₃ c i + (1 / β) * df₀ c i) ^ 2 = ∑ i, (F i / lam i) ^ 2) :=
  coupled_4d_degree3_sylvester_flux_cancellation lam hlam F ℓ K₂ hK₂_sym K₃ hK₃_sym12 hK₃_sym13

example {L T : ℕ} [NeZero L] [NeZero T] (β lam γ_sf γ_glob : ℝ)
    (hγ_sf : 0 < γ_sf) (hγ_glob : 0 < γ_glob)
    {B : Config4 (2 * L) (2 * T) → Config4 L T} (hB : Continuous B)
    (V : Config4 L T) (e_c : Link4 L T) (a : Fin 3)
    {XS_tot : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hS_tot : ∀ e b, HasLinkLeftDeriv e b
      (fun U => -wilsonAction4 β U - lam * ∑ e' : Link4 L T, SU2.normTrace ((V e')⁻¹ * B U e')) (XS_tot e b))
    {F : Config4 (2 * L) (2 * T) → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b))
    {W XW : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hW : ∀ e b, HasLinkLeftDeriv e b (W e b) (XW e b))
    {χ : Config4 (2 * L) (2 * T) → ℝ} {Xχ : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ}
    (hχ : ∀ e b, HasLinkLeftDeriv e b χ (Xχ e b))
    (hχ_bounds : ∀ U, 0 ≤ χ U ∧ χ U ≤ 1)
    (hm_pos : 0 < condWilsonExpect4 β lam B V χ)
    (hpoinc_sf :
      let cFχ := condWilsonExpect4 β lam B V (fun U => χ U * F U) / condWilsonExpect4 β lam B V χ
      condWilsonExpect4 β lam B V (fun U => χ U * (F U - cFχ) ^ 2) ≤
        (1 / γ_sf) * condWilsonExpect4 β lam B V (fun U => χ U * ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, XF e b U ^ 2))
    (hpoinc_glob : condWilsonVar4 β lam B V F ≤
      (1 / γ_glob) * condWilsonExpect4 β lam B V (fun U => ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, XF e b U ^ 2)) :
    let W_safe : Link4 (2 * L) (2 * T) → Fin 3 → Config4 (2 * L) (2 * T) → ℝ := fun e b U => χ U * W e b U
    let divW : Config4 (2 * L) (2 * T) → ℝ := fun U =>
      ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, (-XW e b U + XS_tot e b U * W e b U)
    let r_sf : Config4 (2 * L) (2 * T) → ℝ := fun U =>
      lam * su2Im ((V e_c)⁻¹ * B U e_c) a - divW U
    let c_rχ : ℝ := condWilsonExpect4 β lam B V (fun U => χ U * r_sf U) / condWilsonExpect4 β lam B V χ
    let r_bad : Config4 (2 * L) (2 * T) → ℝ := fun U =>
      (1 - χ U) * (lam * su2Im ((V e_c)⁻¹ * B U e_c) a - c_rχ) +
        ∑ e : Link4 (2 * L) (2 * T), ∑ b : Fin 3, Xχ e b U * W e b U
    let E_W_safe : ℝ := condWilsonExpect4 β lam B V (fun U => ∑ e, ∑ b, W_safe e b U ^ 2)
    let V_sf : ℝ := condWilsonExpect4 β lam B V (fun U => χ U * (r_sf U - c_rχ) ^ 2)
    let E_bad : ℝ := condWilsonExpect4 β lam B V (fun U => r_bad U ^ 2)
    let D_F : ℝ := condWilsonExpect4 β lam B V (fun U => ∑ e, ∑ b, XF e b U ^ 2)
    (deriv (fun s : ℝ => condWilsonExpect4 β lam B (Function.update V e_c (V e_c * su2ExpAxis a s)) F) 0) ^ 2 ≤
      (Real.sqrt E_W_safe + Real.sqrt (V_sf / γ_sf) + Real.sqrt (E_bad / γ_glob)) ^ 2 * D_F :=
  (condWilson4D_local_cutoff_large_field_dual_thomson β lam γ_sf γ_glob hγ_sf hγ_glob hB V e_c a
    hS_tot hF hW hχ hχ_bounds hm_pos hpoinc_sf hpoinc_glob).2.2.1

example (L T : ℕ) [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T))
    (φ : Site4 (2 * L) (2 * T) → Fin 3 → ℝ)
    (hpin : ∀ x_c : Site4 L T, φ (liftCorner4 x_c) = 0)
    (P_loc : Finset (Site4 (2 * L) (2 * T) × Fin 4 × Fin 4))
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    {β E_W_safe V_sf E_bad γ_sf γ_glob : ℝ}
    (hβ2M : (2000000 : ℝ) ≤ β)
    (hEW0 : 0 ≤ E_W_safe) (hEW : E_W_safe ≤ 4 - 12 / β + 100 / β ^ 2)
    (hV0 : 0 ≤ V_sf) (hV : V_sf ≤ 6000 / β ^ 2)
    (hEb0 : 0 ≤ E_bad) (hEb : E_bad ≤ 1000 * Real.exp (-(1 / 2 * β)))
    (hgsf : (71 / 100 : ℝ) * β ≤ γ_sf)
    (hgglob : Real.exp (-(0 * β)) ≤ γ_glob) :
    (Real.sqrt E_W_safe + Real.sqrt (V_sf / γ_sf) + Real.sqrt (E_bad / γ_glob)) ^ 2 <
      4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β ∧
    4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β <
      (Real.sqrt 4 + Real.sqrt (0 / γ_sf) + Real.sqrt (0 / γ_glob)) ^ 2 :=
  (coupled_4d_step2_step3 L T U φ hpin P_loc hη₀).2.2.2 hβ2M hEW0 hEW hV0 hV hEb0 hEb hgsf hgglob

end GromovStrainAuditChecks

section IWFObstructionsAndDualityChecks

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P P_T u_T lapU : Ω → ℝ} {β cF : ℝ} (hβ : 0 < β)
    (hP : Integrable P μ) (hPT : Integrable P_T μ) (hu : Integrable u_T μ)
    (hexp_int : Integrable (fun ω => Real.exp (β * (P_T ω - P ω) - 4 * cF * β * u_T ω)) μ)
    (hmono : ∀ ω, P ω ≤ P_T ω)
    (hjarz : ∫ ω, Real.exp (β * (P_T ω - P ω) - 4 * cF * β * u_T ω) ∂μ = 1)
    (hsd : -(∫ ω, lapU ω ∂μ) = ∫ ω, (P_T ω - P ω) ∂μ) :
    0 ≤ -(∫ ω, lapU ω ∂μ) ∧
    -(∫ ω, lapU ω ∂μ) = ∫ ω, (P_T ω - P ω) ∂μ ∧
    ∫ ω, (P_T ω - P ω) ∂μ ≤ 4 * cF * ∫ ω, u_T ω ∂μ :=
  wilson_flow_jarzynski_kl_and_sd_bounds hβ hP hPT hu hexp_int hmono hjarz hsd

example {β T : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) :
    let a := Real.pi - Real.exp (-T)
    let b := Real.pi - (1 / 2) * Real.exp (-T)
    (a < b ∧ 0 < a ∧ b < Real.pi) ∧
    (Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) ≤
      ∫ φ in a..b, (iwfHess1D β T φ) ^ 2 * Real.exp (β * Real.cos φ)) ∧
    (Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T ≤
      ∫ φ in a..b, (iwfLapSU2 β T φ) ^ 2 * Real.sin φ ^ 2 * Real.exp (β * Real.cos φ)) :=
  iwf_saddle_l2_laplacian_blowup_even_on_su2 hβ hT

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) (S ψ : A)
    (M : LieAxis Link d → LieAxis Link d → A)
    (hcont : -lieDiv C v = S)
    (hsymm : ∀ i j : LieAxis Link d, M i j = M j i)
    (hbal : ∀ j : LieAxis Link d, lieDiv C (fun i => M i j) = C.X j ψ) :
    (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
      C.avg ((C.X i (v j) + C.X j (v i)) * M i j)) = -C.avg (ψ * S) :=
  stress_tensor_duality_all_flows C v S ψ M hcont hsymm hbal

example {β cF f avgP gradPsq varP : ℝ} (hβ : 0 < β) (hf : 0 < f)
    (hsd : 4 * cF * avgP = β * gradPsq) (hpoinc : f * varP ≤ gradPsq) :
    varP ≤ (4 * cF / (β * f)) * avgP :=
  langevin_poincare_bounds_plaquette_variance hβ hf hsd hpoinc

end IWFObstructionsAndDualityChecks
