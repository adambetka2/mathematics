import ym_mass_gap.scale_anomaly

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
  clay_problem_of_scale_anomaly_shield tables present build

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

end GromovStrainAuditChecks

section IWFObstructionsAndDualityChecks

-- Unconditional Jarzynski / KL / all-T Schwinger-Dyson sandwich.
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

-- Unconditional L^2-Laplacian exponential saddle-blowup obstruction on BOTH S^1 = U(1) AND S^3 = SU(2).
example {β T : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) :
    let a := Real.pi - Real.exp (-T)
    let b := Real.pi - (1 / 2) * Real.exp (-T)
    (a < b ∧ 0 < a ∧ b < Real.pi) ∧
    (Real.exp (-β) / (4096 * β ^ 2) * Real.exp (3 * T) ≤
      ∫ φ in a..b, (iwfHess1D β T φ) ^ 2 * Real.exp (β * Real.cos φ)) ∧
    (Real.exp (-β) / (4096 * Real.pi ^ 2 * β ^ 2) * Real.exp T ≤
      ∫ φ in a..b, (iwfLapSU2 β T φ) ^ 2 * Real.sin φ ^ 2 * Real.exp (β * Real.cos φ)) :=
  iwf_saddle_l2_laplacian_blowup_even_on_su2 hβ hT

-- Universal minimax stress-tensor duality for ALL coupling flows (gradient or non-gradient).
example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) (S ψ : A)
    (M : LieAxis Link d → LieAxis Link d → A)
    (hcont : -lieDiv C v = S)
    (hsymm : ∀ i j : LieAxis Link d, M i j = M j i)
    (hbal : ∀ j : LieAxis Link d, lieDiv C (fun i => M i j) = C.X j ψ) :
    (1 / 2 : ℝ) * (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
      C.avg ((C.X i (v j) + C.X j (v i)) * M i j)) = -C.avg (ψ * S) :=
  stress_tensor_duality_all_flows C v S ψ M hcont hsymm hbal

-- Exact Schwinger-Dyson-Poincaré plaquette variance bound.
example {β cF f avgP gradPsq varP : ℝ} (hβ : 0 < β) (hf : 0 < f)
    (hsd : 4 * cF * avgP = β * gradPsq) (hpoinc : f * varP ≤ gradPsq) :
    varP ≤ (4 * cF / (β * f)) * avgP :=
  langevin_poincare_bounds_plaquette_variance hβ hf hsd hpoinc

end IWFObstructionsAndDualityChecks
