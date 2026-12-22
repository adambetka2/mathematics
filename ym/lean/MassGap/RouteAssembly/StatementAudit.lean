import MassGap.RouteAssembly

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Filter Topology
open Gromov.Quantum.ThermalScale
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.VolumeGap YMMassGap.MasterAssembly

example {X Y Z : Type}
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {A : X → Y → ℝ} {B : Y → Z → ℝ} {D_A D_B : ℝ}
    (hA_cont : ∀ x, Continuous (A x)) (hB_cont : ∀ z, Continuous (fun y => B y z))
    (hA_pos : ∀ x y, 0 < A x y) (hB_pos : ∀ y z, 0 < B y z)
    (hDA : 0 ≤ D_A ∧ ∀ x x' y y', A x y * A x' y' ≤ Real.exp D_A * (A x y' * A x' y))
    (hDB : 0 ≤ D_B ∧ ∀ y y' z z', B y z * B y' z' ≤ Real.exp D_B * (B y z' * B y' z)) :
    0 ≤ D_A * Real.tanh (D_B / 4) ∧
    ∀ x x' z z',
      (∫ y, A x y * B y z ∂μ) * (∫ y, A x' y * B y z' ∂μ) ≤
        Real.exp (D_A * Real.tanh (D_B / 4)) *
          ((∫ y, A x y * B y z' ∂μ) * (∫ y, A x' y * B y z ∂μ)) :=
  birkhoff_measure_contraction hA_cont hB_cont hA_pos hB_pos hDA hDB

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Torus.Action G) {t : ℕ} (ht : 1 ≤ t) {D : ℝ}
    (hD : HasProjDiam
      (Torus.slab A ν (shift₃ (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t))) t) D)
    (hD_le : D ≤ 1 / 1000) :
    2 * Real.log (Torus.torus A ν (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t)) (2 * t)) -
      Real.log (Torus.torus A ν (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t)) (2 * (2 * t))) ≤ 1 / 1000 :=
  torus_test_of_slab_projDiam A ht hD hD_le

example (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    Strings.wilsonVortexRatio m M β ≤ Real.tanh (4 * (m : ℝ) ^ 2 * |β|) ∧
    Strings.wilsonVortexRatio m M β < 1 :=
  wilson4D_vortexRatio_le_tanh_all_beta m M hm hM β

example (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬Strings.isSiteNegLink0 e → U e = V e) → F U = F V) :
    (wilsonExpect4 (2 * m) (2 * M) β F - Strings.wilsonNeutralProjExpect4 m M hm β F) ^ 2 ≤
      Real.tanh (4 * (m : ℝ) ^ 2 * |β|) * Strings.wilsonNeutralReturn4 m M hm β F :=
  wilson4D_periodic_vs_neutral_explicit_all_beta m M hm hM β hF_meas hF_bd hF_dep

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β a_time : ℝ} (hβ : 0 < β) (ha : 0 < a_time) :
    TransferGap (wilsonPhysTransfer a b c β) (wilsonPhysVac a b c β)
      (wilsonTopEig a b c β) a_time
      (-Real.log (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * β)) / a_time) :=
  wilson_all_beta_finite_box_transferGap a b c hβ ha

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (α : Fin 3 → Bool) (M : ℕ) :
    let S := Torus.chain (spaceHaar a b c) (wilsonKernel a b c β) M
    let D_M := 12 * ((a * b * c : ℕ) : ℝ) * |β| *
      (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * |β|)) ^ (M - 1)
    (∫ x, ∫ y, (S x y - S (centerTwist α x) y) ^ 2 ∂spaceHaar a b c ∂spaceHaar a b c) ≤
      (Real.tanh (D_M / 4)) ^ 2 *
        (∫ x, ∫ y, (S x y + S (centerTwist α x) y) ^ 2 ∂spaceHaar a b c ∂spaceHaar a b c) :=
  wilsonKernel_centerTwist_flux_ratio a b c β α M

example (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge,
      (Nonempty (Route1StripContract g (tables g)) ∨
       Nonempty (Route1PathsContract g (tables g)) ∨
       Nonempty (Route1BoxesContract g (tables g)) ∨
       Nonempty (Route1CubesContract g (tables g))) ∨
      (Nonempty (Route2ShearContract g (tables g)) ∨
       Nonempty (Route2FlexibilityContract g (tables g)) ∨
       Nonempty (Route2ReturnsContract g (tables g))) ∨
      (Nonempty (Route3BirkhoffContract g (tables g)) ∨
       Nonempty (Route3SubslabContract g (tables g)))) :
    Final.Problem tables ∧ ContinuumTarget.AllGroups tables :=
  clay_problem_of_three_routes tables h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Torus.Action G) (n : ℕ) (z : ℂ) :
    (1 - z.im ^ 2 * VarianceShield.energyVar A ν n z.re / 2) *
        Torus.torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
      ‖Torus.partition (Torus.Action.none G) A ν n z‖ :=
  VarianceShield.partition_norm_ge_var A n z

example {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (4 * β + 1) ≤ 1 - ThermalBridge.Wilson.mean n β :=
  SU2SchwingerDyson.su2_4d_plaquette_nonfreezing hn hβ

example {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ThermalBridge.Wilson.response n β =
      27 * β * (n : ℝ) ^ 4 *
        (SU2SchwingerDyson.meanTransverseFluct4 n β -
          SU2SchwingerDyson.meanTransverseFluct4 (3 * n) β) :=
  SU2SchwingerDyson.su2_4d_response_eq_transverse_diff hn β

example : Nonempty (Torus.Sized (Torus.su2 1) su2Haar) :=
  SU2Faithful.su2_sized

example {C_cor : ℝ → ℝ} (hC : ∀ B, 0 < C_cor B)
    (hcor : ∀ B k (z : ℝ), z ∈ Icc 0 B →
      1 / 2000 ≤ ThermalBridge.Wilson.P (2 * Torus.rung k) z →
      ThermalBridge.Wilson.P (2 * Torus.rung k) z ≤ 3 / 2000 →
      ThermalBridge.Wilson.response (2 * Torus.rung k) z ≤ C_cor B * (k + 1)) :
    let _ := ContinuumTarget.Gauge.group su2Gauge
    let _ := ContinuumTarget.Gauge.top su2Gauge
    let _ := ContinuumTarget.Gauge.hausdorff su2Gauge
    let _ := ContinuumTarget.Gauge.compact su2Gauge
    let _ := ContinuumTarget.Gauge.connected su2Gauge
    let _ := ContinuumTarget.Gauge.charts su2Gauge
    let _ := ContinuumTarget.Gauge.lie su2Gauge
    let _ := Torus.gauge_second su2Gauge
    let _ := Torus.gauge_group su2Gauge
    let _ := Final.borelGauge su2Gauge
    let _ := Final.borelSpace su2Gauge
    ∃ C : Torus.Calibration SU2Faithful.su2Fund (Torus.haar su2Gauge.G),
      Tendsto C.b atTop atTop ∧
      (∀ c, 0 ≤ c → ∃ k, Torus.reading SU2Faithful.su2Fund (Torus.haar su2Gauge.G) k c ≤ 3 / 2000) ∧
      ∀ {R : Reference su2Gauge} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3 * Torus.rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  SU2Faithful.su2Fund_reached_of_lukewarm hC hcor
