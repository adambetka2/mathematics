module

public import MassGap.QuantumRigidity.ComplexFlow
public import MassGap.QuantumRigidity.GTGConvexityBridge
public import MassGap.QuantumRigidity.MultiscaleRiccati
public import MassGap.RouteAssembly.Contracts
public import MassGap.RouteAssembly.SU2FaithfulCalibration
public import MassGap.ContinuumBridge.OSInput
public import MassGap.MultiscalePolymer.BlockingRoutes
public import MassGap.QuantumRigidity.GTGLabels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators ContDiff
open Set Real Filter Topology Metric MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.UnifiedFlowRigidity
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
open YMMassGap.MasterAssembly
open YMMassGap.MasterAssembly.SU2Faithful
open YMMassGap.ContinuumBridge
open YMMassGap.MultiscalePolymer

namespace YMMassGap.QuantumRigidity.ContinuumGTGMaster

section SU2FaithfulFlowShield

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

theorem su2_faithful_flow_bound_reached
    {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ}
    (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading su2Fund (Torus.haar su2Gauge.G) k b →
      reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield su2Fund (Torus.haar su2Gauge.G) k z (P_max B))) :
    StripResponse.Reached su2Gauge su2Fund := by
  obtain ⟨H⟩ := SU2Faithful.su2Fund_sized
  exact paired_gevrey_corridor_reached su2Gauge H hσ hr hshield

theorem su2_faithful_flow_bound_mass_gap
    {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ}
    (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading su2Fund (Torus.haar su2Gauge.G) k b →
      reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield su2Fund (Torus.haar su2Gauge.G) k z (P_max B))) :
    ∃ C : Torus.Calibration su2Fund (Torus.haar su2Gauge.G),
      Tendsto C.b atTop atTop ∧
      ∀ {R : Reference su2Gauge} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3 * rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m := by
  obtain ⟨C, hdiv, _, hmatch⟩ := su2_faithful_flow_bound_reached hσ hr hshield
  exact ⟨C, hdiv, fun Q _ hℓ n hn _ _ M => hmatch Q hℓ n hn M⟩

end SU2FaithfulFlowShield

section MasterCombinedSynthesis

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

inductive QuantumRigidityRoute (g : Gauge) (R : Reference g) : Type 1 where

  | via_reciprocal_rigidity (Q : Theory R) (cA : ℝ) (F : GeneralFamily cA Q.sector)
      (δ : ℝ) (hδ : 0 < δ)
      (hrec : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
        let S := Vacuum.detector Q.sector h
        ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
          (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
          δ ≤ (1 / S.M T + I)⁻¹)

  | via_vacuum_convexity (Q : Theory R) (F : Vacuum.Family Q.sector) (δ : ℝ)
      (hδ : 0 < δ) (hsurv : F.Survives δ)

  | via_complex_flow_shield (Q : Theory R) (A : Torus.Action g.G)
      (H : Torus.Sized A (Torus.haar g.G))
      (σ : ℝ) (hσ : σ ≤ 1)
      (r P_max : ℝ → ℝ) (hr : ∀ B, 0 < r B)
      (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
        1 / 2000 < reading A (Torus.haar g.G) k b →
        reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
        ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
          Nonempty (PairedTorusContourShield A (Torus.haar g.G) k z (P_max B)))
      (hmatch : ∀ C : Torus.Calibration A (Torus.haar g.G),
        Tendsto C.b atTop atTop →
        ∃ (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ → ℕ) (hn : ∀ k, 3 * rung k ≤ n k) (s τ : ℝ),
          Nonempty (Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ))

  | via_uv_flow_corridor (Q : Theory R) (A : Torus.Action g.G)
      (H : Torus.Sized A (Torus.haar g.G))
      (C : ℝ → ℝ) (hC : ∀ B, 0 < C B) (bulk : ℝ → ℕ → ℝ → ℝ)
      (hflow : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
        1 / 2000 < reading A (Torus.haar g.G) k z →
        reading A (Torus.haar g.G) k z ≤ 3 / 2000 →
        (StripResponse.meanEnergy A (Torus.haar g.G) (rung (k + 1)) z - 81 * bulk B k z) -
          81 * (StripResponse.meanEnergy A (Torus.haar g.G) (rung k) z - bulk B k z) ≤
        C B * ((k : ℝ) + 1))
      (hmatch : ∀ Cal : Torus.Calibration A (Torus.haar g.G),
        Tendsto Cal.b atTop atTop →
        ∃ (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ → ℕ) (hn : ∀ k, 3 * rung k ≤ n k) (s τ : ℝ),
          Nonempty (Torus.Match Q.sector (Final.tests Q) (Cal.cutoff hℓ n hn) s τ))

  | via_os_continuum (I : OSContinuumInput g) (href : I.ref = R)
      (Δ : ℝ) (hΔ : 0 < Δ) (hgap : I.HamiltonianSpecGap Δ)

  | via_multiscale_polymer (Q : Theory R) (hcomp : MultiscalePolymerCompletion Q)

theorem QuantumRigidityRoute.solves_group {g : Gauge} {R : Reference g}
    (route : QuantumRigidityRoute g R) :
    ∃ Q : Theory R, ∃! m : ℝ, Final.AtMass Q m := by
  cases route with
  | via_reciprocal_rigidity Q cA F δ hδ hrec =>
    obtain ⟨m, hm, _⟩ := reciprocal_family_mass_gap Q F hδ hrec
    exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨m, hm⟩⟩
  | via_vacuum_convexity Q F δ hδ hsurv =>
    obtain ⟨m, hm, _⟩ := Final.from_vacuum Q F hδ hsurv
    exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨m, hm⟩⟩
  | via_complex_flow_shield Q A H σ hσ r P_max hr hshield hmatch =>
    obtain ⟨C, hdiv, _, hbox⟩ := paired_gevrey_corridor_reached g H hσ hr hshield
    obtain ⟨ℓ, hℓ, n, hn, s, τ, ⟨M⟩⟩ := hmatch C hdiv
    obtain ⟨m, hm, _⟩ := hbox Q hℓ n hn M
    exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨m, hm⟩⟩
  | via_uv_flow_corridor Q A H C hC bulk hflow hmatch =>
    obtain ⟨Cal, hdiv, _, hbox⟩ := unified_flow_screened_corridor_reached g H hC bulk hflow
    obtain ⟨ℓ, hℓ, n, hn, s, τ, ⟨M⟩⟩ := hmatch Cal hdiv
    obtain ⟨m, hm, _⟩ := hbox Q hℓ n hn M
    exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨m, hm⟩⟩
  | via_os_continuum I href Δ hΔ hgap =>
    subst href
    obtain ⟨m, _, hm⟩ := (I.hamiltonian_spec_iff_atMass hΔ).mp hgap
    exact ⟨I.toTheory, MasterAssembly.unique_atMass_of_exists I.toTheory ⟨m, hm⟩⟩
  | via_multiscale_polymer Q hcomp =>
    rcases hcomp with
      ⟨r, a, C, ℓ, t₀, hr, ha, ha', hC, h₀, hMatch⟩ |
      ⟨C, s, τ, hMatch⟩ |
      ⟨F, a, s, ha, n, hn, hMatch⟩ |
      ⟨D, C, hC, b, B, a, m, n, hb, ha, hm, hn, marginal, s, τ, hMatch⟩
    · obtain ⟨t, ht, hblock⟩ := Torus.blocked_passes (Torus.haar g.G) (ℓ := ℓ) hr ha ha' hC h₀
      obtain ⟨D, hM⟩ := hMatch t ht
      obtain ⟨n, hn, s, ⟨M⟩⟩ := hM (hblock D)
      obtain ⟨mass, hmass, _⟩ := Final.from_boxes Q M
      exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨mass, hmass⟩⟩
    · obtain ⟨mass, hmass, _⟩ := Final.from_boxes Q hMatch.some
      exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨mass, hmass⟩⟩
    · obtain ⟨mass, hmass, _⟩ := Final.from_one_box Q F hMatch.some
      exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨mass, hmass⟩⟩
    · obtain ⟨mass, hmass, _⟩ := Final.from_boxes Q hMatch.some
      exact ⟨Q, MasterAssembly.unique_atMass_of_exists Q ⟨mass, hmass⟩⟩

theorem quantum_rigidity_problem
    (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (QuantumRigidityRoute g (tables g))) :
    Final.Problem tables :=
  ⟨MasterAssembly.gauge_nonempty, fun g => (routes g).some.solves_group⟩

theorem quantum_rigidity_allGroups
    (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (QuantumRigidityRoute g (tables g))) :
    ContinuumTarget.AllGroups tables :=
  (Final.exact_target tables).mp (quantum_rigidity_problem tables routes)

end MasterCombinedSynthesis

end YMMassGap.QuantumRigidity.ContinuumGTGMaster
