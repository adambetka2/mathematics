import MassGap.ClayTrack

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open scoped Classical
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus YMMassGap.ClayTrack

section UniversalCurvature

example (g : Gauge) :
    3 ≤ g.d ∧
    g.ca / 4 < lichnerowiczGap g ∧
    0 < lichnerowiczGap g ∧
    0 < afBetaSlope g ∧
    hkCurvatureDrift g < 0 :=
  gauge_universal_nonabelian_invariants g

example {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    θ / 3 < 1 / θ - Real.cos θ / Real.sin θ :=
  bernoulli_curvature_gt h0 hpi

example (β : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    (∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4 * Real.cos θ) /
      (∫ θ in a..b, Real.sin θ ^ 2 * (su2HK0 β θ) ^ 4) <
    (∫ θ in a..b, Real.sin θ ^ 2 * su2HK0 (4 * β - 1) θ * Real.cos θ) /
      (∫ θ in a..b, Real.sin θ ^ 2 * su2HK0 (4 * β - 1) θ) :=
  su2_hk_decimation_mean_cos_lt β ha hab hb

end UniversalCurvature

section PolymerAndZeroFree

example {Γ : Type*} [DecidableEq Γ] {inc : Γ → Γ → Prop}
    (hinc_refl : ∀ γ, inc γ γ) (hinc_symm : ∀ γ₁ γ₂, inc γ₁ γ₂ → inc γ₂ γ₁)
    (w : Γ → ℂ) (U : Finset Γ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ γ ∈ U, ((U.filter (inc γ)).erase γ).card ≤ D)
    (hact : ∀ γ ∈ U, ‖w γ‖ ≤ 1 / (Real.exp 1 * ((D : ℝ) + 1))) :
    ∀ Λ ⊆ U, polymerZ inc w Λ ≠ 0 :=
  polymer_uniform_lll hinc_refl hinc_symm w U hD hdeg hact

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : Action G) {M : ℝ} (hM : D.Bound M) (ν : Measure G) [IsProbabilityMeasure ν]
    (n : ℕ) {z : ℂ} (hz : ‖z‖ * M ≤ 1 / 12000) :
    partition (Action.none G) D ν n z ≠ 0 :=
  sharp_zero_free_disc D hM ν n hz

example {r : ℝ} (hr : r = 1 / 2 ^ 77) : (10 : ℝ) ^ 19 * r < 1 / 12000 :=
  zero_free_improvement_factor hr

end PolymerAndZeroFree

section GeneralGroupRigidityAndClayEndpoint

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : Action G) {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, Torus.reading D ν k z ≤ 3 / 2000 →
      groupResponse D ν k z ≤ C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) :
    Test (table (D.at b) ν) (rung m) :=
  general_group_length_bound D hC marginal hb hm

example (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), UniversalGroupCompletion Q) :
    Final.Problem tables :=
  clay_problem_three_tracks tables present build

end GeneralGroupRigidityAndClayEndpoint
