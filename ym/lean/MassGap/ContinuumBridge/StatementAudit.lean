import MassGap.ContinuumBridge

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ContinuumBridge
  YMMassGap.ContinuumBridge.NonVacuity YMMassGap.RigidityStep YMMassGap.Torus

example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ n : ℕ, (∫ E, Real.exp (-(n : ℝ) * E) ∂μ) = ∫ E, Real.exp (-(n : ℝ) * E) ∂ν) :
    μ = ν :=
  measure_ext_of_laplace_nat hμ hν heq

example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ u : ℝ, 0 ≤ u → (∫ E, Real.exp (-u * E) ∂μ) = ∫ E, Real.exp (-u * E) ∂ν)
    (t : ℝ) :
    (∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂μ) =
      ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂ν :=
  fourier_eq_of_laplace_eq hμ hν heq t

example {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ E ∂μ, 0 ≤ E) :
    Tendsto (fun u : ℝ => ∫ E, Real.exp (-u * E) ∂μ) atTop (𝓝 (μ.real {0})) :=
  tendsto_laplace_atTop_atom_zero hμ

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P : PreHamiltonianPVM ℋ) {ι : Type*} (x : ι → Q.H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (x i) (Q.sector.T u (x i))).re = ∫ E, Real.exp (-u * E) ∂P.law (y i))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.proj (({0} ∪ Ici Δ : Set ℝ)ᶜ) = 0 ↔ ∃ m : ℝ, Δ ≤ m ∧ Final.AtMass Q m :=
  atMass_iff_hamiltonian_spec_of_euclidean Q P x y hx hy he hΔ

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P : PreHamiltonianPVM ℋ)
    (y : AxisContinuum.compactStates Q.fields → ℋ)
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ w : AxisContinuum.compactStates Q.fields, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (w : Q.H) (Q.sector.T u (w : Q.H))).re = ∫ E, Real.exp (-u * E) ∂P.law (y w))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.proj (({0} ∪ Ici Δ : Set ℝ)ᶜ) = 0 ↔ ∃ m : ℝ, Δ ≤ m ∧ Final.AtMass Q m :=
  atMass_iff_hamiltonian_spec_of_compact_words Q P y hy he hΔ

example {g : Gauge} (I : OSContinuumInput g) {Δ : ℝ} (hΔ : 0 < Δ) :
    I.ham.proj (({0} ∪ Ici Δ : Set ℝ)ᶜ) = 0 ↔
      ∃ m : ℝ, Δ ≤ m ∧ Final.AtMass I.toTheory m :=
  I.hamiltonian_spec_iff_atMass hΔ

example {g : Gauge} (I : OSContinuumInput g) (m : ℝ) :
    Final.AtMass I.toTheory m ↔
      0 < m ∧ IsLUB {d : ℝ | 0 < d ∧ I.ham.proj (({0} ∪ Ici d : Set ℝ)ᶜ) = 0} m :=
  I.atMass_iff_hamiltonian_lub m

example (E : OSEuclideanData) (x y : E.ℋ) :
    Tendsto (fun u : ℝ => inner ℂ x (E.T_E u y)) atTop (𝓝 (inner ℂ x E.Ω * inner ℂ E.Ω y)) :=
  E.clustering_full x y

example (tables : (g : Gauge) → Reference g)
    (build : ∀ g : Gauge, ∃ (I : OSContinuumInput g) (_ : I.ref = tables g) (Δ : ℝ),
      0 < Δ ∧ I.HamiltonianSpecGap Δ) :
    Final.Problem tables :=
  OSContinuumInput.problem_of_os_inputs tables build

section TorusAudit

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelAudit (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceAudit (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (A : ℕ → Torus.Action g.G) (p : ℕ → Torus.Plan)
    (test : ∀ i, Test (Torus.table (A i) (Torus.haar g.G)) (p i).t)
    (large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop)
    (B₀ : Q.H → ∀ i, Torus.Insertion g.G (p i).N)
    (hfour : ∀ w ∈ AxisContinuum.compactStates Q.fields, ∃ M : ℝ, ∀ i k, k ≤ 2 →
      (B₀ w i).fourfold (Torus.haar g.G) (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ M)
    (hconv : ∀ k : ℕ, k ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Insertion.reading₂ (Torus.haar g.G) (A i) (B₀ w₁ i) (B₀ w₂ i)
          ((p i).s + k * (p i).step) ((p i).E - k * (p i).step))
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (k : ℝ) * h) w₂)))) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m :=
  from_word_schwinger_cubes Q hs hh A p test large B₀ hfour hconv

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (C : ℕ → Torus.Cutoff (Torus.haar g.G)) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hdur : Tendsto (fun i => (C i).a * (2 * ((C i).t : ℝ))) atTop (𝓝 τ))
    (B₀ : Q.H → ∀ i, (C i).Probe)
    (hconv : ∀ j : ℕ, j ≤ 2 →
      ∀ w₁ ∈ AxisContinuum.compactStates Q.fields, ∀ w₂ ∈ AxisContinuum.compactStates Q.fields,
        Tendsto (fun i => Probe.read₂ (B₀ w₁ i) (B₀ w₂ i) j)
          atTop (𝓝 (inner ℂ w₁ (Q.sector.T (s + (j : ℝ) * (2 * τ)) w₂)))) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  from_word_schwinger_boxes Q C hs hτ hdur B₀ hconv

end TorusAudit

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ι : Type*}
    (S : A → Sector H) (x : ι → A → H)
    (hmeas : ∀ i, ∀ u : ℝ, 0 ≤ u →
      AEStronglyMeasurable (fun a => SelfRotor.diag (S a) (x i a) u) μ)
    (hbound : ∀ i, Integrable (fun a => ‖x i a‖ ^ 2) μ)
    (hvac_cont : ∀ i, Continuous (fun a => inner ℂ (S a).Ω (x i a)))
    (hvac_int : ∀ i, Integrable (fun a => inner ℂ (S a).Ω (x i a)) μ)
    (hcluster : ∀ i, Tendsto (fun u : ℝ => ∫ a, SelfRotor.diag (S a) (x i a) u ∂μ) atTop
      (𝓝 (‖∫ a, inner ℂ (S a).Ω (x i a) ∂μ‖ ^ 2)))
    (hsep : ∀ a b : A, (∀ i, inner ℂ (S a).Ω (x i a) = inner ℂ (S b).Ω (x i b)) → a = b) :
    ∀ a b : A, a = b :=
  clustering_unique_phase_selection S x hmeas hbound hvac_cont hvac_int hcluster hsep

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (good : (Final.thermalSteps D Z).Nonempty)
    (hlink : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      ∃ s : ℝ, 0 ≤ s ∧ ∃ᶠ n : ℕ in atTop,
        Periods.Linked
          (Periods.loss Q.sector y h (s + (n : ℝ) * h))
          (Periods.loss Q.sector y h (s + ((n + 1 : ℕ) : ℝ) * h))) :
    0 < sInf (Final.thermalSteps D Z) ∧
      ∃ m : ℝ, Final.AtMass Q m ∧
        Real.log (125 / 98) / sInf (Final.thermalSteps D Z) ≤ m :=
  thermal_floor_of_unique_vacuum Q hd good hlink

example (K : ℕ) {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 < Δ) :
    (massiveOSModel K m hm).ham.HasSpecGap Δ ↔ Δ ≤ m :=
  massiveOSModel_specGap_iff K hm hΔ

example (K : ℕ) {m : ℝ} (hm : 0 < m) :
    0 < m ∧
    (∀ x : ModelSpace K, (massiveOSModel K m hm).toSector.law x {p | 0 < p 0 ∧ p 0 < m} = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : ModelSpace K,
      0 < (massiveOSModel K m hm).toSector.law x {p | m ≤ p 0 ∧ p 0 < m + ε}) :=
  massiveOSModel_sharp_mass K hm

example {m : ℝ} (hm : 0 < m) :
    (∀ y : ModelSpace 0,
      Periods.Selected (massiveOSModel 0 m hm).toSector
        (Measure.dirac ()) () ((massiveOSModel 0 m hm).toSector.center y) (24 / m)) ∧
    (massiveOSModel 0 m hm).toSector.OpenGap (Real.log (125 / 98) / (24 / m)) ∧
    Real.log (125 / 98) / (24 / m) ≤ m :=
  massiveOSModel_unique_vacuum_periodic_nonvacuous hm

section SU2Audit

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelSU2Audit : MeasurableSpace su2Gauge.G := borel su2Gauge.G
local instance borelSpaceSU2Audit : BorelSpace su2Gauge.G := ⟨rfl⟩

example : Nonempty (Torus.Cubes (Torus.haar su2Gauge.G) 0 0) :=
  ⟨su2StrongCouplingCubes⟩

end SU2Audit
