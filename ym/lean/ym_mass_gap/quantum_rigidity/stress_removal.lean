module

public import ym_mass_gap.quantum_rigidity.stress_wilson
public import ym_mass_gap.quantum_rigidity.stress_replacement
public import ym_mass_gap.quantum_rigidity.stress_saturation

/-!
The trace route of stress-innovation.md §4. Replacement k can use different
slice spaces, kernels, supports and endpoint averages on every box. The
log trace L is common to all k, as is the physical period R. The Wilson
case uses slab gluing directly. Both cases require the identification
of the projection cost with the endpoint average.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Topology ComplexInnerProductSpace
namespace YMMassGap.StressRemoval
open Gromov.Quantum.ThermalScale Torus
open StressKernel StressReplacement StressInnovation

/-- Finite data needed to invoke the estimate for a single bounded replacement. -/
inductive Box (b ratio L cost : ℝ) : Prop
  | of_kernel {X : Type} [TopologicalSpace X] [CompactSpace X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X} [IsProbabilityMeasure μ] (A : Bridge μ)
      (u : X → X → ℂ) (meas : Measurable (Function.uncurry u))
      (bound : ∀ x z, ‖u x z‖ ≤ b)
      {ι : Type} (lam : ι → ℝ) (spec : ∀ i, lam i ∈ Set.Icc (0:ℝ) 1)
      (T s : ℕ) (hT : 0 < T) (hs : 2*s ≤ T) (ZT : ℝ) (ht : 0 < ZT)
      (short : HasSum (fun i => lam i ^ (2*T-2*s)) A.short)
      (full : HasSum (fun i => lam i ^ (2*T)) A.Z)
      (half : HasSum (fun i => lam i ^ T) ZT)
      (support : ratio = (s:ℝ)/T) (trace : L = log (ZT/A.Z))
      (identify : cost = A.loss u)
  | of_wilson {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
      [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
      {V : Type} [Fintype V] (d : Fin 3 → V → V)
      (u : Slice G V → Slice G V → ℂ) (meas : Measurable (Function.uncurry u))
      (bound : ∀ x z, ‖u x z‖ ≤ b)
      (T s : ℕ) (p : 0 < s) (hs : 2*s ≤ T)
      (support : ratio = (s:ℝ)/T) (trace : L = (StressTransfer.wilson ν A d).pressure T)
      (identify : cost = StressTransfer.cost (links ν (V × Fin 3)) (slab A ν d) s T u)

theorem estimate {b ratio L cost : ℝ} (data : Box b ratio L cost) :
    0 ≤ L ∧ cost ≤ 4*b^2*ratio*L := by
  cases data with
  | of_kernel A u meas bound lam spec T s hT hs ZT ht short full half support trace identify =>
    rw [support, trace, identify]
    have le : A.Z ≤ ZT := hasSum_le (fun i =>
      pow_le_pow_of_le_one (spec i).1 (spec i).2 (by omega : T ≤ 2*T)) full half
    exact ⟨log_nonneg ((one_le_div A.Z_pos).mpr le),
      A.trace_bound meas bound (fun i => (spec i).1) hT hs ht short full half⟩
  | of_wilson ν A d u meas bound T s p hs support trace identify =>
    rw [support, trace, identify]
    exact ⟨(StressTransfer.wilson ν A d).pressure_nonneg (by omega),
      StressTransfer.far_pin ν A d p hs meas bound⟩

abbrev Index := ℕ × ℕ
variable {E : Index → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (P : ∀ i, Submodule ℂ (E i)) [∀ i, (P i).HasOrthogonalProjection]
    (F : ∀ i, E i) (U : ℕ → ∀ i, E i) {R L : Index → ℝ}

def Models (R L : Index → ℝ) : Prop :=
  ∀ k, ∃ (b C : ℝ) (ratio : Index → ℝ), ∀ᶠ i in ordered,
    ratio i ≤ C / R i ∧ Box b (ratio i) (L i) (‖U k i - (P i).starProjection (U k i)‖^2)

theorem removal (trace : Tendsto (fun i => L i / R i) ordered (𝓝 0))
    (approx : Tendsto (fun k => error (fun i => ‖F i - U k i‖)) atTop (𝓝 0))
    (data : Models P U R L) :
    Tendsto (fun i => ‖F i - (P i).starProjection (F i)‖) ordered (𝓝 0) := by
  apply remove_far_pin P F U trace approx
  intro k
  obtain ⟨b,C,r,h⟩ := data k
  refine ⟨b,C,r,?_⟩
  filter_upwards [h] with i hi
  exact ⟨(estimate hi.2).1,hi.1,(estimate hi.2).2⟩

theorem saturation (trace : Tendsto (fun i => L i / R i) ordered (𝓝 0))
    (approx : Tendsto (fun k => error (fun i => ‖F i - U k i‖)) atTop (𝓝 0))
    (data : Models P U R L)
    (S : ∀ i, Submodule ℂ (E i)) [∀ i, (S i).HasOrthogonalProjection]
    (θ : ∀ i, E i →ₗᵢ[ℂ] E i) (K : ∀ i, E i) {D D₂ D₄ : ℝ}
    (hF : Tendsto (fun i => ‖F i‖^2) ordered (𝓝 D))
    (hK : Tendsto (fun i => ‖K i‖^2) ordered (𝓝 D₄))
    (pair : Tendsto (fun i => (⟪K i,F i⟫).re) ordered (𝓝 D₂))
    (pins : ∀ᶠ i in ordered, let f := (P i).starProjection (F i)
      f ∈ S i ∧ θ i f ∈ S i ∧ (⟪F i,θ i f⟫).re = (⟪K i,f⟫).re) :
    Tendsto (fun i => ‖difference (S i) (θ i) (F i)‖^2 / 2) ordered (𝓝 (D-D₂)) :=
  StressSaturation.saturation S θ hF hK (removal P F U trace approx data) pair pins

/-- Equation (8) with separate bounded replacements for the two readings.
Translation and the tower law identify their projections at the earlier pin. -/
theorem variance (trace : Tendsto (fun i => L i / R i) ordered (𝓝 0))
    (approx : Tendsto (fun k => error (fun i => ‖F i - U k i‖)) atTop (𝓝 0))
    (data : Models P U R L)
    (Q : ∀ i, Submodule ℂ (E i)) [∀ i, (Q i).HasOrthogonalProjection]
    (H : ∀ i, E i) (V : ℕ → ∀ i, E i)
    (other : Tendsto (fun k => error (fun i => ‖H i - V k i‖)) atTop (𝓝 0))
    (later : Models Q V R L)
    (tower : ∀ᶠ i in ordered, (Q i).starProjection (H i) = (Q i).starProjection (F i))
    {D D₂ : ℝ} (hF : Tendsto (fun i => ‖F i‖^2) ordered (𝓝 D))
    (hH : Tendsto (fun i => ‖H i‖^2) ordered (𝓝 D₂)) :
    Tendsto (fun i => let f := (P i).starProjection (F i)
                      ‖f - (Q i).starProjection f‖^2) ordered (𝓝 (D-D₂)) := by
  apply StressSaturation.variance_limit Q hF hH (removal P F U trace approx data)
  apply (removal Q H V trace other later).congr'
  filter_upwards [tower] with i hi
  rw [hi]

end YMMassGap.StressRemoval
