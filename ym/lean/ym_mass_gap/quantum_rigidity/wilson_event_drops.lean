import ym_mass_gap.quantum_rigidity.wilson_contraction
import ym_mass_gap.quantum_rigidity.detector_coupling

/-!
# Weighted drops for actual finite Wilson marks

The filter may be the iterated refinement filter. Half-length, coupling,
marks and measurable pin weights can vary across the boxes. Only eventual
locality at each fixed separation is required. The mixed reading has
its own limiting hypothesis. The two success inequalities remain inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Filter
open scoped Topology
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift.Cycle YMMassGap.WilsonPins YMMassGap.WilsonDetector
open YMMassGap.DetectorCoupling
namespace YMMassGap.WilsonMeasurable

theorem drops {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : ι → Action G) (t : ι → ℕ)
    [∀ i, NeZero (t i)] (F : ℕ → ∀ i, MarkPair G (t i))
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (loc : ∀ n, ∀ᶠ i in l, ∀ b, Local (t i) (F n i b))
    (lim : ∀ n, Tendsto (fun i => YMMassGap.WilsonDetector.reading ν (A i) (F n i)) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (fun i => mixed ν (A i) 1 (F n i) (F (n+2) i)) l (𝓝 (D (n+1))))
    (win : ∀ n, ∃ᶠ i in l, ∃ W : Gate G (t i),
      p n * YMMassGap.WilsonDetector.reading ν (A i) (F n i) ≤ mixed ν (A i) W (F n i) (F n i) ∧
      mixed ν (A i) W (F n i) (F (n+2) i) ≤ Real.exp (-γ) * mixed ν (A i) W (F n i) (F n i))
    (many : Abundant p) :
    ∃ᶠ k in atTop, Real.exp γ * D (k+1) ≤ D k := by
  refine weighted_drops pos dec _ _ lim cross ?_ ?_ many
  · intro n
    filter_upwards [loc n,loc (n+2)] with i hi hj
    have e := (order ν (A i) 1 hi hj (ratio D n)).1
    rw [diagonal,diagonal] at e
    exact e
  · intro n
    apply ((win n).and_eventually ((loc n).and (loc (n+2)))).mono
    rintro i ⟨⟨W,mass,h⟩,hi,hj⟩
    exact ⟨_,_,mixed ν (A i) W (F (n+2) i) (F (n+2) i),mass,h,order ν (A i) W hi hj⟩

/-- For the pointwise contraction event only its share of signal remains
to be proved, in addition to the assumptions on the limiting readings. -/
theorem event_drops {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : ι → Action G) (t : ι → ℕ)
    [∀ i, NeZero (t i)] (F : ℕ → ∀ i, MarkPair G (t i))
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (loc : ∀ n, ∀ᶠ i in l, ∀ b, Local (t i) (F n i b))
    (lim : ∀ n, Tendsto (fun i => YMMassGap.WilsonDetector.reading ν (A i) (F n i)) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (fun i => mixed ν (A i) 1 (F n i) (F (n+2) i)) l (𝓝 (D (n+1))))
    (mass : ∀ n, ∃ᶠ i in l,
      p n * YMMassGap.WilsonDetector.reading ν (A i) (F n i) ≤
        ∫ y in success ν (A i) (Real.exp (-γ)) (F n i) (F (n+2) i),
          density ν (A i) y * ‖prediction ν (A i) (F n i) y‖^2 ∂base ν (t i))
    (many : Abundant p) :
    ∃ᶠ k in atTop, Real.exp γ * D (k+1) ≤ D k := by
  refine drops ν A t F pos dec loc lim cross ?_ many
  intro n
  apply ((mass n).and_eventually ((loc n).and (loc (n+2)))).mono
  rintro i ⟨b,hi,hj⟩
  refine ⟨cut ν (A i) (Real.exp (-γ)) (F n i) (F (n+2) i),?_,
    comparison ν (A i) (Real.exp_pos _) hi hj⟩
  rw [signal ν (A i) _ hi]
  exact b

end YMMassGap.WilsonMeasurable
