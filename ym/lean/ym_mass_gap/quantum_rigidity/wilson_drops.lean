import ym_mass_gap.quantum_rigidity.wilson_order
import ym_mass_gap.quantum_rigidity.detector_coupling

/-!
# Weighted drops for actual finite Wilson marks

The filter may be the iterated refinement filter. Half-length, coupling,
marks and continuous pin weights can vary across the boxes. Only eventual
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
namespace YMMassGap.WilsonOrder

theorem drops {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : ι → Action G) (t : ι → ℕ)
    [∀ i, NeZero (t i)] (F : ℕ → ∀ i, MarkPair G (t i))
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (loc : ∀ n, ∀ᶠ i in l, ∀ b, Local (t i) (F n i b))
    (lim : ∀ n, Tendsto (fun i => YMMassGap.WilsonDetector.reading ν (A i) (F n i)) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (fun i => mixed ν (A i) 1 (F n i) (F (n+2) i)) l (𝓝 (D (n+1))))
    (win : ∀ n, ∃ᶠ i in l, ∃ W : C(Pins G (t i),ℝ),
      (∀ y, W y ∈ Set.Icc (0:ℝ) 1) ∧
      p n * YMMassGap.WilsonDetector.reading ν (A i) (F n i) ≤ mixed ν (A i) W (F n i) (F n i) ∧
      mixed ν (A i) W (F n i) (F (n+2) i) ≤ Real.exp (-γ) * mixed ν (A i) W (F n i) (F n i))
    (many : Abundant p) :
    ∃ᶠ k in atTop, Real.exp γ * D (k+1) ≤ D k := by
  refine weighted_drops pos dec _ _ lim cross ?_ ?_ many
  · intro n
    filter_upwards [loc n,loc (n+2)] with i hi hj
    have cap : ∀ y, (1 : C(Pins G (t i),ℝ)) y ∈ Set.Icc (0:ℝ) 1 :=
      fun _ => ⟨zero_le_one,le_rfl⟩
    have e := (order ν (A i) 1 cap hi hj (ratio D n)).1
    rw [diagonal,diagonal] at e
    exact e
  · intro n
    apply ((win n).and_eventually ((loc n).and (loc (n+2)))).mono
    rintro i ⟨⟨W,cap,mass,h⟩,hi,hj⟩
    exact ⟨_,_,mixed ν (A i) W (F (n+2) i) (F (n+2) i),mass,h,order ν (A i) W cap hi hj⟩

end YMMassGap.WilsonOrder
