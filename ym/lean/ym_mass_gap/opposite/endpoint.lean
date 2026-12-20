module

public import ym_mass_gap.opposite.criterion
public import ym_mass_gap.final.boxes

/-! The local continuum target, conditional on the diagonal estimate and
the two actual correlation limits for this sequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.ContinuumTarget

namespace YMMassGap.Opposite
open Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- A raw sequence has no assumed partition function inequalities. -/
structure Sequence (G : Type) [Group G] [TopologicalSpace G] where
  A : ℕ → Action G
  t : ℕ → ℕ
  n : ℕ → ℕ
  a : ℕ → ℝ
  ha : ∀ i, 0 < a i
  ht : ∀ i, 3 ≤ t i
  hn : ∀ i, 3*t i ≤ n i

def Sequence.cutoff (C : Sequence G) (h : ∀ i, Pass (C.A i) ν (C.t i)) (i : ℕ) :
    Cutoff ν where
  A := C.A i
  t := C.t i
  n := C.n i
  a := C.a i
  ha := C.ha i
  ht := C.ht i
  hn := C.hn i
  test := test_of_pass (C.ht i) (h i)

end YMMassGap.Opposite

namespace YMMassGap.Final
open Opposite
attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelOpp (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceOpp (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem from_opposite {g : Gauge} {R : Reference g} (Q : Theory R)
    (C : Opposite.Sequence g.G)
    (diag : ∀ i, Pass (C.A i) (Torus.haar g.G) (C.t i)) {s τ : ℝ}
    (matchData : Torus.Match Q.sector (tests Q) (C.cutoff diag) s τ) :
    ∃ m : ℝ, AtMass Q m ∧ log (125/98) / τ ≤ m :=
  from_boxes Q matchData

theorem problem_of_opposite (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ (Q : Theory (tables g)) (C : Opposite.Sequence g.G)
        (diag : ∀ i, Pass (C.A i) (Torus.haar g.G) (C.t i)) (s τ : ℝ),
        Nonempty (Torus.Match Q.sector (tests Q) (C.cutoff diag) s τ)) :
    Problem tables := by
  apply problem_of_boxes tables present
  intro g
  obtain ⟨Q,C,d,s,τ,m⟩ := build g
  exact ⟨Q,C.cutoff d,s,τ,m⟩

end YMMassGap.Final
