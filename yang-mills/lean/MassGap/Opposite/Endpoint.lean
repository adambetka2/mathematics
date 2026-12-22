module

public import MassGap.Opposite.Criterion
public import MassGap.Final.Boxes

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

end YMMassGap.Final
