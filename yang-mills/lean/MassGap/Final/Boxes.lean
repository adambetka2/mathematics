module

public import MassGap.Shared.Target
public import MassGap.AxisContinuum.Density
public import MassGap.Torus

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Final

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

abbrev tests {g : Gauge} {R : Reference g} (Q : Theory R) : Set Q.H :=
  (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H)

end YMMassGap.Final
