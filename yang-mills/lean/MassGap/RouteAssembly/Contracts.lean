module

public import MassGap.Final
public import MassGap.ContinuumTarget.Foundations

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.MasterAssembly

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem gauge_nonempty : Nonempty Gauge := ⟨ContinuumTarget.su2Gauge⟩

theorem unique_atMass_of_exists {g : Gauge} {R : Reference g} (Q : Theory R)
    (h : ∃ m : ℝ, Final.AtMass Q m) : ∃! m : ℝ, Final.AtMass Q m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm, fun _ hm' => ((Final.sharp_iff Q).mp hm').2.unique ((Final.sharp_iff Q).mp hm).2⟩

end YMMassGap.MasterAssembly
