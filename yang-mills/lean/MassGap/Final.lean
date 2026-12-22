module

public import MassGap.Shared.Target
public import MassGap.Vacuum
public import MassGap.Thermal
public import MassGap.Final.Windows
public import MassGap.Final.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology YMMassGap.ContinuumTarget
namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) {δ : ℝ}

end YMMassGap.Final
