module

public import MassGap.AxisContinuum.Invariant
public import MassGap.Axis.Periodic
public import MassGap.Axis.Mean
public import MassGap.Axis.Ultraviolet
public import MassGap.ContinuumTarget.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {g : Gauge} {R : Reference g} {Q : Theory R}

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}

end Family
end YMMassGap.AxisContinuum
