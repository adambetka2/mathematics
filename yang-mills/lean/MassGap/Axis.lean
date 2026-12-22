module

public import MassGap.Axis.Periodic
public import MassGap.Axis.Window
public import MassGap.Quantum.OSReconstruction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MassGap.Axis.Ultraviolet
public import MassGap.Axis.Walls
public import MassGap.Axis.Row

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Axis
universe v

namespace Family


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}

end Family
end YMMassGap.Axis
