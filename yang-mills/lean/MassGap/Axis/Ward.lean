module

public import MassGap.Axis.Charge
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {N : ℕ} (U : Descent.Channel (H →L[ℝ] H) N)

def Low (x : H) : Prop := ∀ j, U.cut.P j x = x

variable {U} {B M : ℝ} {Ω : H} {p h : H →L[ℝ] H}

end YMMassGap.Axis
