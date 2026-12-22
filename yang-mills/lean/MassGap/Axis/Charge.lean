module

public import MassGap.Descent.Channel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Descent.Channel

variable {A : Type*} [NormedRing A] [StarRing A] [NormedSpace ℝ A]
  {N : ℕ} (U : Channel A N) {B M : ℝ}

def charge (j : ℕ) := (U.smear j).Q U.d


end YMMassGap.Descent.Channel
