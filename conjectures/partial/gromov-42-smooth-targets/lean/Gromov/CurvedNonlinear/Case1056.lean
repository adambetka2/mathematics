module

public import Gromov.CurvedNonlinear.CasesResult
public import Gromov.CurvedNonlinear.Persist1056
public import Gromov.CurvedNonlinear.MovingCase1056

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets

namespace Gromov.CurvedNonlinear

theorem ten_fifty_six : Gromov.Curved.Case42 10 56 := by
  by_contra h
  exact PersistentTenFiftySix.no_persistent_ten_fifty_six
    (MovingTenFiftySix.ten_fifty_six_persistent_only h)

theorem curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56 :=
  case42_nonlinear ten_fifty_six

theorem curved_nonlinear_ten_fifty_six_compact
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 10) M] [ChartedSpace (R 56) N]
    [IsManifold 𝓘(ℝ, R 10) ∞ M] [IsManifold 𝓘(ℝ, R 56) ∞ N]
    {h : Tensors 56 N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic 10 56 U₀ ∧ Curved.Inverts 10 h U₀ ∧
      CurvedLocallyOpen 10 56 h U₀ ∧ CurvedLifts 10 56 h U₀ :=
  case42_nonlinear_compact ten_fifty_six M N hh

theorem dilation_lift_ten_fifty_six : Gromov.Curved.Conormal.Dilation.Lift 10 56 :=
  PersistentTenFiftySix.dilation_lift_ten_fifty_six

end Gromov.CurvedNonlinear
end
