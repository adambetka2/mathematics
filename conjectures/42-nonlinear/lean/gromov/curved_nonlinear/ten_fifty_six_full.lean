module

public import gromov.curved_nonlinear.cases_result
public import gromov.curved_nonlinear.persist_10_56
public import gromov.curved_nonlinear.moving_ten_fifty_six

@[expose] public section

/-! # Unconditional Full Proof of Gromov Item 42 at `10 → 56`

Combines the unconditional persistent-component exclusion
(`PersistentTenFiftySix.no_persistent_ten_fifty_six : ¬Coisotropic.Persistent 10 56`)
and the unconditional moving-prime exclusion
(`MovingTenFiftySix.ten_fifty_six_persistent_only : ¬Case42 10 56 → Coisotropic.Persistent 10 56`)
to establish unconditionally:
- `ten_fifty_six : Gromov.Curved.Case42 10 56`
- `curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56`
- `curved_nonlinear_ten_fifty_six_compact`
- `dilation_lift_ten_fifty_six : Gromov.Curved.Conormal.Dilation.Lift 10 56`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets

namespace Gromov.CurvedNonlinear

/-- **Unconditional Gromov Item 42 at `10 → 56`**:
For every pair of smooth manifolds `(M¹⁰, N⁵⁶)` and every smooth pseudo-Riemannian metric `h`
of arbitrary signature on `N⁵⁶`, there is a `Generic` open dense set of smooth maps `M¹⁰ → N⁵⁶`
whose linearized isometric-immersion operator is invertible. -/
theorem ten_fifty_six : Gromov.Curved.Case42 10 56 := by
  by_contra h
  exact PersistentTenFiftySix.no_persistent_ten_fifty_six
    (MovingTenFiftySix.ten_fifty_six_persistent_only h)

/-- **Unconditional Nonlinear Local Openness and Parametric Lifting at `10 → 56`**:
Upgrades `ten_fifty_six` to smooth local openness (`CurvedLocallyOpen`) and parametric short
homotopy lifting (`CurvedLifts`) for every arbitrary-signature smooth pseudo-metric on `(N⁵⁶, h)`. -/
theorem curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56 :=
  case42_nonlinear ten_fifty_six

/-- **Compact-Source Nonlinear Local Openness and Parametric Lifting at `10 → 56`**,
preserving the original `Generic ∧ Inverts` class `U₀`. -/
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

/-- **Unconditional Flat-Multiplier Lift at `10 → 56`**: `Dilation.Lift 10 56`. -/
theorem dilation_lift_ten_fifty_six : Gromov.Curved.Conormal.Dilation.Lift 10 56 :=
  PersistentTenFiftySix.dilation_lift_ten_fifty_six

end Gromov.CurvedNonlinear
end
