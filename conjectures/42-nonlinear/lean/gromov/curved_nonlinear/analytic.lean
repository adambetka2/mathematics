module

public import gromov.curved.analytic
public import gromov.curved_nonlinear.curved_lifting

@[expose] public section

/-! Openness and short parametric lifting for compact locally analytic
targets, using the same simultaneous inverse on a generic family. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets Gromov.Curved.Conormal.Analytic

namespace Gromov.CurvedNonlinear

variable {n q : ℕ} {M N : Type} [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N}

theorem analytic_target (hn : 0 < n) (hq : slots n < q)
    (hh : Curved.PseudoMetric h) (ha : LocallyAnalytic h) :
    ∃ U : Set (M → N), Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U₀,hG,hI⟩ := compact_target hn hq M hh ha
  obtain ⟨U,_,hs⟩ := curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U,hs⟩

end Gromov.CurvedNonlinear
