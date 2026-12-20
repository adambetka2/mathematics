module

public import gromov.flat

@[expose] public section

/-! The exact threshold with the same manifold-level definitions on both sides.
For necessity one may test the assertion on Euclidean space alone. -/

set_option autoImplicit false

open scoped ContDiff Manifold

namespace Gromov.Targets

def GenericInversionAndOpenness (n q : ℕ) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M],
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U ∧ LocallyOpen n U

theorem sharp_joint {n q : ℕ} (hn : 0 < n) :
    GenericInversionAndOpenness n q ↔ n * (n+1) / 2 < q := by
  constructor
  · intro h
    obtain ⟨_,hU,hi,_⟩ := h (R n)
    exact Compare.necessary hn hU hi
  · exact fun hq => joint n q hn hq

theorem sharp_joint_four (q : ℕ) :
    GenericInversionAndOpenness 4 q ↔ 11 ≤ q :=
  sharp_joint (by decide)

end Gromov.Targets
