module

public import gromov.curved.uniform_solver
public import gromov.curved.surface_manifold

@[expose] public section

/-! Item 42 in the range q ≥ n(n+1)/2 + n − 1. In particular this covers 3 into 8 for arbitrary smooth metrics. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}


namespace Conormal
open Ambient

theorem of_tests (hq : 0 < q) (h : FiniteTests n q) : Case42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h' hh
  exact Atlas.local_to_global ((certificate h).solver hq) M N hh

theorem manifold (hn : 2 ≤ n) (hq : n + slots n ≤ q+1) : Case42 n q :=
  of_tests (by omega) (Ambient.finite hn hq)

theorem three_eight : Case42 3 8 :=
  manifold (by decide) (by decide)

theorem four_thirteen : Case42 4 13 :=
  manifold (by decide) (by decide)

theorem remaining_iff : Conjecture42 ↔
    ∀ n q, 3 ≤ n → slots n < q → q+1 < slots n + n → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,?_⟩
  intro h n q hn hq
  by_cases hs : n ≤ 2
  · exact proved_range hn hq (.inl hs)
  by_cases hr : n + slots n ≤ q+1
  · exact manifold (by omega) hr
  exact h n q (by omega) hq (by omega)

theorem sufficient (h : ∀ n q, 3 ≤ n → slots n < q → q+1 < slots n + n →
    ∀ P : Ideal (Pol n q), P.IsPrime → I n q ≤ P → Tests P) : Conjecture42 :=
  remaining_iff.mpr fun n q hn hq hr => of_tests (by omega) (finite_of (h n q hn hq hr))

end Conormal

end Gromov.Curved
end
