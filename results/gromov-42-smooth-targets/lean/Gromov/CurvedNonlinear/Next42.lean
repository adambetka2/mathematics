module

public import Gromov.CurvedNonlinear.Next42.Statement
public import Gromov.CurvedNonlinear.Next42.Loss4Boundary
public import Gromov.CurvedNonlinear.Next42.ReorderPersistent
public import Gromov.CurvedNonlinear.Next42.Hidden4Cert
public import Gromov.CurvedNonlinear.Next42.Case16139

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear

namespace Gromov.CurvedNonlinear.Next42

theorem reduced42_next : TargetReduced42Next := by
  refine ⟨fun h n q hrem => h n q (by have := hrem.1; omega) hrem.2.1, fun h => ?_⟩
  intro n q hn hq
  by_cases hre : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
      (n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3))
  · exact Reorder.range42 hn hq hre
  by_cases hl4 : InLoss4Region n q
  · exact case42_loss4 n q hl4
  by_cases hr6 : InReorder4r4Loss6Region n q
  · exact case42_4r4_loss6 n q hr6
  have hn11 : 11 ≤ n := by
    by_contra hlt
    have hn10 : n = 10 := by omega
    apply hl4
    exact ⟨by omega, hq, by omega⟩
  exact h n q ⟨hn11, hq, fun h1 => hre (.inr (.inl h1)), fun h2 => hre (.inr (.inr h2)), hl4, hr6⟩

end Gromov.CurvedNonlinear.Next42
end
