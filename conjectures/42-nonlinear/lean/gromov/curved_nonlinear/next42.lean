module

public import gromov.curved_nonlinear.next42.statement
public import gromov.curved_nonlinear.next42.loss4_boundary
public import gromov.curved_nonlinear.next42.reorder_persistent
public import gromov.curved_nonlinear.next42.hidden4_cert
public import gromov.curved_nonlinear.next42.case_16_139

@[expose] public section

/-! # `Gromov.CurvedNonlinear.Next42`: Pushing Gromov Item 42 Past Present Dimension Ranges

Entry point aggregating all new unconditional results for Gromov Item 42:
1. **`Loss4Boundary`**:
   - Symbol kernel dimension recalculation (`cost_forces_nullity_le_two`, `loss4_nullity_eq_two`);
   - Explicit verification that failure at `12 → 80` or anywhere on the loss-four boundary implies
     `Coisotropic.Persistent` via `MovingTenFiftySix.persistent_only_loss4`;
   - Unconditional `¬Persistent`, `Dilation.Lift`, `Gromov.Curved.Case42`, and `NonlinearCase42`
     at `12 → 80`, across the entire loss-four boundary `n = 2r + 8, q = slots n + r (r ≥ 1)`,
     and throughout `InLoss4Region` (`10 ≤ n, slots n < q, n ≤ 2(q - slots n) + 8`).
2. **`ReorderPersistent`**:
   - Independent pure third-order `Reorder` persistence exclusion (`¬Persistent`) and
     flat-multiplier lifting (`Dilation.Lift`) on `InReorder4r4Region` (`n ≤ 4r + 4, n < 3(r + 3),
     r ≥ 2`), covering `12 → 80`, `16 → 139`, and `20 → 214`.
3. **`Hidden4Cert` & `SixteenOneThirtyNine`**:
   - Kernel-verified depth-4 packed-state certificate (`hidden4_B1b_Cs5_zero`) and double
     valuation specialization (`contradiction_of_algIndep_and_steer5`);
   - Unconditional `Gromov.Curved.Case42` and `NonlinearCase42` across `InReorder4r4Loss6Region`,
     in particular closing `16 → 139` (beyond both `Reorder.range42` and the loss-four boundary).
4. **`reduced42_next`**:
   - Updated reduction of `Gromov.Curved.Conjecture42` to `Remaining42Condition` (explicitly
     keeping `11 → 67`, where the moving estimate misses by one, inside the unresolved frontier).
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear

namespace Gromov.CurvedNonlinear.Next42

/-- Updated reduction of `Gromov.Curved.Conjecture42` to `Remaining42Condition`, combining
`Reorder.range42`, `case42_loss4`, and `case42_4r4_loss6`. Notice `11 → 67` remains strictly
inside `Remaining42Condition`. -/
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
