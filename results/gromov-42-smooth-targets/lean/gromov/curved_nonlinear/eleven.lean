module

public import gromov.curved_nonlinear.eleven.statement
public import gromov.curved_nonlinear.eleven.prescribe5
public import gromov.curved_nonlinear.eleven.moving_m1
public import gromov.curved_nonlinear.eleven.hidden21_l
public import gromov.curved_nonlinear.eleven.moving_m2_cert
public import gromov.curved_nonlinear.eleven.moving_m2
public import gromov.curved_nonlinear.eleven.persist_block

@[expose] public section

/-! # `Gromov.CurvedNonlinear.Eleven`: Geometric Obstruction & Moving-Branch Closure at `11 → 67`

Entry point aggregating all verified theorems for `11 → 67` (`n = 11, q = 67, slots 11 = 66, r = 1`,
source dimension 11 — explicitly distinct from 4D spacetime) and the full loss-five boundary
`n = 2r + 9, q = slots n + r (r ≥ 1)`, while keeping `Gromov.Curved.Case42 11 67` and
`NonlinearCase42 11 67` completely unchanged:

1. **Exact arithmetic, symbol-kernel dimension, and persistence-vs-moving split (`Prescribe5`)**:
   - `loss4_ineq_fails_11_67`: the `loss = 4` inequality misses by exact `1` (`143 > 142`);
   - `loss5_ineq_holds_11_67`: the `loss = 5` inequality holds (`143 ≤ 143`) and `Coisotropic.cost`
     still forbids 3-dimensional kernels (`11 < 12`);
   - `nullity_eq_two_11_67` & `nullity_eq_two_of_loss5`: every multiple-root pairing still has exact
     kernel nullity `2`;
   - `split_11_67` & `split_of_loss5`: exact split of `¬Case42` into `Coisotropic.Persistent` or a
     non-invariant (moving) prime;
   - `prescribe5`, `Six.lift`, `canMove4_of_board`, and the two-vector `Many.motion` rank lower bound
     `rank_vary_ge_seven_room5` / `rank_vary_comb_ge_five`.
2. **Unconditional moving-branch exclusion across `11 → 67` and `InLoss5Region` (`MovingM1`, `Hidden21L`,
   `MovingM2Cert`, `MovingM2`)**:
   - `no_moving_loss5`: eliminates every varying-ratio prime at `loss = 5, 11 ≤ n`;
   - `Hidden21L`: new 21-dimensional 4-operator stationary system `{D₀, D₁, D₂, L̄}` on
     `(a ⊗ a, a ⊗ g, g ⊗ g)` overcoming the 15-dimensional `Hidden4 ∧ R3Symm` obstruction at `I₃` and `B₄ₐ`;
   - `no_repeated_root_loss5` & `no_stationary_loss5`: eliminates every stationary-ratio prime at `loss = 5`;
   - `no_displacement_loss5`, `no_displacement_11_67`: no moving prime obstructing `Ambient.Tests` exists
     anywhere in `InLoss5Region` (`11 → 67`, `13 → 93`, and `n = 2r + 9, q = slots n + r`);
   - `persistent_only_loss5`, `persistent_only_loss5_boundary`, `eleven_sixty_seven_persistent_only`,
     `eleven_sixty_seven_not_dilation_lift`, `case42_11_67_of_dilation_lift`,
     `nonlinear_case42_11_67_of_dilation_lift`.
3. **Persistence stratification at `loss = 5` & concrete rational obstruction witnesses
   (`PersistenceObstruction`)**:
   - `no_rankLe2_residual5`: codimension-6 `RankLe2` is unconditionally excluded on `ResidualPoint5`;
   - `no_scalarSL2_residual5`: codimension-5 `ScalarSL2Orbit` is unconditionally excluded on
     `ResidualPoint5` via `ScalarSL2Closure` (`ScalarJ0 ∧ Prop(S, adj(Q)ᵀ J₀ adj(Q))`);
   - `compatible_jet_planar4` and `compatible_jet_B4c`: explicit rational compatible jets in the
     codimension-4 strata `Planar4` and `Branch P` (`A = 0, B₄c`) defeating pure third-order
     `SymbolPair + Torsion.Square` recovery;
   - `moving_15dim_obstruction_I3`: explicit rational triple `(I₃, E₀₁, (+E₀₁, I₃))` defeating the
     15-dimensional `Hidden4 ∧ R3Symm` test at symmetric rank 3. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

/-- Summary persistence reduction at `11 → 67`: any failure of original `Case42 11 67` forces
`Coisotropic.Persistent 11 67` (equivalently `¬Dilation.Lift 11 67`), and conversely
`Dilation.Lift 11 67` implies both `Case42 11 67` and `NonlinearCase42 11 67`. -/
theorem eleven_sixty_seven_reduction :
    (¬Gromov.Curved.Case42 11 67 → Gromov.Curved.Conormal.Coisotropic.Persistent 11 67) ∧
    (¬Gromov.Curved.Case42 11 67 → ¬Gromov.Curved.Conormal.Dilation.Lift 11 67) ∧
    (Gromov.Curved.Conormal.Dilation.Lift 11 67 → Gromov.Curved.Case42 11 67) ∧
    (Gromov.Curved.Conormal.Dilation.Lift 11 67 → Gromov.CurvedNonlinear.NonlinearCase42 11 67) :=
  ⟨eleven_sixty_seven_persistent_only,
   eleven_sixty_seven_not_dilation_lift,
   case42_11_67_of_dilation_lift,
   nonlinear_case42_11_67_of_dilation_lift⟩

end Gromov.CurvedNonlinear.Eleven
end
