module

public import gromov.curved_nonlinear.statement
public import gromov.curved_nonlinear.taylor
public import gromov.curved_nonlinear.sharp_clock
public import gromov.curved_nonlinear.curved_machine
public import gromov.curved_nonlinear.quantitative
public import gromov.curved_nonlinear.curved_open
public import gromov.curved_nonlinear.curved_lifting
public import gromov.curved_nonlinear.cases_result
public import gromov.curved_nonlinear.syzygy_flat
public import gromov.curved_nonlinear.ten_fifty_six
public import gromov.curved_nonlinear.persist_10_56
public import gromov.curved_nonlinear.moving_m1
public import gromov.curved_nonlinear.moving_m2_cert
public import gromov.curved_nonlinear.moving_m2_r3
public import gromov.curved_nonlinear.moving_m2
public import gromov.curved_nonlinear.moving_ten_fifty_six
public import gromov.curved_nonlinear.ten_fifty_six_full
public import gromov.curved_nonlinear.frontier.reorder_4r4
public import gromov.curved_nonlinear.frontier.loss5_saving
public import gromov.curved_nonlinear.frontier.nullity_two_r2
public import gromov.curved_nonlinear.frontier.noetherian_gabber
public import gromov.curved_nonlinear.frontier.eleven_ambient_ne_bot

@[expose] public section

/-! # Curved Nonlinear Local Openness, Quantitative Inversion, and Full `10 → 56` Proof

Umbrella entry point for `42-curved-nonlinear`:
1. `Statement`: definitions of `CurvedLocallyOpen`, `CurvedLifts`, `curvedRemainder`,
   `sharpLoss`, `poleOrder`, `systemPole`, and `DenomMargin`.
2. `Taylor`: smooth second-order curved Taylor remainder bound
   `‖Φ_h(X + Y) - Φ_h(X) - L_X Y‖_k ≤ C ‖Y‖_{k+1}²` for arbitrary-signature smooth metrics.
3. `SharpClock` & `CurvedMachine`: sharpened Nash-Moser smoothing clock (`sharpLoss k m < Nash.loss m`
   when `k + 1 ≤ m`) and curved compact-support localized nonlinear Nash-Moser solver.
4. `Quantitative`: explicit polynomial-in-`1/|b(j^L X)|` operator-norm, correction-cost,
   safe-jet-radius, and attainable metric-neighborhood radius estimates.
5. `CurvedOpen`, `CurvedLifting`, & `Cases`: global smooth local openness (`CurvedLocallyOpen`) and
   parametric short homotopy lifting (`CurvedLifts`) across all proved Gromov 42 cases
   (`n ≤ 9`, `Reorder.range42`, `FreeMap`, and all `FiniteAlgebra`/`FiniteMetric`/periodic metrics
   in every dimension `q > slots n`).
6. `SyzygyFlat`: exact simplex expansion, general Cramer flattening-preservation theorem,
   symbolic universal flat-surviving syzygy for all `n ≥ 1, q ≥ slots n + n`, kernel-verified
   first non-free `q = slots n + 1` surviving syzygy at `2 → 4`, and explicit cubic flat-adjoint
   injectivity `ker(K_m) = 0`.
7. `TenFiftySix`, `PersistentTenFiftySix`, `MovingM1`, `MovingM2Cert`, `MovingM2R3`, `MovingM2`,
   `MovingTenFiftySix`, & `TenFiftySixFull`: full unconditional proof of Gromov Item 42 at `10 → 56`
   (`ten_fifty_six : Gromov.Curved.Case42 10 56`), its curved nonlinear openness and lifting upgrade
   (`curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56`,
   `curved_nonlinear_ten_fifty_six_compact`), and the unconditional flat-multiplier lift
   (`dilation_lift_ten_fifty_six : Dilation.Lift 10 56`). -/
