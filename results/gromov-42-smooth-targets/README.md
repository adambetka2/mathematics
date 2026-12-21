# Local openness and short lifting for curved targets

The proof combines the [curved-target inverse](../gromov-42-curved-targets/README.md) with the [local openness argument](../de-leo-smooth-openness/README.md).

The [smooth extensions](../../docs/geometry/nonlinear/next42.md) include $12\to80$ and $16\to139$, and the new [frontier suite](lean/gromov/curved_nonlinear/frontier/audit.lean) unconditionally closes **$20\to214$**, **$19\to194$**, the entire `InReorder4r4Region`, and **every single nullity-two dimension pair** $(n, q)$ with $n < 3(q - s_n + 3)$ except the single isolated point $(11, 67)$ (including $13\to93$, $14\to107$, $17\to156$), proves a complete self-contained **Noetherian Gabber Involutivity Theorem**, proves unconditional `Ambient.I 11 67 ≠ ⊥`, and reduces Conjecture 42 to `Remaining42Frontier`. Our [compact analytic result](lean/gromov/curved_nonlinear/analytic.lean) covers every $n\ge1$ and $q>n(n+1)/2$ under the [atlas hypothesis](../../docs/geometry/curved/analytic.md). Run `./verify.sh next42` and `./verify.sh analytic` from the math directory for these extensions.

## Modules

- [`statement.lean`](lean/gromov/curved_nonlinear/statement.lean): Public definitions for arbitrary-signature smooth curved-target local openness (`CurvedLocallyOpen`), parametric short homotopy lifting (`CurvedLifts`), smooth second-order Taylor remainder (`curvedRemainder`), sharpened derivative loss (`sharpLoss k m`), and denominator-margin / pole-order predicates (`poleOrder`, `systemPole`, `DenomMargin`).
- [`statement_audit.lean`](lean/gromov/curved_nonlinear/statement_audit.lean): Independent validation of all new public definitions against Mathlib (`ContMDiff`, `mfderiv`, `IsOpenMap`, strong Whitney topology, Euclidean recovery, Lorentzian Minkowski pseudo-metric).
- [`taylor.lean`](lean/gromov/curved_nonlinear/taylor.lean): Smooth second-order curved Taylor remainder bound `‖Φ_h(X + Y) - Φ_h(X) - L_X Y‖_k ≤ C ‖Y‖_{k+1}²` for arbitrary-signature smooth target metrics `h`.
- [`sharp_clock.lean`](lean/gromov/curved_nonlinear/sharp_clock.lean): The [proved estimates](lean/gromov/curved_nonlinear/quantitative.lean#L32) give `sharpLoss k m < 29m + 89` for `k + 1 ≤ m` and `3 * sharpLoss k m ≤ 7m + 24k + 105` for `3k + 8 ≤ m`. These are sufficient regularity bounds.
- [`curved_machine.lean`](lean/gromov/curved_nonlinear/curved_machine.lean): Curved compact-support Nash-Moser solver (`curved_localized`) and sharpened flat localized inversion (`flat_localized_sharp`).
- [`quantitative.lean`](lean/gromov/curved_nonlinear/quantitative.lean): Explicit pole-control estimates (`recipe_opNorm_bound`, `linearized_correction_cost`, `safe_jet_radius`, `quantitative_curved_inversion`, `quantitative_plan_inversion`) bounding inverse operator norm, correction cost, and attainable metric-neighborhood radius as explicit polynomials in `1 / |b(j^L X)|` near a singular configuration.
- [`curved_open.lean`](lean/gromov/curved_nonlinear/curved_open.lean): Global curved smooth local openness (`curved_locally_open`) via `Rounds` chart-by-chart patching.
- [`curved_lifting.lean`](lean/gromov/curved_nonlinear/curved_lifting.lean): Parametric curved Nash-Moser iteration and short homotopy lifting (`curved_lifts_localClass`, `curved_open_and_lifts_of_generic_inverts`, `curved_lifts_compact`).
- [`cases_result.lean`](lean/gromov/curved_nonlinear/cases_result.lean): Upgrades all proved Gromov 42 cases to `CurvedLocallyOpen ∧ CurvedLifts` (`n ≤ 9` including `9 → 46`, all `Reorder.range42` ranges, `FreeMap`, and all `FiniteAlgebra` / `FiniteMetric` / periodic metrics in every dimension `q > slots n`, including `10 → 56`).
- [`syzygy_flat.lean`](lean/gromov/curved_nonlinear/syzygy_flat.lean): Flattening-surviving universal adjoint syzygies (`Syzygy.SymbolAt (Dilation.zeroPrime n q)`):
  - General Cramer rank-preservation theorem (`symbolAt_zeroPrime_of_minor`);
  - Symbolic universal flat-surviving syzygy for all `n ≥ 1, q ≥ slots n + n` (`symbolAt_zeroPrime_of_ge_slots_add_n`);
  - Kernel-verified first non-free `q = slots n + 1` surviving syzygy at `2 → 4` (`symbolAt_zeroPrime_two_four`, `flat_lift_two_four`, `no_persistent_two_four`);
  - Explicit homogeneous cubic flat-adjoint injectivity `ker(K_m) = 0` for all `n ≥ 1, m : ℕ` (`cubic_flat_adjoint_injective`).
- [`ten_fifty_six.lean`](lean/gromov/curved_nonlinear/ten_fifty_six.lean): Loss-4 foundation for `10 → 56` (`prescribe4`, `Five`, `Free5`, `Five.joint`, kernel-verified `ℙ¹` `Layer` annihilation `layer_killed_loss4`, and `no_symplectic_isotropic_residual4`).
- [`symbol_pair_equiv.lean`](lean/gromov/curved_nonlinear/symbol_pair_equiv.lean), [`symbol_pair_class.lean`](lean/gromov/curved_nonlinear/symbol_pair_class.lean), [`branch_pcert.lean`](lean/gromov/curved_nonlinear/branch_pcert.lean), & [`persist_10_56.lean`](lean/gromov/curved_nonlinear/persist_10_56.lean): Unconditional persistent-component exclusion (`no_persistent_ten_fifty_six : ¬Coisotropic.Persistent 10 56`) and flat-multiplier lift (`dilation_lift_ten_fifty_six : Dilation.Lift 10 56`).
- [`moving_m1.lean`](lean/gromov/curved_nonlinear/moving_m1.lean): Unconditional varying-ratio exclusion (`no_moving_ten_fifty_six`) at `loss = 4, 10 ≤ n`.
- [`moving_m2_cert.lean`](lean/gromov/curved_nonlinear/moving_m2_cert.lean), [`moving_m2_r3.lean`](lean/gromov/curved_nonlinear/moving_m2_r3.lean), & [`moving_m2.lean`](lean/gromov/curved_nonlinear/moving_m2.lean): Kernel-verified normal-form certificates (`B1b`, `B2b`, `Brk2`, coprime `Blam λ` pair), `GL₃`-covariant `R3Ex` witness symmetry (`B4c`), square-root-only `GL₃` classification, and complete stationary-ratio exclusion (`no_stationary_ten_fifty_six`) at `loss = 4, 10 ≤ n`.
- [`moving_ten_fifty_six.lean`](lean/gromov/curved_nonlinear/moving_ten_fifty_six.lean) & [`ten_fifty_six_full.lean`](lean/gromov/curved_nonlinear/ten_fifty_six_full.lean): Complete moving-prime exclusion (`no_displacement_loss4`, `ten_fifty_six_persistent_only`) and the full unconditional proof of Gromov Item 42 at `10 → 56` (`ten_fifty_six : Gromov.Curved.Case42 10 56`, `curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56`, `curved_nonlinear_ten_fifty_six_compact`, `dilation_lift_ten_fifty_six`).
- [`frontier/reorder_4r4.lean`](lean/gromov/curved_nonlinear/frontier/reorder_4r4.lean): Unconditional closure of `Curved.Case42` and `NonlinearCase42` across the entire `InReorder4r4Region`, including **`19 → 194`** and **`20 → 214`** (with compact manifold form `nonlinear_case42_20_214_compact`).
- [`frontier/nullity_two_r2.lean`](lean/gromov/curved_nonlinear/frontier/nullity_two_r2.lean): Unconditional closure of **every nullity-two dimension pair `(n, q)` with `n < 3 * (q - slots n + 3)` except `(11, 67)`** (`case42_nullity_two_except_11_67`, `nonlinear_case42_nullity_two_except_11_67`), exporting **`13 → 93`**, **`14 → 107`**, and **`17 → 156`**.
- [`frontier/loss5_saving.lean`](lean/gromov/curved_nonlinear/frontier/loss5_saving.lean): Loss-5 rigidity (`no_saving`, `finite_support`, `rigidity`) and Frobenius-symbol obstruction (`no_residual5_of_curl`, `curl_of_linearLayers`) for `11 → 67`.
- [`frontier/noetherian_gabber.lean`](lean/gromov/curved_nonlinear/frontier/noetherian_gabber.lean): Self-contained formalization of the **Noetherian Gabber Involutivity Theorem** (`minimal_prime_involutive`, `cohen_coefficient_field`, `noetherian_gabber`, `noetherian_gabber_radical`).
- [`frontier/eleven_ambient_ne_bot.lean`](lean/gromov/curved_nonlinear/frontier/eleven_ambient_ne_bot.lean) & [`frontier/audit.lean`](lean/gromov/curved_nonlinear/frontier/audit.lean): Unconditional `Ambient.I 11 67 ≠ ⊥` (`ambient_I_ne_bot_11_67`), reduction of `11 → 67` to radical involutivity (`case42_11_67_of_radical_involutive`), and exact global reduction `conjecture42_iff_remaining_frontier` (46 audited theorems, standard axioms only).
- [`audit.lean`](lean/gromov/curved_nonlinear/audit.lean): Axiom audit across all main theorems.

## Verification

Run from `math/`.

```sh
LEAN_NUM_THREADS=2 lake build CurvedNonlinear
LEAN_NUM_THREADS=2 lake env lean --root=results/gromov-42-smooth-targets/lean results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/statement_audit.lean
LEAN_NUM_THREADS=2 lake env lean --root=results/gromov-42-smooth-targets/lean results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/audit.lean
./verify.sh nonlinear
```
