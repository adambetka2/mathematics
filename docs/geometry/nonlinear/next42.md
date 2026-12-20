# `Gromov.CurvedNonlinear.Next42`

Extension of `42-nonlinear` pushing Gromov Item 42 (`Gromov.Curved.Case42` and `Gromov.CurvedNonlinear.NonlinearCase42`) past `Reorder.range42` and `10 → 56`, owning only `42-nonlinear/lean/gromov/curved_nonlinear/next42.lean` and `42-nonlinear/notes/next42.md/`.

## Summary of Proved Theorems

All theorems preserve every quantifier of `Gromov.Curved.Case42` and `Gromov.CurvedNonlinear.NonlinearCase42`: each fixed arbitrary smooth nondegenerate ambient pseudo-metric `h` of any signature on `(N^q, h)`, single finite-order rule on a strong Whitney-open dense family of smooth maps `M → N`, and nonlinear smooth local openness + parametric short homotopy lifting via `case42_nonlinear` / `case42_nonlinear_compact`.

### 1. Loss-Four Boundary (`n = 2r + 8, q = slots n + r, r ≥ 1`), Full Loss-Four Region, and `12 → 80` (`../lean/gromov/curved_nonlinear/next42/loss4_boundary.lean`)
- **Symbol kernel dimension bound (`Coisotropic.cost`)**:
  - `Gromov.CurvedNonlinear.Next42.cost_forces_nullity_le_two`: for `slots n < q` and `n < 3 * (q - slots n + 3)`, `Coisotropic.nullity (A.B ξ) ≤ 2`.
  - `Gromov.CurvedNonlinear.Next42.loss4_nullity_eq_two`: across `InLoss4Region n q` (`10 ≤ n, slots n < q, n ≤ 2(q - slots n) + 8`), every multiple-root pairing has `Coisotropic.nullity (A.B ξ) = 2`.
- **Reduction to persistence (`MovingTenFiftySix.persistent_only_loss4`)**:
  - `Gromov.CurvedNonlinear.Next42.twelve_eighty_persistent_only : ¬Case42 12 80 → Coisotropic.Persistent 12 80`
  - `Gromov.CurvedNonlinear.Next42.loss4_boundary_persistent_only`
  - `Gromov.CurvedNonlinear.Next42.loss4_persistent_only`
- **`r = 1` dependency audit**: none of the core arguments in `TenFiftySix`, `MovingTenFiftySix.exclude4`, or `PersistentTenFiftySix.no_residualPoint4` depend on `r = 1`; only the outer arithmetic wrapper `room4_of_ten_fifty_six` specialized `(n, q) = (10, 56)`. Replacing it with `room4_of_loss4` closes the entire loss-four region unconditionally:
  - `Gromov.CurvedNonlinear.Next42.no_persistent_loss4`, `dilation_lift_loss4`, `case42_loss4`, `nonlinear_case42_loss4`, `nonlinear_case42_loss4_compact`
  - `Gromov.CurvedNonlinear.Next42.no_persistent_12_80`, `dilation_lift_12_80`, `case42_12_80`, `nonlinear_case42_12_80`, `nonlinear_case42_12_80_compact`
  - `Gromov.CurvedNonlinear.Next42.no_persistent_loss4_boundary`, `dilation_lift_loss4_boundary`, `case42_loss4_boundary`, `nonlinear_case42_loss4_boundary`

### 2. Independent Pure Third-Order `Reorder` Persistence Exclusion on `n ≤ 4r + 4` (`../lean/gromov/curved_nonlinear/next42/reorder_persistent.lean`)
Passing the persistent freedom budget `budget = n - 1` directly into `Room.control_budget` (instead of relaxing `n - 1` to `n`) drops `extra` from `loss` to `loss - 1`, pushing `Obstructed.size` from `n ≤ 4r + 3` to `n ≤ 4r + 4` across `InReorder4r4Region` (`10 ≤ n, slots n + 2 ≤ q, n ≤ 4(q - slots n) + 4, n < 3(q - slots n + 3)`):
- `Gromov.CurvedNonlinear.Next42.can_move_budget`
- `Gromov.CurvedNonlinear.Next42.no_persistent_reorder_4r4`, `dilation_lift_reorder_4r4`
- `Gromov.CurvedNonlinear.Next42.no_persistent_12_80_reorder` (second independent exclusion of `Persistent 12 80` without `Layer`/`Torsion`/`SymbolPairClass`)
- `Gromov.CurvedNonlinear.Next42.no_persistent_16_139`, `dilation_lift_16_139`
- `Gromov.CurvedNonlinear.Next42.no_persistent_20_214`, `dilation_lift_20_214`

### 3. Beyond the Loss-Four Boundary: Unconditional `16 → 139` & `InReorder4r4Loss6Region` (`../lean/gromov/curved_nonlinear/next42/hidden4_cert.lean`, `../lean/gromov/curved_nonlinear/next42/case_16_139.lean`)
Closes `Gromov.Curved.Case42 16 139` and `NonlinearCase42 16 139` (as well as all of `InReorder4r4Loss6Region`, giving a second independent proof of `Case42 12 80`):
1. `peel_obstructed`: peeling `m - 3` rows from `Reorder.Obstructed S ⊥` on `m = r + 2` rows isolates a triple `C₀ = D e` whose kernel image `L₀ = (ker (acts C₀)).map O.rangeRestrict ≤ W = range O` satisfies `finrank (W ⧸ L₀) ≤ 2` and `finrank L₀ ≤ 4` whenever `loss ≤ 2(m - 3) + 2` and `loss ≤ 6`.
2. Quotient-2 `Mixed.Rich (info C₀ k)` kills moving ratios via `Mixed.Rich.nonzero` and yields arbitrary `B`-steering (`∀ N, ∃ δ, δ (blockB C₀ k r) = N`), proving algebraic independence of the 9 entries of `blockB C₀ k r` over `ℚ` (`algIndep_of_first_steer`).
3. `image_eq_pure_of_room` + `finrank L₀ ≤ 4` produces a derivation fixing `blockB C₀ k r` and steering `blockT C₀ k r` along a nonzero linear combination of the 5-dimensional traceless subspace `Cs5 = [H02, H12, E01, E02, E20] ⊂ sl₃`.
4. Pole valuation descent (`V`) preserves `Hidden4` (`stationary_witness4`) and algebraic independence of `Bbar`; Krull valuation specialization (`Conormal.dominate`) specializes `Bbar → B1bZ`, contradicting the pure kernel-`decide` 47-row depth-4 packed-state certificate `Hidden4Cert.hidden4_B1b_Cs5_zero` (`contradiction_of_algIndep_and_steer5`).
- Main theorems: `Hidden4Cert.stationary_witness4`, `Hidden4Cert.hidden4_B1b_Cs5_zero`, `algIndep_of_first_steer`, `contradiction_of_algIndep_and_steer5`, `exclude_of_quot2_and_ker4`, `no_displacement_4r4_loss6`, `case42_4r4_loss6`, `nonlinear_case42_4r4_loss6`, `case42_16_139`, `nonlinear_case42_16_139`, `nonlinear_case42_16_139_compact`.

### 4. Updated Reduction (`next42.lean`)
- `Gromov.CurvedNonlinear.Next42.reduced42_next : Conjecture42 ↔ ∀ n q, Remaining42Condition n q → Case42 n q`.

## File Layout

- `42-nonlinear/lean/gromov/curved_nonlinear/next42.lean` — entry point (`Gromov.CurvedNonlinear.Next42`) and `reduced42_next`.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/statement.lean` — pure definitions and exact target propositions.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/statement_audit.lean` — independent pre-proof audit against existing definitions and Mathlib (`ContMDiff`, `IsOpen`, `Inverts`, `CurvedLifts`, arbitrary-signature Minkowski `PseudoMetric` at `12 → 80`, nonvacuous examples, novelty of `12 → 80` and `16 → 139`, explicit exclusion of `11 → 67`).
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/loss4_boundary.lean` — symbol kernel bound, persistence reduction, and full loss-four region + `12 → 80` proofs.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/reorder_persistent.lean` — budget-aware `Reorder` persistence exclusion on `n ≤ 4r + 4, n < 3(r + 3), r ≥ 2`.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/hidden4_cert.lean` — depth-4 witness/descent lemmas and 47-row kernel-`decide` certificate for `(B1bZ, Cs5)`.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/case_16_139.lean` — `Reorder` peeling, quotient-2 `Rich` + algebraic independence, double valuation specialization, and `16 → 139` / `InReorder4r4Loss6Region`.
- `42-nonlinear/lean/gromov/curved_nonlinear/next42/audit.lean` — `#check` types and `#print axioms` for all 39 main theorem roots.

## Unresolved Frontier (`Remaining42Condition`)

- **`11 → 67`** (`r = 1, loss = 5`): explicitly NOT included; the loss-four moving estimate misses by one, and `11 → 67` remains strictly inside `Remaining42Condition` (verified in `../lean/gromov/curved_nonlinear/next42/statement_audit.lean`).
- **`20 → 214`** (`r = 4, loss = 8`): `¬Coisotropic.Persistent 20 214` and `Dilation.Lift 20 214` are proved unconditionally (`../lean/gromov/curved_nonlinear/next42/reorder_persistent.lean`), and moving ratios are ruled out by quotient-2 `Rich`, but `finrank L₀ = 6` leaves only `8 - 6 = 2` pure fourth-order dimensions (`< 3`), which is insufficient to avoid the 3-dimensional gauge subspace `G(B) ⊂ sl₃`. Thus `Case42 20 214` remains open.
- **Other open nullity-two cases** (`13 → 93`, `14 → 107`, `17 → 156`, etc. where `loss ≥ 5` and `n > 4r + 4`) and **higher symbol nullity** (`n ≥ 3(r + 3)`, where `Coisotropic.cost` allows `nullity ≥ 3`): open and retained inside `Remaining42Condition`.
