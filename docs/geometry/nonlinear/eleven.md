# `Gromov.CurvedNonlinear.Eleven` (`11 → 67` and the Loss-Five Boundary)

Analysis of the geometric obstruction at `11 → 67` (`n = 11, q = 67, slots 11 = 66, r = q - slots 11 = 1`) and across the full loss-five region `InLoss5Region` (`11 ≤ n, slots n < q, n ≤ 2(q - slots n) + 9`, covering `11 → 67`, `13 → 93`, and the loss-five boundary `n = 2r + 9, q = slots n + r, r ≥ 1`).

Owns only `results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/eleven.lean` and `docs/geometry/nonlinear/eleven.md`. Keeps all shared build files, existing proofs, `Gromov.Curved.Case42 11 67`, and `Gromov.CurvedNonlinear.NonlinearCase42 11 67` completely unchanged (arbitrary smooth nondegenerate ambient pseudo-metric of any signature, single common finite-order rule on a strong Whitney-open dense family of smooth maps).

> **Dimension scope:** This module studies source dimension `n = 11` (`11 → 67`, Gromov Item 42). It is distinct from the 4D Lorentzian spacetime question (source dimension `n = 4`).

## Summary of Results

### 1. Exact Failed Inequality, Kernel Nullity, and Persistence-vs-Moving Split (`../lean/gromov/curved_nonlinear/eleven/prescribe5.lean`)
- **Exact failed `loss = 4` inequality (`loss4_ineq_fails_11_67`)**: at `11 → 67` (`r = 1`), the `loss = 4` room inequality misses by exact `1`: `11 + 2 * slots 11 = 143 = (2 * (67 + 2) + 4) + 1`.
- **Holding `loss = 5` inequality (`loss5_ineq_holds_11_67`)**: `11 + 2 * slots 11 = 143 ≤ 143 = 2 * (67 + 2) + 5`, and `Coisotropic.cost` still forbids 3-dimensional symbol kernels (`11 < 12 = 3 * (r + 3)`).
- **Exact kernel nullity (`nullity_eq_two_11_67`, `nullity_eq_two_of_loss5`)**: every multiple-root pairing under `FixedBudget` still has `Coisotropic.nullity (A.B ξ) = 2`.
- **Persistence-vs-moving split (`split_11_67`, `split_of_loss5`)**: any hypothetical failure of `Gromov.Curved.Case42 11 67` yields either `Coisotropic.Persistent 11 67` or a non-invariant (moving) prime `P` with `I 11 67 ≤ P`, `¬Ambient.Tests P`, `¬Ambient.Invariant P`.
- **Loss-5 prescribing & rank lower bound**: `prescribe5` (full simultaneous third/fourth-order prescribing at `loss = 5, 11 ≤ n`), `Six.lift`, `canMove4_of_board` (4-parameter simultaneous `(B, T)` steering at every simple stationary root), and the two-vector `Many.motion` rank lower bound `rank_vary_ge_of_room` / `rank_vary_ge_seven_room5` / `rank_vary_comb_ge_five` (`rank ≥ 7 ≥ 5`).

### 2. Unconditional Exclusion of the Entire Moving Branch at `11 → 67` and Across `InLoss5Region` (`../lean/gromov/curved_nonlinear/eleven/moving_m1.lean`, `../lean/gromov/curved_nonlinear/eleven/hidden21_l.lean`, `../lean/gromov/curved_nonlinear/eleven/moving_m2_cert.lean`, `../lean/gromov/curved_nonlinear/eleven/moving_m2.lean`)
The moving branch is **completely eliminated** at `11 → 67` and throughout `InLoss5Region`:
1. **Moving-ratio exclusion (`MovingM1.no_moving_loss5`)**:
   Uses the universal fourth-order identity `HUniv B k y = 0` for arbitrary `y : K`, exact factored pure fourth-order variations, the rank `≥ 5` hyperplane quadratic-linear exclusion (`rank_vary_comb_ge_five`), and `five5` (`dim span(df, dg) ≥ 5`) to close all three span strata (`dim = 3, 1, 2`) at `loss = 5, 11 ≤ n`.
2. **New 21-dimensional 4-operator stationary system (`../lean/gromov/curved_nonlinear/eleven/hidden21_l.lean`)**:
   At symmetric rank 3 (`I₃`), the 15-dimensional `Hidden4 ∧ R3Symm` test from `10 → 56` has a nontrivial rational fixed point (`moving_15dim_obstruction_I3`). Extending the state space to the 21-dimensional symmetric square `(a ⊗ a, a ⊗ g, g ⊗ g)` and adjoining the divided ratio-killing operator `L̄` yields `Hidden21L` (`stationary_witness21L`), closed by kernel-verified (`decide`) DAG certificates at `(I₃, H₀₁)`, `(B₄ₐ parabolic, E₀₂ + E₁₀)`, and `(B₄ₐ(λ), E₀₂ + E₁₀)` for all `λ² + 1 ≠ 0`.
3. **Complete stationary-ratio exclusion (`../lean/gromov/curved_nonlinear/eleven/moving_m2_cert.lean`, `../lean/gromov/curved_nonlinear/eleven/moving_m2.lean`)**:
   - **Repeated roots (`∀ i, slope U r i = 0`, `no_repeated_root_loss5`)**: closed without classifying symmetric `B₀` by isolating `δ r = 0, δ B₀ = x₁ • I₃, δ T₀ = x₁ • H₀₁ (x₁ ≠ 0)` and applying `simultaneous_pole_limit21` → `hidden21L_I3_H01_zero`.
   - **Simple roots (`∃ i, slope U r i ≠ 0`)**: since `axial (blockB B k r) i = slope (info B k) r i`, all five simple-root `GL₃` orbits are closed under `CanMove4`:
     - invertible (`B1b`, `B2b`, single-chart `Blam λ` via `hidden4_*_Cs4_zero`),
     - rank 1 (`E01K` via 4 `dcof3` entries),
     - Subcase 4a (`B4aParZ` / `s • B4aLam λ` via `fixedB_pole_limit21_single` + `hidden21L_B4a_*_zero`),
     - Subcase 4b (`γ' • Brk2` via `fixedB_pole_limit4` + `hidden4_Brk2_Cs3_zero`),
     - Subcase 4c (`B4c` via `ddet3`, `dtrBtAdj`, and both covariants from `MovingM2R3.B4c_covariant_zero`).
4. **Top-level moving exclusion & persistence reduction**:
   - `no_displacement_loss5`, `no_displacement_11_67`
   - `persistent_only_loss5`, `persistent_only_loss5_boundary`
   - `eleven_sixty_seven_persistent_only : ¬Case42 11 67 → Coisotropic.Persistent 11 67`
   - `eleven_sixty_seven_not_dilation_lift : ¬Case42 11 67 → ¬Dilation.Lift 11 67`
   - `case42_11_67_of_dilation_lift : Dilation.Lift 11 67 → Case42 11 67`
   - `nonlinear_case42_11_67_of_dilation_lift : Dilation.Lift 11 67 → NonlinearCase42 11 67`
   - `eleven_sixty_seven_reduction`

### 3. Persistence Stratification at `loss = 5` and Concrete Rational Obstruction Witnesses (`../lean/gromov/curved_nonlinear/eleven/persist_block.lean`)
- **Unconditional codimension `≥ 5` exclusions on `ResidualPoint5`** (`extra = 4`, 5-parameter integer nets `IntNet5` via `motion5` + `reduce_intNet5`):
  - `no_rankLe2_residual5`: codimension-6 `RankLe2` is unconditionally excluded (elementary Pfaffian net `netRank2_5`, zero `decide`).
  - `no_scalarSL2_residual5`: codimension-5 `ScalarSL2Orbit` is unconditionally excluded via its Zariski-closure equations `ScalarSL2Closure` (`ScalarJ0 ∧ Prop(S, adj(Q)ᵀ J₀ adj(Q))`, excluding the codimension-4 `Planar4` component inside bare `ScalarJ0`) using the symmetric tridiagonal net `netQ7_17` (`Q = 2!![a,d,0; e,b,d; 0,e,c]`, `S = 2!![a,d,0; d,b,e; 0,e,c]`) and a degree-15 univariate Bézout certificate.
- **Concrete rational witnesses ruling out specific lower-order tests (NOT disproving `Case42 11 67`)**:
  - `compatible_jet_planar4`: explicit 2-entry rational form `Ω(2,4)=1, Ω(5,1)=1` in codimension-4 `Planar4` satisfying `skew`, `Planar4`, `Torsion.Degenerate`, `DimKerGe4`, `SymbolPair.Hidden Ω z` (`z ≠ 0`), and the exact `Torsion.Square` wedge-rank factorization `TorsionWedgeCompat Ω z`.
  - `compatible_jet_B4c`: explicit 2-entry rational form `Ω(0,3)=1, Ω(2,5)=1` in codimension-4 `Branch P` (`IsotropicRoot`, `A = 0, B₄c`) satisfying `skew`, `IsotropicRoot`, `Torsion.Degenerate`, `DimKerGe4`, `SymbolPair.Hidden Ω z` (`z ≠ 0`), and `TorsionWedgeCompat Ω z`.
  - `moving_15dim_obstruction_I3`: explicit rational triple `(I₃, E₀₁, (+E₀₁, I₃))` with `axial I₃ = 0, det3 I₃ ≠ 0, traceless E₀₁, E₀₁ ≠ 0, v ≠ 0` satisfying both `Next42.Hidden4` and `MovingM2R3.R3Symm` (demonstrating why the 15-dimensional test fails at `I₃` and motivating `Hidden21L`).

## File Layout

- `42-nonlinear/lean/gromov/curved_nonlinear/eleven.lean` — entry point (`Gromov.CurvedNonlinear.Eleven`) and `eleven_sixty_seven_reduction`.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/statement.lean` — pure definitions and exact target propositions.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/statement_audit.lean` — independent pre-proof audit against existing definitions and Mathlib (16 audited theorems / 19 total lemmas and theorems).
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/prescribe5.lean` — exact arithmetic, nullity, split, `prescribe5`, `Six`/`CanMove4`, and two-vector `Many.motion` rank lower bound.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/moving_m1.lean` — complete moving-ratio exclusion (M1) at `loss = 5, 11 ≤ n`.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/hidden21_l.lean` — 21-dimensional 4-operator stationary system `{D₀, D₁, D₂, L̄}`, valuation pole descent, and 3 kernel-verified DAG certificates (`I₃`, `B₄ₐ` parabolic, `B₄ₐ(λ)`).
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/moving_m2_cert.lean` — depth-4 fixed-`B` pole descent (`fixedB_pole_limit4`) and kernel-verified certificates (`B1b`, `B2b`, `Brk2`, single-chart `Blam λ`).
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/moving_m2.lean` — repeated-root and all five simple-root orbit exclusions, complete moving-prime exclusion, and persistence reduction across `11 → 67` and `InLoss5Region`.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/persist_block.lean` — `IntNet5`/`motion5`/`reduce_intNet5`, exclusions of `RankLe2` and `ScalarSL2Orbit` on `ResidualPoint5`, and the three concrete rational obstruction witnesses.
- `42-nonlinear/lean/gromov/curved_nonlinear/eleven/audit.lean` — `#check` types and `#print axioms` for every exported root (34 roots).

## Unresolved Frontier at `11 → 67`

- The moving branch at `11 → 67` (and across all of `InLoss5Region`, including `13 → 93` and the full boundary `n = 2r + 9, q = slots n + r`) is **unconditionally closed**.
- `Gromov.Curved.Case42 11 67` is reduced unconditionally to **`Dilation.Lift 11 67`** (equivalently `¬Coisotropic.Persistent 11 67`).
- On the persistent branch (`ResidualPoint5`, `extra = 4`), codimension `≥ 5` strata (`RankLe2`, `ScalarSL2Orbit`) are unconditionally excluded, while concrete rational jets (`compatible_jet_planar4`, `compatible_jet_B4c`) show that pure third-order `SymbolPair + Torsion.Square` recovery cannot by itself eliminate the codimension-4 strata (`Planar4` and `Branch P` at `A = 0, B₄c`). Deciding `Coisotropic.Persistent 11 67` (hence `Case42 11 67`) therefore remains open and requires either a higher-order (fourth-order or coupled) persistent obstruction or a genuine flat-vanishing geometric counterexample.
