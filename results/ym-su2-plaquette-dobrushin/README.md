# 4D `SU(2)` 4-Link Plaquette Block Dobrushin–Shlosman Contraction Bounds (Abstract `BlockGlauberW1System`)

A self-contained, zero-`sorry` Lean 4 library ([`lean/ym_su2_plaquette_dobrushin.lean`](lean/ym_su2_plaquette_dobrushin.lean), namespace `Results.YMSU2PlaquetteDobrushin`) proving elementary 4-link plaquette marginal sensitivity bounds, literal 4D torus plaquette-cover combinatorics, and uniform `L²` Poincaré / covariance-decay theorems on an **abstract** overlapping `BlockGlauberW1System` structure across three parameter regimes (`51/200`, `7/25`, `17/50`).

> **Scope note (honesty audit):** The final theorems in this folder (`wilson4D_su2_plaquette_poincare_uniform`, `temporal_gauge_4d_su2_plaquette_poincare_uniform`, `periodic_temporal_axial_4d_su2_plaquette_poincare_uniform`) take an abstract `BlockGlauberW1System` hypothesis and use 1-link-marginal / additive-observable sensitivity bounds (`plaqBlockLoad`); they do **not** construct the literal 4D `wilsonPhysTransfer` operator. For **100% zero-hypothesis literal theorems directly on `TransferGap (wilsonPhysTransfer n n n β)` and `wilson4DInfiniteOS`** (with exact non-additive 4-link plaquette sensitivity directly on `su2Haar`, reaching `0 ≤ β ≤ 31/100 = 0.310`, `22.32×` past `1/72`), see [`results/ym-literal-4d-su2-mass-gap/`](../ym-literal-4d-su2-mass-gap/README.md).

## Summary of Abstract `BlockGlauberW1System` Thresholds

| 4D `SU(2)` Regime | Abstract Single-Link (`su2_chordal_w1.lean`) | Abstract 4-Link Plaquette (`BlockGlauberW1System` in this folder) | Zero-Hypothesis Literal `wilsonPhysTransfer` ([`ym-literal-4d-su2-mass-gap`](../ym-literal-4d-su2-mass-gap/)) |
|---|---:|---:|---:|
| **Isotropic 4D `SU(2)`** (zero gauge fixing) | `2/9 ≈ 0.22222` | `51/200 = 0.255` (abstract) | `2/9 ≈ 0.22222` (`16.0×` past `1/72`, literal OS + `TransferGap`) |
| **Periodic Temporal-Axial 4D `SU(2)`** | `2/(5 + √10) ≈ 0.24503` | `7/25 = 0.28` (abstract) | — |
| **Temporal-Gauge 4D `SU(2)`** | `2/7 ≈ 0.28571` | `17/50 = 0.34` (abstract) | `2/7` (single-link, `20.57×`) & **`31/100 = 0.310`** (non-additive 4-link plaquette, `22.32×` past `1/72`, literal `TransferGap`) |

### Gate-1 `4D U(1)` vs `4D SU(2)` Non-Abelian Separation
- Exact zero-field chordal susceptibility on `U(1) = S¹` is `1/2` (`u1_zero_field_susceptibility`), exactly `2×` larger than `SU(2) = S³`'s `1/4` (`su2_l2_vs_chordal_w1_separation`).
- Even the bare direct-only 4-link plaquette load on isotropic 4D `U(1)`, `u1PlaqDirectLoad β = 15 (β / 2)`, already fails contraction at `β = 2/15 ≈ 0.13333` (`u1PlaqDirectLoad (2/15) = 1`) and reaches `153/80 = 1.9125` at `β = 51/200`, where our full 4D `SU(2)` 4-link plaquette load (all 15 direct + all 45 indirect external links + marginal perturbation `ε`) stays strictly below `99/100 < 1` (`> 2.295×` over 4D `U(1)` single-link chordal `1/9`, and `> 1.91×` over bare direct-only 4D `U(1)` 4-link `2/15`).

## Formalized Contents (`lean/ym_su2_plaquette_dobrushin.lean`)

1. **Section 1 — `S³ = SU(2)` 2nd-Moment Anisotropy & Perturbed vMF Chordal `W₁` Stability**
   - `su2Aniso2`, `su2Aniso2_eq_one_sub_four_meanCos_div`, `su2Aniso2_eq_quadrupole`: exact quadrupole anisotropy `1 - 4 su2CPerp κ = 1 - 4 m(κ)/κ = E_{p_κ}[(4x² - 1)/3]`.
   - `su2Aniso2_pos`, `su2Aniso2_le_sqrt_bound`, `su2Aniso2_le_sq_div_sixteen`: `0 < su2Aniso2 κ ≤ 1 - 4/(2 + √(4 + κ²)) ≤ κ²/16` for all `κ > 0`.
   - `su2_vmf_var_le_one_third`: direct bridge to `λ₁^{SU(2)}(κ) ≥ 3` (`su2_spectral_gap.lean`).
   - `pertCov_eq_cov_add` & `perturbed_vmf_cov_stability`: measure-theoretic covariance stability proving both `|Cov_ρ(f, g)| ≤ (1/4 + ε(1 + ε)/(2√3)) v` and `|Cov_ρ(f, δR)| ≤ √((1 + ε)/3) B`.

2. **Section 2 — Zero-Bessel Elementary 4-Link Plaquette Disintegration & Sensitivity Bounds**
   - `chebyshev_taylor4_id`, `abs_sq_sub_quarter_le`, `abs_cube_sub_half_le`, `exp_sub_taylor3_bounds`, `exp_mul_taylor4_remainder`: elementary 4-term Chebyshev-orthogonalized Taylor expansion and remainder bounds (zero special functions / Bessel APIs).
   - `vmf_absorption_bounds`, `vmf_absorption_perturbation_le`: `1 - s² ≤ (1 + t) exp(-t) ≤ 1` and `|(1 + t + R) exp(-t) - 1| ≤ s² + |R| exp(s)`.
   - `normalized_density_ratio_le`, `plaq_marginal_density_ratio_le`: exact normalized marginal density ratio `|r - 1| ≤ 2δ / (1 - δ) = plaqEps β M`.
   - Full monotonicity and exact rational endpoint certificates (`plaq_endpoint_cert`, `plaqBlockLoad_isotropic_lt`, `plaqBlockLoad_temporal_gauge_lt`, `plaqBlockLoad_periodic_temporal_axial_lt`).

3. **Section 3 — General Overlapping Symmetric `BlockGlauberW1System` & Holley–Stroock Plaquette Gap**
   - `BlockGlauberW1System`: general overlapping block-Glauber structure with self-adjoint `blockGlauberOp`, coverage counts `covCount`, and aggregated Dobrushin matrix `aggC`.
   - `block_glauber_w1_block_factorization_general`, `block_glauber_w1_block_factorization`: block factorization via the elementary `2^k` self-adjoint spectral-radius lemma.
   - `block_glauber_w1_poincare_uniform_general`, `block_glauber_w1_poincare_uniform`: volume-independent `L²` Poincaré gap.
   - `block_glauber_w1_cov_profile_general`, `block_glauber_w1_cov_profile`: weighted exponential covariance decay via partial block-Glauber sweeps.
   - `plaqBlockGap`, `plaq_block_poincare_floor`, `holley_stroock_poincare_perturbation`: first-principles measure-theoretic Holley–Stroock perturbation theorem certifying `ρ_P(β) ≥ 3 exp(-2β) > 0`.

4. **Section 4 — Concrete Literal 4D Torus Combinatorics & Record Theorems**
   - `card_plaqBlock4` (`= 4`), `card_plaqs4_containing_link` (`= 6` for every link on `L³ × T`, `L, T ≥ 3`), `card_spatial_plaqs4_containing_link` (`= 4` for every spatial link), `plaq4_time_dist_step`.
   - `wilson4D_su2_plaquette_poincare_uniform` & `wilson4D_su2_plaquette_cov_decay` (isotropic 4D `SU(2)`, `0 < β ≤ 51/200`).
   - `temporal_gauge_4d_su2_plaquette_poincare_uniform` (temporal-gauge 4D `SU(2)`, `0 < β ≤ 17/50`).
   - `periodic_temporal_axial_4d_su2_plaquette_poincare_uniform` (periodic temporal-axial 4D `SU(2)`, `0 < β ≤ 7/25`).
   - `u1_zero_field_susceptibility` & `su2_plaquette_record_hierarchy_and_gate1`.

## Verification

```bash
LEAN_NUM_THREADS=1 lake build Res_ym_su2_plaquette_dobrushin
lake env lean -DwarningAsError=true results/ym-su2-plaquette-dobrushin/lean/ym_su2_plaquette_dobrushin.lean
```

Compiles cleanly with exit code `0`, zero warnings, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, depending strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
