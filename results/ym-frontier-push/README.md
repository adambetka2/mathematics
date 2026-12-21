# 4D `SU(2)` Yang–Mills Frontier Push (`β = 1.0235`, 4D Simplicial Brickwork & Finite-`K` RG Bridge toward `β = 4.0`)

This folder records three complementary, strictly separated mathematical and computer-assisted advances toward closing the 4D Wilson `SU(2)` mass-gap coupling gap (`1.022 → 2.25 → 4.0`), built on top of [`ymcore`](../../ymcore/README.md) with mandatory Gate-1 `4D U(1)` and Abelianized `SU(2)` negative controls enforced side-by-side.

## Honest Epistemic Status

| Layer | What Is Proved / Measured | Verification Tier |
| :--- | :--- | :--- |
| **1. 4D Simplicial Brickwork (`M_4`, `M_3`)** | On all of `ℤ⁴`, `M_4 = [[4,0,0,0],[1,4,0,0],[1,2,4,0],[1,2,3,4]]` (`L = 5`) achieves `max_v = 5` (vs `16`), `max_l = 4` (vs `8`), `max_p = 3` (ZERO 4-way plaquettes, vs `4`), `max_k4_corners = 2` (vs `16`), pure-3D-wall nerve (`contactDim = 3`, ZERO 2D/1D/0D contacts), and `≤ 10` touching pairs (vs `120`). Also proves `L = 4` `M_3` (`max_v = 6`, `max_l = 5`, `max_k4 = 2`, ZERO 1D/0D contacts). | **100% Unconditional Pure Lean 4** (zero `sorry`, zero `native_decide`, standard axioms only) |
| **2. Finite-`K` RG-to-IR-Basin Spectral Gap & Gate-1 Separation** | Unconditional `K`-step two-scale Poincaré recursion with arbitrary finite Dirichlet distortion `θ > 0` (no continuum `θ < 4` wall at fixed `β`), direct wiring to `SU2Separation.typed_credit_slack_stability`, unconditional Gate-1 `4D U(1)` Coulomb non-entry (`γ_0(L) ≤ C/L²`), and bridge into literal `YMMassGap.VolumeGap.TransferGap`. | **100% Unconditional Pure Lean 4** (abstract conditional-gap / IR-entry hypotheses remain open to prove from first principles for `β > 1.0235`) |
| **3. Certified Frontier `β = 2047/2000 = 1.0235 > β_c^{U(1)} = 1.011133`** | Upgrades the deterministic zero-MC certified 4D Wilson `SU(2)` contraction frontier from `1.022` to `1.0235` via exact `DMAX_V = 13` Wigner `6j²` `K_4` std in `rec` + `biv` (`use_exact_k4_std = 2` in `ym_reptheory.cpp`). Double-verified in **both** `cert-gpu` (Metal FTZ-safe 1-ULP outward rounding, `55.98s`) and `cert-cpu` (ARM64 hardware `FPCR` `FE_UPWARD`/`FE_DOWNWARD`, `169.35s`) + 128-bit MPFR intervals (`n_sub_iv = 9600`, max LP deficit `1.421e-5`) + exact GMP `DMAX = 11` / 37-channel audit (`core_max = 0.99648 < 1`, `audit_37_max = 0.99438 < 1`, `rho_tail = 0.94235 < 1`, `max_rat = 0.99781 < 1`). Gate-1 controls strictly fail contraction (`U(1)` diverges; Abelianized `K_4 & K_3` global inf `1.04718 > 1`). | **Deterministic Zero-MC Computer-Assisted (`ymcore` + Lean 4)**; literal Bessel enclosures, `DMAX = 3` bare `6j²`, and both Gate-1 controls (4A & 4B) are **100% Unconditional Pure Lean 4** |
| **4. `16⁴ → 8⁴ → 4⁴` `APE2(0.30)` `2×` RG Flow (`β = 1.50 → 4.00`) & IR Slack** | Exact `ymcore` GMP IR-basin slack (`+8.1%` at `β_IR = 1.00`, `+102.5%` at `β_IR = 0.80`, `+319.5%` at `β_IR = 0.50`) + `16⁴ → 8⁴ → 4⁴` Monte Carlo RG flow showing `SU(2)` flows monotonically downward across `β ∈ [1.50, 4.00]` with tiny non-local excess `|dW12| ≤ 0.0195`, while Gate-1 `4D U(1)` flows strictly UPWARD everywhere. | **Empirical Monte Carlo Map (RG flow)** + **Deterministic GMP (`ymcore`) IR-basin slack** — NOT yet an unconditional proof for `β ∈ (1.0235, 4.0]` |

## Artifacts & Lean 4 Modules

- [`lean/ym_frontier_push.lean`](lean/ym_frontier_push.lean): Barrel module (`Res_ym_frontier_push`).
- [`lean/ym_frontier_push/simplicial_4d_brickwork.lean`](lean/ym_frontier_push/simplicial_4d_brickwork.lean): 26 public theorems (1,595 lines) proving all `M_4` and `M_3` 4D brickwork bounds on `ℤ⁴`.
- [`lean/ym_frontier_push/finite_k_rg_ir_basin.lean`](lean/ym_frontier_push/finite_k_rg_ir_basin.lean): 19 public theorems proving multi-scale finite-`K` Poincaré recursion, IR slack stability, Gate-1 Coulomb non-entry, and `TransferGap` bridge.
- [`lean/ym_frontier_push/frontier_beta_10235.lean`](lean/ym_frontier_push/frontier_beta_10235.lean): 11 public theorems formalizing literal `β = 2047/2000` Bessel bounds, `DMAX = 3` bare `6j²`, unconditional Gate-1 controls 4A & 4B, and the honest external-certificate master bridge.
- [`lean/ym_frontier_push/cert_10235_witness.lean`](lean/ym_frontier_push/cert_10235_witness.lean): Auto-generated `ymcore` rational witness for `β = 1.0235`.
- [`certificate_10235_gpu.json`](certificate_10235_gpu.json) & [`certificate_10235_cpu.json`](certificate_10235_cpu.json): Independent `cert-gpu` (Metal) and `cert-cpu` (ARM64 `FPCR`) certificates at `β = 1.0235`.
- [`certificate_ir_100_gpu.json`](certificate_ir_100_gpu.json): Certified `cert-gpu` IR-basin certificate at `β_IR = 1.00`.
- [`rg_handoff_and_slack.json`](rg_handoff_and_slack.json) & [`scripts/run_rg_handoff_and_slack.py`](scripts/run_rg_handoff_and_slack.py): Reproducible IR-basin slack curve and `16⁴ → 8⁴ → 4⁴` `APE2(0.30)` `SU(2)` vs Gate-1 `U(1)` RG handoff dataset.

## Reproduction

```bash
# 1. Build and test ymcore (includes mode=2 exact K4 std)
make -C ymcore -j8 all && make -C ymcore test && make -C ymcore test-py

# 2. Reproduce beta = 1.0235 in both cert-gpu and cert-cpu
python3 -u ymcore/python/ymcore/beta_cert.py \
  --beta 1.0235 --c4 1.1206 --c3 1.0696 --c2 0.3838 \
  --m43 1.0066 --m32 1.0419 --m22 1.0148 --p-act-cap 0.2808 \
  --th-mc 0.412 --th43 0.52 --th32 0.38 --a-kp 0.00005 \
  --m-exact 48 --m-q-end 200 --n-sub-iv 9600 --exact-k4-std-mode 2 --solve-mu-iters 4 \
  --mode cert-gpu --json-out results/ym-frontier-push/certificate_10235_gpu.json

# 3. Verify all Lean 4 modules with zero warnings
LEAN_NUM_THREADS=1 lake build Res_ym_frontier_push
```
