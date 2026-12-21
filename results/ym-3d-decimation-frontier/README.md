# Pure 4D Wilson `SU(2)` 1-Axis Dimensional-Reduction 3D Decimation Frontier (`β ∈ [1.40, 1.50]`)

A **100% deterministic, zero-Monte-Carlo**, `ymcore`-certified and Lean 4 formally verified 3-layer **1-axis dimensional-reduction decimation** package pushing literal pure 4D Wilson `SU(2)` lattice gauge theory (`S = β ∑_p (1/2) Tr U_p`, zero action modification) into the **`β ∈ [1.40, 1.50]`** regime:

- **`β = 7/5 = 1.400`** (`stride = 3`, `+49.2%` Layer-3 slack = `380.5× ε_cross`, pure-kernel Layer-2 `SU(2) ≤ 0.77^n` vs `U(1) ≥ 1.86^n`)
- **`β = 29/20 = 1.450`** (`stride = 3`, `+20.0%` Layer-3 slack = `102.2× ε_cross`, pure-kernel Layer-2 `SU(2) ≤ 0.81^n` vs `U(1) ≥ 1.92^n`)
- **`β = 3/2 = 1.500`** (`stride = 4`, `+1.55%` Layer-3 slack = `5.1× ε_cross`, pure-kernel Layer-2 `SU(2) ≤ 0.84^n` vs `U(1) ≥ 1.97^n`) — a **`14.4×` expansion** of the certified gap past $\beta_c^{U(1)} = 1.011133$ over the frozen `β = 1.045` frontier (`45×` over `β = 1.022`).

---

## 1. Certified Frontier Results (`ymcore`, Zero MC)

| Target `β` | Stride | `β_eff` UB | Layer 1 (`ρ_closed / ρ_pair`) | Layer 2 `SU(2)` (Kernel CW) | Layer 3 `ρ_tail` | Layer 3 `core_max` (`DMAX=11`) | `M32 / M22` Check | Slack / `ε_cross` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`7/5 = 1.40`** | `3` | `1.4495` | `0.7724 / 0.8077` | `0.7623` (`≤ 77/100`) | `0.7144` | `0.6701` | `1.0749 ≤ 1.0800`, `1.0557 ≤ 1.0600` | `+49.2%` (`380.5×`) |
| **`29/20 = 1.45`** | `3` | `1.5132` | `0.8151 / 0.8803` | `0.8002` (`≤ 81/100`) | `0.7578` | `0.8333` | `1.0819 ≤ 1.0833`, `1.0683 ≤ 1.0689` | `+20.0%` (`102.2×`) |
| **`3/2 = 1.50`** | `4` | `1.5824` | `0.8585 / 0.9572` | `0.8378` (`≤ 84/100`) | `0.8390` | `0.9847` | `1.0775 ≤ 1.0800`, `1.0880 ≤ 1.0896` | `+1.55%` (`5.1×`) |

All immutable JSON certificates live in [`certificate_140.json`](certificate_140.json), [`certificate_145.json`](certificate_145.json), and [`certificate_150.json`](certificate_150.json), produced deterministically in ~15 seconds total by [`certify_3d_decimation.py`](certify_3d_decimation.py).

---

## 2. Mandatory Gate-1 Negative Controls ([`docs/controls.md`](../../docs/controls.md))

Every target strictly passes ALL 4D, 3D, and Layer-2 non-Abelian vs Abelian negative controls side-by-side:

| Control Test | `β = 7/5` (`1.40`) | `β = 29/20` (`1.45`) | `β = 3/2` (`1.50`) | Verification |
| :--- | :---: | :---: | :---: | :--- |
| **4D `U(1)` bare expansion** | Diverges (`→ +∞`) | Diverges (`→ +∞`) | Diverges (`→ +∞`) | **Lean 4 kernel** (`u1_l4_divergence_at_*`) + `ymcore` |
| **4D Abelianized `SU(2)` (`∀ c4, c3 > 0`)** | Fails (`> 1` globally) | Fails (`> 1` globally) | Fails (`> 1` globally) | **Lean 4 kernel** (`abelianized_su2_global_failure_at_*`) + `ymcore` |
| **Layer-2 `U(1)` on 2D boundary skeleton** | **`1.8685` (`≥ 186/100`)** | **`1.9238` (`≥ 192/100`)** | **`1.9772` (`≥ 197/100`)** | **Lean 4 kernel** (`layer2_2d_skeleton_su2_vs_u1_*`) + `ymcore` |
| **Layer-2 `SU(2)` on same 2D skeleton** | **`0.7623` (`≤ 77/100`)** | **`0.8002` (`≤ 81/100`)** | **`0.8378` (`≤ 84/100`)** | **Lean 4 kernel** (`layer2_2d_skeleton_su2_vs_u1_*`) + `ymcore` |
| **3D Abelianized `SU(2)` (`1/d → 1`)** | Fails (`1.1251`, bare `> 1.02`) | Fails (`1.4891`, bare `> 1.31`) | Fails (`1.8667`, bare `> 1.58`) | **Lean 4 kernel** (`su2_vs_abelian_3d_bare_*`) + `ymcore` |

---

## 3. Formalization Architecture & Honest Verification Boundary

Every Lean 4 module builds with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

| Component | Lean 4 Module | Verification Status |
| :--- | :--- | :--- |
| **Step 0**: Exact 2-step odd-slice slab factorization `wilsonKernel_two_step_eq_slab`, local gauge invariance, symmetry, strict positivity, `t = 2` periodic trace `wilsonPartitionRect_two_eq_slab_trace`, external-field bound `h ∈ [0, 2]` | [`step0_odd_slice.lean`](lean/ym_3d_decimation/step0_odd_slice.lean) | **100% Lean 4 kernel proved** on literal `wilsonKernel` / `wilsonPartitionRect` |
| **3D Half-Open `[0, 3)^3` Geometry & 2D Boundary Skeleton**: Exact `81` owned plaquettes, `99` active boundary links (`36/9/54`), pairwise plaquette-disjoint `(2,2,2)/(2,2)/(3,)` `I*(e)` blocks, Layer-2 `s = 1` neighbor degree asymmetry, exact `6`-orbit equitable quotient of the `90`-directed-edge 2D skeleton, `K₄`-free & canonical BFS zero-chord theorems on `[0, L-1]^3` | [`geometry_3d_halfopen.lean`](lean/ym_3d_decimation/geometry_3d_halfopen.lean) | **100% Lean 4 kernel proved** (pure `decide`, zero `native_decide`) |
| **Exact 1-Link `SU(2)` Peter–Weyl Convolution, `ℤ₂` Parity, Tilted Variances & Collatz–Wielandt Lifting**: Exact identity `su2_wilson_conv_ratio_eq_mul` (`u_j(β₁) * u_j(β₂)`), `su2_center_negOne_char_parity`, `tilted_su2_link_variance_le_half`, `skel2D_cw_upper_pow` / `_lower_pow` | [`layer2_convolution.lean`](lean/ym_3d_decimation/layer2_convolution.lean) | **100% Lean 4 kernel proved** on literal `YMMassGap.SU2` / `su2Haar` |
| **Literal Bessel Enclosures, Pure-Kernel Layer-2 Separation (`1.40/1.45/1.50`), Gate-1 Controls, 3D `DMAX=3` Bare Contraction & End-to-End `TransferGap` Bridge**: Exact `su2BesselI` / `su2WilsonRatio` enclosures, Layer-2 `SU(2)` vs `U(1)` exponential separation, 4D & 3D Gate-1 failures, `wilson_decimation_transferGap_of_cert` | [`frontier_140_150.lean`](lean/ym_3d_decimation/frontier_140_150.lean) | **100% Lean 4 kernel proved** |
| **Deterministic Heavy Numerical Polymer Assembly** (`Decimation3DExternalCert β`): Layer-1 tilted-link `K=5` quadrature, Layer-3 128-bit MPFR polynomial LP + `DMAX = 11` Knaster–Tarski + `M_req` + ARM64 `FE_UPWARD` Collatz–Wielandt polymer margin `KPMargin` feeding `wilson_transferGap_of_coarse_kp_marginal` | [`certify_3d_decimation.py`](certify_3d_decimation.py) → `Decimation3DExternalCert` | **Explicit isolated external boundary** (certified deterministically by `ymcore` in JSON, cleanly separated from kernel theorems) |

---

## 4. Reproduction Commands

```bash
# 1. Run deterministic zero-MC ymcore certifier for beta in {1.40, 1.45, 1.50} (~15s)
python3 -u results/ym-3d-decimation-frontier/certify_3d_decimation.py

# 2. Build the Lean 4 library (zero sorry, zero native_decide)
LEAN_NUM_THREADS=1 lake build Res_ym_3d_decimation

# 3. Verify standard axioms only ([propext, Classical.choice, Quot.sound])
lake env lean results/ym-3d-decimation-frontier/lean/ym_3d_decimation/audit.lean
```
