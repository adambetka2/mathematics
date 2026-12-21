# 12-Link 3D Unit-Cube Block Dobrushin–Shlosman Contraction Bounds (Abstract `BlockGlauberW1System`, `ym-su2-cube-dobrushin`)

Self-contained, elementary, zero-Bessel, zero-`native_decide` Lean 4 library in [`lean/ym_su2_cube_dobrushin.lean`](lean/ym_su2_cube_dobrushin.lean) (namespace `Results.YMSU2CubeDobrushin`, built directly atop `ym_mass_gap.nonabelian_rigidity.su2_chordal_w1` and `ym_mass_gap.nonabelian_rigidity.su2_spectral_gap`).

> **Scope note (honesty audit):** The final theorems in this folder (`wilson4D_su2_cube_poincare_uniform` and `temporal_gauge_4d_su2_cube_poincare_uniform`) prove uniform `L²` Poincaré bounds for an **abstract** `BlockGlauberW1System` whose block row-sum satisfies the 1-link-marginal Mayer bound `cubeBlockLoad β d_ext` (`0.295` isotropic, `0.370` temporal); they do **not** construct the literal 12-link `su2Haar` block disintegration or wire to `wilsonPhysTransfer`. For **100% zero-hypothesis, pure-Lean 4 literal theorems directly on `TransferGap (wilsonPhysTransfer n n n β)` and `wilson4DInfiniteOS`** (reaching `0 ≤ β ≤ 31/100 = 0.310`, `22.32×` past `1/72`), see [`results/ym-literal-4d-su2-mass-gap/`](../ym-literal-4d-su2-mass-gap/README.md).

By grouping the 12 links of each 3D unit cube $Q_3 \subset T^4$ into an overlapping block-Glauber cover (`cubeLinks4Explicit`), each link absorbs **2 internal plaquettes** inside $Q_3$, reducing external links per link from `18 → 12` (isotropic) and `14 → 8` (temporal gauge) with maximum external staple norm $4\beta$, giving the following abstract `BlockGlauberW1System` thresholds:

| 4D `SU(2)` Regime | Abstract Single-Link (`su2_chordal_w1.lean`) | Abstract 4-Link Plaquette (`ym-su2-plaquette-dobrushin`) | Abstract 12-Link 3D Unit-Cube (`BlockGlauberW1System`, this folder) | Zero-Hypothesis Literal `wilsonPhysTransfer` ([`ym-literal-4d-su2-mass-gap`](../ym-literal-4d-su2-mass-gap/)) |
| :--- | :--- | :--- | :--- | :--- |
| **Isotropic 4D `SU(2)` (zero gauge fixing)** | `2/9 ≈ 0.22222` | `51/200 = 0.25500` (abstract) | `59/200 = 0.29500` (abstract) | `2/9 ≈ 0.22222` (`16.0×` past `1/72`, literal OS + `TransferGap`) |
| **Temporal-Gauge 4D `SU(2)`** | `2/7 ≈ 0.28571` | `17/50 = 0.34000` (abstract) | `37/100 = 0.37000` (abstract) | `2/7` (single-link, `20.57×`) & **`31/100 = 0.310`** (non-additive 4-link plaquette, `22.32×` past `1/72`, literal `TransferGap`) |
| **Gate-1 `4D U(1)` Control** (`S¹`, susceptibility `1/2`) | `1/9 ≈ 0.11111` (iso), `1/7 ≈ 0.14286` (temp) | Direct `16·(β/2)` hits `1` at `1/8` (iso) | Direct `12·(β/2)` hits `1` at `1/6 ≈ 0.1667` (iso), `8·(β/2)` hits `1` at `1/4 = 0.25` (temp) | Gate-1 `4D U(1)` separation holds |

---

## 1. Proof Architecture (`lean/ym_su2_cube_dobrushin.lean`)

1. **Elementary `S³` Moments & 12-Link Cube Poincare Floor (§1):**
   - Pure algebraic bounds without Bessel functions: `su2MeanCosUB h = h / (3 + √(9 + h²))` (first moment $m(h) \le h/6$), `su2Aniso2UB h = 1 - 4 / (2 + √(4 + h²))` (second-moment anisotropy $M_2(h) = \mathbb{E}[1 - \frac{4}{3}\sin^2\theta]$), and exact single-link/block spectral gap floor `cubeBlockPoincareFloor β = 3 * exp(-12 β)`.
2. **Exact 3D-Cube 729-State Mayer Expansion & Face-Disjoint Matching (§2):**
   - Models the 6 internal plaquette faces of $Q_3$ (`cubeEdgeFaces`, `cube3D_incidence_facts`) and expands $\prod_{f=0}^5 (1 + L_f + E_f)$ over `CubeState := (Fin 3)⁶` (`729` states).
   - Uses exact Fubini integration over disjoint isolated edges `stateIsoCount s f` (`≤ 4`) plus a greedy 3-edge perfect face-matching (`cubeEdgeOrder = [1, 8, 7, ...]`, `stateMatch_le_three`) contributing `(1/4 + (3/4) M_2(4β))^{nm}`, keeping all multi-face background and $U_0$-dependent remainders tiny.
3. **Pure Kernel-Checked Scaled-`ℕ` Certificates (§3 — ZERO `native_decide`!):**
   - `isoCert` (`0 < β ≤ 59/200`) and `tempCert` (`0 < β ≤ 37/100`) verified strictly by Lean 4's kernel `decide` via depth-18 `sumCubeStateNat` (`isoCert_nat_sums`, `tempCert_nat_sums`), proving:
     - `cubeBlockLoad_lt_one_isotropic`: `0 ≤ cubeBlockLoad β 12 ≤ 985 / 1000 < 1` for all `β ∈ (0, 59/200]`;
     - `cubeBlockLoad_lt_one_temporal`: `0 ≤ cubeBlockLoad β 8 ≤ 999 / 1000 < 1` for all `β ∈ (0, 37/100]`.
4. **Overlapping Symmetric `BlockGlauberW1System` Uniform `L²` Spectral Gap (§4):**
   - `BlockGlauberW1System.block_glauber_w1_poincare_uniform` lifts any overlapping block-Glauber $W_1$ contraction `∑_d aggC e d * v d ≤ γ * v e` (`γ < 1`) with exact cover multiplicity `m` and local block Poincaré floor `ρB` into a **volume-independent** `L²` Poincaré inequality `S.var x ≤ (1 / (S.ρB * (1 - γ))) * ∑_e (S.gNorm e x)²`.
5. **Exact Literal 4D Torus 3D-Cube Covering Combinatorics & Master Theorems (§5):**
   - Directly on literal `Link4 L T` (`L, T ≥ 2`):
     - `cubeLinks4Explicit_card`: every 3D unit cube `Q = (x, ν)` has **exactly `12` links**;
     - `cubeLinks4Explicit_cover_mult_12`: every link `e : Link4 L T` lies in **exactly `12`** 3D unit cubes (isotropic);
     - `cubeLinks4Explicit_spatial_mult_4`: every spatial link `(y, μ)` (`μ ≠ 3`) lies in **exactly `4`** spatial 3D unit cubes (temporal gauge);
     - `wilson4D_su2_cube_poincare_uniform`: uniform-in-volume `L²` Poincaré gap for isotropic 4D `SU(2)` on `0 < β ≤ 59/200`;
     - `temporal_gauge_4d_su2_cube_poincare_uniform`: uniform-in-volume `L²` Poincaré gap for temporal-gauge 4D `SU(2)` on `0 < β ≤ 37/100`;
     - `su2_cube_record_hierarchy_and_gate1`: strict record hierarchy `√3/9 < 2/9 < 1/4 < 51/200 < 2/7 < 59/200`, `√3/7 < 2/7 < 1/3 < 17/50 < 37/100`, and exact Gate-1 `4D U(1)` separation.

---

## 2. Gate-8 Radical Honesty

- **Unconditionally proved:** The exact 12-link 3D-cube combinatorial cover on literal 4D tori `L³ × T` (`L, T ≥ 2`), the elementary Mayer contraction loads `< 1` on `(0, 59/200]` (isotropic) and `(0, 37/100]` (temporal gauge), and the uniform-in-volume `L²` Poincaré gap theorem for any `BlockGlauberW1System` realizing the cube conditional expectation operators with row-sum bound `cubeBlockLoad β d_ext` and local block Poincaré floor `cubeBlockPoincareFloor β`.
- **Not claimed:** This pushes the strong-coupling Dobrushin–Shlosman frontier up to `0.295` (isotropic) and `0.370` (temporal gauge), which remains strictly below the intermediate crossover window (`β ≈ 2.25`) and the UV small-field regime (`β ≳ 3.8`). The full Clay 4D Yang–Mills Millennium Problem remains open.

---

## 3. Reproducibility & Verification

```bash
LEAN_NUM_THREADS=1 lake build Res_ym_su2_cube_dobrushin
python3 results/ym-su2-cube-dobrushin/scripts/verify_cube_dobrushin.py
```
