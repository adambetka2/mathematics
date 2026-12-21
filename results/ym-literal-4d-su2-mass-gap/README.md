# Literal 4D `SU(2)` Yang–Mills Strong-Coupling Mass Gap (`16×` / `20.57×` / `22.32×` Past `1/72`)

A **100% pure-Lean 4, zero-external-software, zero-abstract-hypothesis** library ([`lean/ym_literal_4d.lean`](lean/ym_literal_4d.lean), library `Res_ym_literal_4d_su2_mass_gap`, namespace `Results.YMLiteral4DSU2`) upgrading the repository's genuine literal 4D `SU(2)` Wilson lattice mass gap directly on the untouched core definitions:

- `YMMassGap.SU2`, `YMMassGap.su2Haar`, `wilsonAction4`, `wilsonExpect4`, `wilsonCov4`,
- `wilsonPartitionRect`, `meanRect`, `rectDefect`,
- `wilsonPhysTransfer n n n β`, `wilsonPhysVac n n n β`, `wilsonTopEig n n n β`, `fluxSector n n n e`,
- `TransferGap`, `SelectedSectorGap`, and `DiscreteOSSystem` (`wilson4DInfiniteOS`).

Every headline theorem below takes **zero** abstract `GlauberW1System` / `BlockGlauberW1System` / `C¹` / additive-observable hypotheses, uses **zero** Python/C/numerical solvers, contains **zero** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, passes `lake env lean -DwarningAsError=true` with exit code `0`, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Verified Zero-Hypothesis Literal 4D `SU(2)` Mass-Gap Records

| Literal 4D `SU(2)` Result | Coupling Range | Improvement vs. `1/72 ≈ 0.01389` | Literal Target Statements | Module |
| :--- | :--- | ---: | :--- | :--- |
| **Previous literal baseline** (`wilson4_d.lean`, `strong_coupling.lean`) | `0 < β < 1/72` (`≈ 0.01389`) | `1.00×` | `wilson4D_mass_gap`, `wilson_volume_gap`, `wilson_fluxSector_gap` | `ym_mass_gap.lattice.wilson4_d` |
| **Isotropic single-link chordal `W₁`** (zero gauge fixing) | **`0 < β < 2/9`** (`≈ 0.22222`) | **`16.00×`** | `wilson4D_chordal_decay_2_9`, `wilson4D_measurable_decay_2_9`, `wilson4D_infinite_volume_exists_2_9`, `wilson4D_mass_gap_2_9`, `wilson_volume_gap_2_9`, `wilson_fluxSector_gap_2_9` | [`literal_single_link_gap.lean`](lean/ym_literal_4d/literal_single_link_gap.lean) |
| **Exact temporal-gauge single-link** (zero gauge-fixing caveat in final theorems) | **`0 ≤ β < 2/7`** (`≈ 0.28571`) | **`20.57×`** | `wilson_strong_coupling_defect_2_7`, `wilson_strong_coupling_pressure_2_7`, `wilson_volume_gap_2_7`, `wilson_fluxSector_gap_2_7` | [`literal_single_link_gap.lean`](lean/ym_literal_4d/literal_single_link_gap.lean) |
| **Exact non-additive 4-link spatial-plaquette block** (zero gauge-fixing caveat, zero additive-observable restriction) | **`0 ≤ β ≤ 31/100`** (`= 0.31000`) | **`22.32×`** | `wilson_strong_coupling_defect_31_100`, **`wilson_volume_gap_31_100`**, **`wilson_fluxSector_gap_31_100`** | [`literal_plaq_block_gap.lean`](lean/ym_literal_4d/literal_plaq_block_gap.lean) |

---

## 2. Module Map (`lean/ym_literal_4d/`)

1. **[`su2_w1_lip.lean`](lean/ym_literal_4d/su2_w1_lip.lean):**
   - Proves the sharp all-angle `1/4` chordal `W₁` Boltzmann transport bound directly on literal `su2Haar` for **every** chordal `L`-Lipschitz function `f : SU2 → ℝ` with **zero `C¹` hypothesis** (`su2_boltzmann_chordal_lipschitz_quarter_of_lip`), plus the bounded measurable TV bound (`su2_boltzmann_tv_measurable_le`) used for 1-sweep regularization.
2. **[`temporal_gauge_and_blocks.lean`](lean/ym_literal_4d/temporal_gauge_and_blocks.lean):**
   - Proves the exact Haar temporal-gauge reduction on periodic 4D tori (`wilsonPartition4_eq_temporalGaugePartition`, `wilsonExpect4_eq_temporalGaugeExpect`, `wilsonCov4_eq_temporalGaugeCov`), exact bulk neighbor count `≤ 14` (`tempBulk_incident_plaq_link_sum_le_14`), literal block conditional expectation `blockCond`, the general finite-graph chordal block/single-link Dobrushin engine (`block_dobrushin_chordal_boundary_comparison`, `block_dobrushin_chordal_cov_exp_decay`), and 1-sweep measurable-to-chordal-Lipschitz regularization (`single_sweep_regularize_chordalLip`).
3. **[`plaq_nonadditive_cert.lean`](lean/ym_literal_4d/plaq_nonadditive_cert.lean):**
   - Pure rational monotonicity and endpoint certification (`plaqNonAddLoadL2_temporal_lt`): certifies `plaqNonAddLoadL2 β 11 5 ≤ 995 / 1000 < 1` for all `0 < β ≤ 31/100` (`22.32×` past `1/72`).
4. **[`plaq_marginal_literal.lean`](lean/ym_literal_4d/plaq_marginal_literal.lean):**
   - Proves the exact 1-link marginal density perturbation bound `literal_plaq_marginal_ratio_le` directly on literal `su2Haar` by integrating out 3 links of a 4-link `SU(2)` plaquette (`plaq3Weight`).
5. **[`plaq4_nonadditive_kernel.lean`](lean/ym_literal_4d/plaq4_nonadditive_kernel.lean):**
   - Proves the exact non-additive 4-link plaquette sensitivity theorem `plaq4_nonadditive_sensitivity_le` directly on `su2Haar⁴` for **every** non-additive chordal-Lipschitz observable `F : SU2⁴ → ℝ` (no additive restriction, no `C¹` hypothesis, no abstract `BlockGlauberW1System`).
6. **[`literal_single_link_gap.lean`](lean/ym_literal_4d/literal_single_link_gap.lean):**
   - Wires Modules 1–2 directly to the `16.0×` isotropic (`0 < β < 2/9`, including `wilson4DInfiniteOS_2_9`, `wilson4D_mass_gap_2_9`, `wilson_volume_gap_2_9`, `wilson_fluxSector_gap_2_9`) and `20.57×` temporal-gauge (`0 ≤ β < 2/7`, `wilson_volume_gap_2_7`, `wilson_fluxSector_gap_2_7`) literal mass-gap theorems.
7. **[`literal_plaq_block_gap.lean`](lean/ym_literal_4d/literal_plaq_block_gap.lean):**
   - Wires Modules 2–5 via exact 4-slot rotational symmetry on `Fin 4 → SU2`, exact spatial-plaquette non-co-occurrence (`3 ≤ L`), exact `M = 5` external staple norm and `d_ext ≤ 11` external link count, and the spatially-periodic temporal slab `wilsonTempSlabExpect` directly to **`wilson_volume_gap_31_100`** (`TransferGap (wilsonPhysTransfer n n n β)`) and **`wilson_fluxSector_gap_31_100`** (`SelectedSectorGap`) for all `0 ≤ β ≤ 31/100`.
8. **[`ym_literal_4d.lean`](lean/ym_literal_4d.lean):**
   - Root barrel module re-exporting all 7 submodules.

---

## 3. Honest Audit: What Was Previously Conditional vs. Now Unconditionally Literal

Prior strong-coupling libraries in this repo left specific structural gaps between their abstract inequalities and the literal 4D `SU(2)` Wilson transfer operator `wilsonPhysTransfer`:

| Prior Gap / Limitation | Where It Lived | Resolution in `ym-literal-4d-su2-mass-gap` |
| :--- | :--- | :--- |
| Literal `wilsonPhysTransfer` & `wilson4DInfiniteOS` stopped at `β < 1/72` | `ym/lean/ym_mass_gap/lattice/wilson4_d.lean`, `volume_gap/strong_coupling.lean` | Upgraded directly on literal `wilsonPhysTransfer` to `2/9` (`16×`), `2/7` (`20.57×`), and **`31/100 = 0.310` (`22.32×`)**, and literal `wilson4DInfiniteOS` to `2/9` (`16×`). |
| `C¹` hypothesis on single-link chordal `W₁` (`1/4` only on `B⁴` radial profile) | `ym/lean/ym_mass_gap/nonabelian_rigidity/su2_chordal_w1.lean`, `wasserstein_su2_bessel_push.lean` | Removed completely in `su2_boltzmann_chordal_lipschitz_quarter_of_lip` (holds for ALL chordal Lipschitz `f : SU2 → ℝ` directly on `su2Haar`). |
| Abstract `GlauberW1System` / `BlockGlauberW1System` & additive-observable block bounds | `results/ym-su2-plaquette-dobrushin/`, `results/ym-su2-cube-dobrushin/` | READMEs corrected to state exact abstract scope; replaced here by literal `blockCond` + exact non-additive 4-link sensitivity (`plaq4_nonadditive_sensitivity_le`) wired directly to `wilsonPhysTransfer` on `0 ≤ β ≤ 31/100`. |
| Unconnected external scripts (C/Python numerical probes in UV/crossover modules) | `results/ym-dual-thomson-1loop-af/`, `ym/data/` | Zero external software used anywhere in `ym-literal-4d-su2-mass-gap`; every number and integral is checked purely by the Lean 4 kernel. |

**Not claimed:** `0 ≤ β ≤ 31/100` is a strong-coupling lattice mass-gap threshold (`22.32×` above `1/72`), far below the 4D `SU(2)` crossover (`β ≈ 2.25`) and continuum limit (`β → ∞`). The Clay 4D Yang–Mills Millennium Problem remains open.

---

## 4. Verification

```bash
LEAN_NUM_THREADS=1 lake build Res_ym_literal_4d_su2_mass_gap
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true results/ym-literal-4d-su2-mass-gap/lean/ym_literal_4d.lean
```
