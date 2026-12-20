> Historical integration record. Use the [current catalogue](../../../ym/readme.md) and [check registry](../../../checks/targets.tsv) for active paths and commands.

# PR Integration Playbook — 7-Agent Yang–Mills Mass Gap Campaign

Base commit: `2ff9a74` (`gromov-conjectures`, `origin/main`).
All 7 agents operate in pairwise-disjoint directories with **zero edits** to shared files (`checks/targets.tsv`, `lakefile.toml`, `readme.md`, `ym/readme.md`, `ym/lean/ym_mass_gap/final.lean`) during the overnight run.

---

## 1. Exact Disjoint Ownership & Verification Map

| Merge Order | Agent | Module | Directory | Pre-Merge Check Command |
|---|---|---|---|---|
| **1** | Agent 4 (Cloud Neon #3) | `ym_mass_gap.general_group` | `ym/lean/ym_mass_gap/general_group` | `./checks/run.sh ym_mass_gap.general_group ym/lean/ym_mass_gap/general_group here` |
| **2** | Agent 5 (Cloud Neon #4) | `ym_mass_gap.continuum_bridge` | `ym/lean/ym_mass_gap/continuum_bridge` | `./checks/run.sh ym_mass_gap.continuum_bridge ym/lean/ym_mass_gap/continuum_bridge here` |
| **3** | Agent 2 (Cloud Neon #1) | `gromov.quantum.gaussian_bridge_analytic` | `quantum/lean/gromov/quantum/gaussian_bridge_analytic` | `./checks/run.sh gromov.quantum.gaussian_bridge_analytic quantum/lean/gromov/quantum/gaussian_bridge_analytic here` |
| **4** | Agent 6 (Cloud Neon #5) | `gromov.quantum.rigidity_feedback` | `quantum/lean/gromov/quantum/rigidity_feedback` | `./checks/run.sh gromov.quantum.rigidity_feedback quantum/lean/gromov/quantum/rigidity_feedback here` |
| **5** | Agent 3 (Cloud Neon #2) | `ym_mass_gap.rotation_shear` | `ym/lean/ym_mass_gap/rotation_shear` | `./checks/run.sh ym_mass_gap.rotation_shear ym/lean/ym_mass_gap/rotation_shear here` |
| **6** | Agent 1 (Claude Fable 5.2) | `ym_mass_gap.strip_response` | `ym/lean/ym_mass_gap/strip_response` | `./checks/run.sh ym_mass_gap.strip_response ym/lean/ym_mass_gap/strip_response here` |
| **7** | Agent 7 (Local Neon #0) | `ym_mass_gap.master_assembly` | `ym/lean/ym_mass_gap/master_assembly` | `./checks/run.sh ym_mass_gap.master_assembly ym/lean/ym_mass_gap/master_assembly here` |

**Why this exact merge order?**
- **Agents 4 & 5 first** establish the shared foundations needed by *every* route: general compact simple `Gauge` + faithful actions (`SO(3)`, `SU(3)`, general `G`) and the `OSContinuumInput → Theory R` / `Torus.Match` / `Torus.Cubes` continuum bridge.
- **Agents 2 & 6 next** land the `quantum/` analytic engines (genuine Euclidean/Lie-group Gaussian & susceptibility bridge, plus sharp convex `FluxPair`, trace-feedback ODE, and `softening`/`infrared` theorems).
- **Agents 3 & 1 next** land the flagship Route 2 (`rotation_shear`) and Route 1 (`strip_response`) dynamical theorems.
- **Agent 7 last** writes the thin adapter file `ym/lean/ym_mass_gap/master_assembly/adapters.lean` instantiating `MasterClayRoute` and runs the final integration & full-repo audit.

---

## 2. Pre-Merge Hygiene Gate (Run on EVERY Incoming PR Before Merging)

1. **Disjoint-path audit** (`git diff --name-only 2ff9a74...PR_HEAD`):
   - Reject or strip any accidental edits to `checks/targets.tsv`, `lakefile.toml`, `readme.md`, `ym/readme.md`, `final.lean`, or another agent's directory.
2. **Zero-escape grep** across the PR's new `.lean` files:
   ```sh
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' <PR_DIR> <PR_ROOT_FILE>
   ```
   Must return **0** matches (ignoring comments).
3. **Anti-tautology review** of `<PR_DIR>/statement_audit.lean` and `<PR_DIR>/PR_CONTRACT.md`:
   - Confirm no theorem assumes a contraction or spectral gap equivalent to its conclusion.
   - Verify any counterexamples (`U(1)`, adjoint action, free massless Maxwell/scalar) are explicitly documented and respected.
4. **4-kernel paranoid verification** (strictly serialized — never run concurrent `lake build` calls):
   ```sh
   ./checks/run.sh <MODULE> <DIR> here
   ```
   Must exit `0` with zero warnings (`-DwarningAsError=true`), axioms `⊆ {propext, Classical.choice, Quot.sound}`, and `lake check --from-export ... --paranoid` green.

---

## 3. Exact `checks/targets.tsv` Additions (Integrator Only — Merge Phase)

After merging all verified PRs cleanly, add the verified entries in alphabetical order to `checks/targets.tsv`:

```tsv
continuum-bridge	ym_mass_gap.continuum_bridge	ym/lean/ym_mass_gap/continuum_bridge	here
gaussian-bridge-analytic	gromov.quantum.gaussian_bridge_analytic	quantum/lean/gromov/quantum/gaussian_bridge_analytic	here
general-group	ym_mass_gap.general_group	ym/lean/ym_mass_gap/general_group	here
master-assembly	ym_mass_gap.master_assembly	ym/lean/ym_mass_gap/master_assembly	here
rigidity-feedback	gromov.quantum.rigidity_feedback	quantum/lean/gromov/quantum/rigidity_feedback	here
rotation-shear	ym_mass_gap.rotation_shear	ym/lean/ym_mass_gap/rotation_shear	here
strip-response	ym_mass_gap.strip_response	ym/lean/ym_mass_gap/strip_response	here
```

---

## 4. Adapter Mapping into `master_assembly/contracts.lean` & `slab_to_final.lean`

During integration, create `ym/lean/ym_mass_gap/master_assembly/adapters.lean` mapping each agent's exported theorems from `PR_CONTRACT.md` into the pre-frozen contract structures:

| Target Contract in `master_assembly` | Upstream Agent Modules | Target `Final` Endpoint |
|---|---|---|
| `Route1StripContract g R` | Agent 1 (`S.Stable` complex strip) + Agent 4 (faithful `Action g.G`) + Agent 5 (`Torus.Match` + `Theory R`) | `Final.from_strip` → `Final.Problem` |
| `Route1PathsContract g R` | Agent 1 (bulk-transition-free `Torus.Blocked` path) + Agent 4 + Agent 5 (`Torus.Match`) | `Final.from_paths` → `Final.Problem` |
| `Route1BoxesContract g R` | Agent 1 (ladder `b_k → ∞`) + Agent 2 (`3L → L` susceptibility bound) + Agent 4 (faithful calibration) + Agent 5 (`Torus.Match`) | `Final.from_boxes` → `Final.Problem` |
| `Route1CubesContract g R` | Agent 1/4 (passed boxes) + Agent 5 (`Torus.Cubes` periodic-limit theorem) | `Final.from_cubes` → `Final.Problem` |
| `Route2ShearContract g R` | Agent 3 (`rotation_shear`: `AxisContinuum.Family` + `Axis.SmallMean`) + Agent 5 (`OSContinuumInput → Theory R`) | `Final.from_shear` → `Final.Problem` |
| `Route2FlexibilityContract g R` | Agent 3 (critical spacing window) + Agent 6 (`FluxPair` + trace-feedback ODE + `infrared` virial bounds) + Agent 4 (`C_A(g) > 0`) + Agent 5 (`Theory R`) | `Final.from_flexibility` → `Final.Problem` |
| `Route2ReturnsContract g R` | Agent 3 (`SelfRotor.Drops`) + Agent 6 (`rigidity_feedback`) + Agent 5 (`Theory R`) | `Final.from_returns` → `Final.Problem` |
| `Route3BirkhoffContract g R` / `Route3SubslabContract g R` | Agent 7 (`birkhoff.lean`, `wilson_slab.lean`, `wall_contraction.lean`, `slab_to_final.lean`) + Agent 4 (faithful `Action g.G`) + Agent 5 (`Torus.Match` / `Torus.Cubes`) | `from_birkhoff_slabs` / `from_birkhoff_cubes` → `Final.Problem` |

Because **`master_clay_problem_of_three_routes`** is a per-group disjunction, even **mixed-route** coverage (e.g., Route 1 for `SU(N)`, Route 2 for exceptional centerless `G₂/F₄/E₈`, or Route 3 for any group with uniform coarse sub-slab overlap `D₀ < ∞`) closes `Final.Problem tables ∧ ContinuumTarget.AllGroups tables` completely!

---

## 5. What Agent 7 Delivered Unconditionally in `master_assembly`

1. **Three-Route Master Clay Contracts (`contracts.lean`, `slab_to_final.lean`)**:
   - All 9 contract structures + `master_clay_problem_of_any_route` + `master_clay_problem_of_three_routes` unconditionally discharging `Nonempty Gauge` via `ContinuumTarget.su2Gauge`.
2. **Measure-Theoretic Birkhoff–Hopf Engine (`birkhoff.lean`)**:
   - `birkhoff_measure_contraction`, `birkhoff_iter_contraction`, `birkhoff_chain_contraction`, `birkhoff_subslab_contraction` on arbitrary compact probability spaces `(X, μ)`.
   - `two_box_defect_le_projDiam`: universal integral proof of `2 log hs(S) - log hs(block S) ≤ D` (zero spectral assumptions).
   - `symm_involution_flux_ratio_le_tanh_sq` and `birkhoff_eigenvalue_contraction` (`|lam| ≤ tanh(D/4) * l`).
3. **Explicit All-`β` Wilson Contraction & Vortex Bounds (`wilson_slab.lean`, `wall_contraction.lean`)**:
   - `torus_kern_projDiam` (`6 * |V| * ΔE`, with spatial plaquettes and link/Higgs terms cancelling identically) → `torus_test_of_slab_projDiam`, `torus_test_of_subslab_projDiam`, `torus_strong_coupling_test` for every compact group `G`.
   - **`wilson4D_vortexRatio_le_tanh_all_beta`**: `Strings.wilsonVortexRatio m M β ≤ Real.tanh (4 * m^2 * |β|) < 1` for **all `m, M ≥ 1` and all `β : ℝ`**, directly resolving the open remark in `ym/readme.md` for `strings/bridge.lean#L614` (`wilson4D_periodic_vs_neutral_explicit_all_beta`, `wilson4D_joint_explicit_all_beta`).
   - **`wilson_all_beta_finite_box_transferGap` & `wilson_all_beta_finite_box_fluxSectorGap`**: unconditional all-`β > 0` finite-box `TransferGap` and `SelectedSectorGap` on genuine 4D `SU(2)` `VolumeGap.wilsonPhysTransfer a b c β` with mass rate `-log(tanh(3 a b c β)) / a_time > 0`.
   - **`wilsonKernel_centerTwist_flux_ratio`**: doubly-exponential-in-`M` decay of the `ℤ₂³` center-twist odd/even ratio at every `β : ℝ`.
   - **`measure_cross_ratio_to_marginal_ratio` & `measure_centered_corr_of_projDiam`**: lifts `walls.md` §7 to compact probability spaces.
4. **Exact Remaining Frontier for Route 3 (Center-Independent)**:
   - Replacing the volume-dependent single-step diameter `6 |V| ΔE` by a **spatial-volume-uniform coarse sub-slab projective diameter `D₀ < ∞`** (`Route3SubslabContract.overlap`) along the physical running coupling, paired with continuum matching (`Torus.Match` / `Torus.Cubes` from Agent 5).

---

## 6. Final Full-Repo Verification Sequence (Post-Merge)

Run strictly sequentially after all adapters are wired:
```sh
./verify.sh general-group
./verify.sh continuum-bridge
./verify.sh gaussian-bridge-analytic
./verify.sh rigidity-feedback
./verify.sh rotation-shear
./verify.sh strip-response
./verify.sh master-assembly
./verify.sh ym-final
./verify.sh ym-torus
./verify.sh integration
```
Then mirror `/Users/adam/code/gromov-conjectures/` → `/Users/adam/Other/spacelab/math/` (excluding `.git`, `.lake`, `.scratch`, `__pycache__`, `.DS_Store`, `.venv`) and confirm `diff -rq` reports 100% identical.

---

## 7. Live PR Audit Ledger & Fable 5.2 (`strip_response`) Support Modules

### Incoming Cloud PR Audits
- **PR #23 (`origin/neon/rotation-shear`, Agent 3):** Audited in `PR23_REVIEW.md`. **Verdict: Request revision before merge** (strong `critical_window.lean` + `two_mode_witness.lean` + `geometry.lean` + `freeScalarSpectrum`, but 4 concrete gaps in `contraction.lean`, `spectral_sum_rule.lean`, `falsification.lean`, and `critical_window.lean`'s `hsurplus`).
- **PR #24 (`origin/neon/continuum-bridge`, Agent 5):** Audited in `PR24_REVIEW.md`. **Verdict: APPROVE — ready to merge.** Clean 4-kernel-verified 4,613-line delivery covering Laplace uniqueness (`os_spectral.lean`), `OSContinuumInput → ContinuumTarget.Theory` (`os_input.lean`), pure-Fubini fourfold span lifting (`periodic_bridge.lean` → `Final.from_cubes` & `Final.from_boxes`), and clustering phase-variance collapse (`phase_selection.lean` → `Final.thermal_floor` & `Final.from_thermal`).

### Disjoint Support Modules Built for Fable 5.2 (`strip_response`)
All three live strictly inside `ym/lean/ym_mass_gap/master_assembly/` (zero conflict with `strip_response/`):

1. **`variance_shield.lean` → upgrades `strip_response/guard.lean`:**
   - `VarianceShield.energyMean` is definitionally identical to `StripResponse.meanEnergy`.
   - `VarianceShield.partition_norm_ge_var` & `reading_slope_of_real_var` convert purely real-axis variance (`energyVar`) and reading bounds into zero-free complex discs of radius `ρ ~ 1 / √energyVar ~ L⁻²` (strictly dominating `guard.lean`'s `L^∞` radius `1 / (200 load) ~ L⁻⁴` by `energyVar_le_sq_load`).
   - `VarianceShield.reading_second_deriv` supplies `R_k''(b) = 81 Var_L(b) - Var_{3L}(b)`.
2. **`su2_schwinger_dyson.lean` → feeds `strip_response/energy.lean` (`su2_lukewarm`):**
   - Pure left-Haar infinitesimal derivation of `su2_4d_link_schwinger_dyson`, `su2_4d_mean_eq_transverse` (`18 mean = β Δ_n`), uniform all-`β`, all-volume non-freezing floor `1/(4β + 1) ≤ 1 - mean n β`, 1-link `dim SU(2) = 3` vs. `dim U(1) = 1` contrast, and exact response formula `response n β = 27 β n⁴ (Δ_n(β) - Δ_{3n}(β))`.
3. **`su2_faithful_calibration.lean` → resolves `strip_response/endpoint.lean` faithful-action gap:**
   - Proves `su2Fund_sized : Nonempty (Torus.Sized su2Fund (Torus.haar su2Gauge.G))`, `su2Mixed_sized` (entire Bhanot–Creutz fundamental–adjoint plane `c ≥ 0`), and `su2_sized : Nonempty (Torus.Sized (Torus.su2 1) su2Haar)`, directly feeding `StripResponse.from_corridor`, `from_energy`, and `from_guard` without the center-blind `SO(3)` adjoint bulk transition.
   - `su2Fund_reached_of_lukewarm` wires `ThermalBridge.Wilson.response` in `[1/2000, 3/2000]` directly into `Torus.Calibration su2Fund (Torus.haar su2Gauge.G)` (`C.b → ∞`) and `Final.from_boxes`.
