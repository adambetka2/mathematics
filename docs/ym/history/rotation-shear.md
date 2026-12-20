> Historical integration record. Use the [current catalogue](../../../ym/readme.md) and [check registry](../../../checks/targets.tsv) for active paths and commands.

# PR Contract — `ym_mass_gap.rotation_shear` (Independent Attack Route 2: Quantum Rigidity & Flexibility)

- **Branch**: `neon/rotation-shear` (branched from `main` at `2ff9a74b2937d5c0d9568afd03dc26e5ec6252b1`)
- **Owned files (strict disjoint ownership — zero edits outside this scope)**:
  - `ym/lean/ym_mass_gap/rotation_shear.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/geometry.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/shear_engine.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/contraction.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/spectral_sum_rule.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/critical_window.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/two_mode_witness.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/noncircular_bridge.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/falsification.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/statement_audit.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/audit.lean`
  - `ym/notes/history/rotation-shear.md`
- **No shared files modified**: `checks/targets.tsv`, `lakefile.toml`, `readme.md`, `ym/readme.md`, `ym/lean/ym_mass_gap/final.lean`, and all existing modules are untouched.

## `checks/targets.tsv` Integration Entry (1 line, tab-separated)

```tsv
rotation-shear	ym_mass_gap.rotation_shear	ym/lean/ym_mass_gap/rotation_shear	here
```

---

## 1. Main Verified Signatures Wired to `Final`

### 1A. First-Principles Rotation-Shear Contraction Engine → `Final.from_shear`
(`geometry.lean`, `shear_engine.lean`, `contraction.lean`)

Exact constants (`ym/notes/rotation.md` §§2–5, eqs. (55)–(63)):
- `K_rot = 8^4 * (4 * π^2 / 3)`
- `lam_rot = (3 / (2 * π)) * √(13 / 2)`
- `contractionConst A O D = 16 * K_rot * min A (√(lam_rot * O * (3 * O + D)))`
- `dyadicScale ℓ j = 2 * ℓ * 8^j`

Verified geometric & vector-space tensor identities (`geometry.lean`):
- `K_rot_mul_leaf_lam`: `K_rot * 16 ^ 2 * lam_rot = 8 ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi)`
- `diagonal_transport_identity` & `tensorBilin_orthonormal_seminorm_bound`: in ANY real vector space `V`, for any symmetric 4×4 tensor `T` and orthonormal `p, q ∈ ℝ⁴`, the trace drops out identically (`∑ c_i T_{ii} = ∑ w_{ik} (T_{ii} - T_{kk})`, `∑ w_{ik} = (1/2) ∑ |c_i|`), yielding `z(T(p, q)) ≤ √(13/2) · M` (`rotation.md` eq. (60)).
- `tensorBilin_rotFlux_eq` & `tensorBilin_rotFlux_seminorm_le`: exact coordinate-plane rotation-flux identity `T(n, ω₁₂ n) = (n₀² − n₁²) T₀₁ − (2 n₀ n₁) D₀₁ + (n₀ n₂) T₁₂ − (n₁ n₂) T₀₂ + (n₀ n₃) T₁₃ − (n₁ n₃) T₀₃` (`rotation.md` eq. (61)).
- Explicit 3-variable Hopf `S³` parameterization `hopf t φ ψ` (`hopf_unit`, `sphere3Integral`):
  - `hopf_sphere3_volume`: `∫_{S³} 1 dΩ = 2π²`
  - `hopf_rotVec12_norm_integral`: `∫_{S³} ‖ω₁₂ n‖ dΩ = 4π²/3` (`rotation.md` eq. (59))
  - `hopf_rotFluxMajorant_integral`: `∫_{S³} rotFluxMajorant O D n dΩ = 2π(3 O + D)`
  - `hopf_rotFlux_seminorm_integral_le`: `∫_{S³} z(T(n, ω₁₂ n)) dΩ ≤ 2π(3 O + D)`
- `cell_bracketing_clearance`: 1D cell-bracketing shift `s` giving clearance `≥ 1/4` from every seam `s + k` (`k ∈ ℤ`), exceeding every depth-`j` subtree radius `< 1/7` by `3/28`.

First-principles analytic mechanisms proved WITHOUT external axioms (`shear_engine.lean`):
- `sector_T_opNorm_le_one` & `sector_paddedOp_opNorm_mono`: proves `‖S.T t‖ ≤ 1` and derives scale-4 heat-padding monotonicity `‖paddedOpComplex S.T S₀ L₂‖ ≤ (L₂ / L₁)⁴ ‖paddedOpComplex S.T S₀ L₁‖` on EVERY continuum `Sector H`.
- `tree_option1_exact`, `tree_option2_exact`, `tree_min_bound`: exact depth-`j` binary-tree equivalence of BOTH Option 1 and Option 2 with `K_rot⁻¹ · contractionConst(A, O, D)^(2^j)`.
- `character_pointwise_of_full_support` (`rotation.md` §5, `shear.md` §4 eq. (17)): full-support `IsOpenPosMeasure` character extraction `(Z m a)^(1/(4m)) ≤ C` for EVERY character `a`.
- `symmetric_even_power_norm_le` & `opNorm_le_of_even_powers_dense` (`shear.md` §3 eq. (13)): transverse-reflection spectral-radius theorem `⟪x, U^(2n) x⟫² ≤ q^(4n) C_x` on dense `D` ⇒ `‖U‖ ≤ q`.
- `eigenvalue_trace_pow_le`, `torus_extension_fifteen_sixteenths`, `rank_one_cut_ratio_ge` (`shear.md` §8 eq. (22)), and gapped converse `gapped_paddedOp_opNorm_le` / `gapped_paddedOp_tendsto_zero` (`‖U_L‖ ≤ L⁴ e^{-m L} ‖S₀‖ → 0`).

Wired continuum mass-gap & converse theorems (`contraction.lean`, calling `YMMassGap.Final.from_shear` directly):
```lean
theorem YMMassGap.RotationShear.mass_gap_of_semigroup_character_tree
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : AxisContinuum.Family Q) (S₀ : Q.H →L[ℂ] Q.H)
    {ℓ L₀ A O D : ℝ} (hℓ : 0 < ℓ) (hL₀ : 0 < L₀)
    (hA : 0 ≤ A) (hO : 0 ≤ O) (hD : 0 ≤ D)
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : MeasureTheory.Measure α} [μ.IsOpenPosMeasure] (a₀ : α)
    (Z : ℕ → ℕ → α → ℝ) ... (U_real : ℕ → Q.H →L[ℝ] Q.H) ...
    (hb : contractionConst A O D < 1) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m)

theorem YMMassGap.RotationShear.mass_gap_of_rotation_shear_contraction
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q) (hb : contractionConst S.A S.O S.D < 1) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m)

theorem YMMassGap.RotationShear.mass_gap_of_rotation_pair_trigger
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q)
    (hpair : S.O * (3 * S.O + S.D) < 1 / (lam_rot * (16 * K_rot) ^ 2)) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m)

theorem YMMassGap.RotationShear.gapped_theory_padded_shear_smallMean
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (hmass : Q.Massive) (S₀ : Q.H →L[ℂ] Q.H)
    (hvac_r : S₀ Q.sector.Ω = 0) (hvac_l : ∀ x : Q.H, inner ℂ Q.sector.Ω (S₀ x) = 0)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    Tendsto (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
    Axis.SmallMean (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖)
```

### 1B. 4D Källén–Lehmann Stress-Tensor Sum Rules & Direct `Theory R` Trace-Anomaly Detector
(`spectral_sum_rule.lean`)

Exact Ward-conserved decomposition `klKernel ρ₂ ρ₀ q = ρ₂ * spin2Tensor q + ρ₀ * spin0Tensor q`, direct `Theory R` Wightman/detector theorems, and massive vs. massless Euclidean Laplace dichotomy:
```lean
theorem YMMassGap.RotationShear.klKernel_ward (ρ₂ ρ₀ : ℝ) (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * klKernel ρ₂ ρ₀ q μ ν ρ σ = 0

theorem YMMassGap.RotationShear.klKernel_axis_channel_identity (ρ₂ ρ₀ E p : ℝ) :
    9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 =
      12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 +
      E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p))

theorem YMMassGap.RotationShear.theory_exists_nonzero_trace_state
    {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∃ h : Test, Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0

theorem YMMassGap.RotationShear.theory_trace_detector_edge_bound
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {h : Test} (ht : Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0) :
    (∀ m : ℝ, Q.sector.HasGap m → m ≤ (Vacuum.detector Q.sector ht).edge) ∧
    ((Vacuum.detector Q.sector ht).edge = 0 → ¬ Q.Massive)

theorem YMMassGap.RotationShear.theory_stress_conserved_inner
    {g : Gauge} {R : Reference g} (Q : Theory R) (j : Index) (f : Test) (v w : Q.fields.D) :
    ∑ i : Index, (sign i : ℂ) *
        inner ℂ (v : Q.H) (Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.H) = 0

theorem YMMassGap.RotationShear.kl_laplace_massive_decay
    {μ : Measure ℝ} {m L₀ L : ℝ} (k : ℕ) (hm : 0 < m) (hL : L₀ ≤ L)
    (hsupp : ∀ᵐ s ∂μ, m ^ 2 ≤ s)
    (hint₀ : Integrable (fun s => s ^ k * Real.exp (-L₀ * Real.sqrt s)) μ) :
    ∫ s, s ^ k * Real.exp (-L * Real.sqrt s) ∂μ ≤
      Real.exp (-(L - L₀) * m) * ∫ s, s ^ k * Real.exp (-L₀ * Real.sqrt s) ∂μ

theorem YMMassGap.RotationShear.kl_laplace_massless_scale_invariant {L : ℝ} (hL : 0 < L) :
    (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080 / L ^ 8 ∧
    L ^ 8 * (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080
```

### 1C. Critical Spacing Window & Non-Circular Equal-Time Discharges → `Final.from_flexibility` & `Final.from_returns`
(`critical_window.lean`, `two_mode_witness.lean`, `noncircular_bridge.lean`)

Respects every spacing obstruction in `ym/lean/ym_mass_gap/vacuum/assembly/spacing.lean`, strictly generalizes `vacuum/recovery.lean`'s `F.Coherent` (`Family.coherent_toSemigroupPredictions_eq`), and discharges `Final.from_flexibility`, `Final.from_returns`, and volume-independent `from_local_magnetic_floor` directly from non-circular equal-time observables:
```lean
-- Complete 4-Regime Critical-Window Phase Diagram:
theorem YMMassGap.RotationShear.critical_window_phase_diagram
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) : ...

-- Non-Circular Discharge 1 (Cubic SU(2) Gauss/Bochner Geometry from vacuum/gauss.lean):
-- Controls ONLY -E.split.vacuum against (8/9) κ_n M_n and (22/15) κ_n² G.diagonal!
theorem YMMassGap.RotationShear.mass_gap_of_gauss_vacuum_control_semigroup_window ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m
theorem YMMassGap.RotationShear.mass_gap_of_gauss_vacuum_control_linear_window ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m
theorem YMMassGap.RotationShear.mass_gap_of_nonmeagre_gauss_vacuum_control ... :
    ∃! m : ℝ, Final.AtMass Q m

-- Non-Circular Discharge 2 (Volume-Independent Localized Magnetic Floor from Core.localFloor):
theorem YMMassGap.RotationShear.from_local_magnetic_floor ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m
theorem YMMassGap.RotationShear.mass_gap_of_local_magnetic_floor_semigroup_window ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m
theorem YMMassGap.RotationShear.mass_gap_of_local_magnetic_floor_linear_window ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m
theorem YMMassGap.RotationShear.mass_gap_of_nonmeagre_local_magnetic_floor ... :
    ∃! m : ℝ, Final.AtMass Q m

-- Non-Abelian vs. Abelian Contrast (MatrixValley + Infrared.Discriminating):
theorem YMMassGap.RotationShear.nonabelian_matrix_valley_vs_abelian_collapse ...
theorem YMMassGap.RotationShear.nonabelian_infrared_vs_abelian_curl ...
```
Nonvacuity & slope separation witness on the exact same 2-mode spectrum (`two_mode_witness.lean`):
- `twoModeSemigroupPrediction E₁ E₂ h1 h12 t` constructs an explicit 3D Hilbert `SemigroupPrediction` on `twoModeSpectrum E₁ E₂`.
- `twoMode_semigroup_vs_adversarial_slope` proves `(M − rate_semi h) / h → 0` while `(M − rate_adv h) / h → (second/D − M²)/2 > 0`.

---

## 2. Proven Falsification-First Counterexamples (`falsification.lean`)

All shear floors are **derived from explicit 4D Euclidean massless propagator calculus** (`freeProp4 x = 1 / (4π² |x|²)`, verified harmonic `laplacian_freeProp4_zero` for all `x ≠ 0`) and exact Wick contractions — NOT assumed as axioms:

### (a) Free Massless Maxwell (`U(1)`, traceless `T^μ_μ = 0`)
1. **Exact Feynman-gauge field covariance & shear two-point function (`maxwellFieldCov_timeSep`, `maxwellShearTwoPoint_exact`)**:
   - `⟨F_{0i}(L e₀) F_{0j}(0)⟩ = −δ_{ij} / (π² L⁴)`, `⟨F_{1i}(L e₀) F_{1j}(0)⟩ = +δ_{ij} / (π² L⁴)`, cross `= 0`
   - `maxwellShearTwoPoint d_A L = −2 d_A / (π⁴ L⁸)`, so `−L⁸ S_Maxwell(d_A, L) = 2 d_A / π⁴` identically.
2. **Derived rotation-shear floor (`maxwell_derived_shear_escapes_smallMean`, `maxwell_escapes_rotation_shear_contraction`)**:
   any `u(L) ≥ 0` obeying the OS bound `−L⁸ S_Maxwell(d_A, L) ≤ u(L)²` automatically satisfies `u(L) ≥ √(2 d_A / π⁴) > 1/10²⁵`, defeating `u(L₀ 2^j) → 0`, `Axis.SmallMean`, and `contractionConst < 1`.
3. **Trace anomaly failure (`maxwell_traceless_fails_traceLaw`)**: pure Belinfante stress tensor (`belinfantePlusTrace g 0`) has `T.trace f v = 0` and `¬ T.TraceLaw` (via `Stress.traceless_impossible`).
4. **Abelian bending collapse & gapless transverse dispersion (`maxwell_abelian_WVal_zero`, `maxwell_transverse_escapes_mass`)**: collinear `U(1) ⊂ SU(2)` configurations have `MatrixValley.WVal X = 0` (vs. `gauss9_W = 18 > 0`), and transverse plane waves obey `(1/2) ∑ (k_i e_j − k_j e_i)² = |k|²`, incompatible with any unscreened mass `M_eff > 0` as `k → 0⁺`.

### (b) Free Massless Scalar (`φ` in 4D)
1. **Exact canonical & conformal scalar shear two-point functions + CFT ratio 12 (`freeScalarShearTwoPoint_exact`)**:
   - Canonical scalar: `canonicalScalarShearTwoPoint L = −3 / (4 π⁴ L⁸)`
   - Conformal improved scalar: `improvedScalarShearTwoPoint L = −1 / (6 π⁴ L⁸)` (`−L⁸ S_conf(L) = 1 / (6 π⁴)`)
   - Exact 4D CFT central-charge ratio: `maxwellShearTwoPoint 1 L = 12 * improvedScalarShearTwoPoint L`.
2. **Derived conformal shear floor (`free_scalar_derived_shear_escapes_smallMean`, `free_scalar_escapes_rotation_shear_contraction`)**:
   any `u(L) ≥ 0` obeying `−L⁸ S_conf(L) ≤ u(L)²` automatically satisfies `u(L) ≥ √(1 / (6 π⁴)) > 1/10²⁵`, defeating `Axis.SmallMean` and `contractionConst < 1`.
3. **Conformal tracelessness (`free_scalar_improved_traceless`, `free_scalar_improved_trace_zero_on_shell`)**: the 4D Callan–Coleman–Jackiw improved stress tensor `Θ_{μν}` has exact trace `φ □φ`, vanishing identically on-shell (`□φ = 0`).
4. **Explicit gapless spectrum (`freeScalarSpectrum`, `freeScalarSpectrum_D`, `freeScalarSpectrum_moments`, `freeScalarSpectrum_escapes_flexibility_and_returns`, `gapless_probe_escapes_predictionTest`)**: `μ = volume|_{Ioi 0}` has `edge = 0`, `D(t) = 1/t`, `N(t) = 1/t²`, `M(t) = 1/t → 0`, fails `E.Survives δ` for all `δ > 0`, fails `SelfRotor.Drops K Δ` for all `Δ > 0`, and any `Vacuum.Family` containing a gapless probe (`edge = 0`) fails `F.PredictionTest p spacing δ` for every `p`, `spacing`, and `δ > 0`.

---

## 3. Exact Remaining Open Dynamical Inequalities on Continuum `T^E` Correlators

All geometric, tensor-flux, Hopf `S³`, semigroup padding, full-support character extraction, transverse-reflection spectral-radius, Källén–Lehmann, critical-window, and non-circular Gauss/magnetic bridge reductions are completely formalized with zero `sorry` and zero extra axioms. The remaining **open dynamical inputs** required to prove a continuum mass gap on a constructed 4D Yang–Mills `Theory R` are sharply isolated to either:

1. **Rotation-Shear Contraction Input (`mass_gap_of_semigroup_character_tree` → `Final.from_shear`)**:
   Construct the Euclidean stress-tensor slab operator `S₀` and character-averaged slab moments `Z j n a` on `Q` obeying the Option 1 / Option 2 depth-`j` tree integral bounds at **one** scale `ℓ > 0` with either:
   - `A(ℓ) < 1 / (16 K_rot) = 3 / (2¹⁸ π²)`, or
   - `O(ℓ) (3 O(ℓ) + D(ℓ)) < 1 / (λ_rot (16 K_rot)²)`.

2. **Non-Circular Equal-Time Vacuum / Localized Magnetic Input (`noncircular_bridge.lean` → `Final.from_flexibility` / `Final.from_returns` / `from_local_magnetic_floor`)**:
   Prove either:
   - **Cubic `SU(2)` Gauss/Bochner vacuum control (`GaussVacuumControl`)**: `-E.split.vacuum n t ≤ (8 κ_n / 9 − C_dyn) M_n + (22/15) κ_n² G.diagonal n t` uniformly in the critical window or on a nonmeagre Baire patch, OR
   - **Volume-independent localized magnetic floor (`LocalMagneticPass`)**: `0 < B.core.localStiff i (Nbr i)` and `C_dyn · avg(grad) ≤ κ · Core.localFloor Nbr (P.filtered t)` uniformly or on a nonmeagre patch.

---

## 4. Verification Summary

- Command: `./checks/run.sh ym_mass_gap.rotation_shear ym/lean/ym_mass_gap/rotation_shear here` — **exited 0**
- Build: `lake build +ym_mass_gap.rotation_shear` succeeded cleanly (8,146 jobs; 0 errors, 0 warnings in all new files)
- `statement_audit.lean` & `audit.lean`: passed with `-DwarningAsError=true`
- Checked theorem roots: **120** (`Uses axioms: propext, Classical.choice, Quot.sound`)
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `set_option linter.`): **0 matches**
- Paranoid kernel replay (`lake check --from-export ... --paranoid`, **53,525** exported declarations):
  - **Lean paranoid kernel**: accepted
  - **con-leche kernel**: accepted 53,525 declarations (`--verified`)
  - **con-ron kernel**: accepted 53,525 declarations (`--verified`)
  - **Lean default kernel**: accepted
