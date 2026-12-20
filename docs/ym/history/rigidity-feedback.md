> Historical integration record. Use the [current catalogue](../../../ym/README.md) and [check registry](../../../checks/targets.tsv) for active paths and commands.

# PR Contract — `gromov.quantum.rigidity_feedback` (Agent 6 / Cloud Neon #5)

- **Branch**: `codex/neon-rigidity-feedback`
- **Base commit**: `2ff9a74b2937d5c0d9568afd03dc26e5ec6252b1` (`origin/main`)
- **Ownership**: Exclusively `quantum/lean/gromov/quantum/rigidity_feedback.lean` and files inside `quantum/lean/gromov/quantum/rigidity_feedback/`. Zero edits to `checks/targets.tsv`, `lakefile.toml`, `README.md`, `ym/README.md`, or any existing file outside this directory.
- **Public hub import**: `import gromov.quantum.rigidity_feedback`

## Suggested `checks/targets.tsv` Entry (NOT edited in this branch)

```tsv
rigidity-feedback	gromov.quantum.rigidity_feedback	quantum/lean/gromov/quantum/rigidity_feedback	here
```

---

## 1. Module & API Map (for Agent 3 `rotation_shear` & Agent 7 `master_assembly`)

### 1.1 `Gromov.Quantum.RigidityFeedback.FluxPairSharp`
(`quantum/lean/gromov/quantum/rigidity_feedback/flux_pair_sharp.lean`)

Formalizes the sharp convex-hull rigidity engine of `quantum/notes/flux-pair.md` and connects it directly to `YMMassGap.Vacuum.Experiment` and `YMMassGap.Final.AtMass`.

| Symbol | Role / Exact Statement Summary |
|---|---|
| `ConvexLaw` | Extends `FluxPair.Law N R c` with spectral log-convexity (`Thermal.ConvexBox (X N R)`). |
| `ConvexLaw.of_spectral_traces` | Constructively proves `ConvexLaw` from nonnegative transfer-matrix spectral trace expansions `HasSum (r ^ t)`. |
| `ConvexLaw.symmetric_sharp` | Under `cost N R t ≤ 1/1000`, `3 ≤ t`, `3*t ≤ n`: `2*(N n n n n - 1) + R n n n n ≤ exp (-(log (125/32)) * n / (6*t))`. |
| `ConvexLaw.physical_sharp` | Sharp physical mass lower bound `log (125/32) / τ ≤ E` (5.6× boost over `log (125/98) / τ`). |
| `ConvexLaw.samples_sharp`, `rectangle_sharp`, `wide_300`, `ultra_wide_36` | Sampled-time bound `N n n n s ^ 2 + R n n n s - 1 ≤ exp(...)`, rectangle stability `N a b d s ≤ 127/126`, and wider trigger thresholds `1/300` and `9/2500`. |
| `convex_boost_factor` | `(67 / 12 : ℝ) < log (125 / 32) / log (125 / 98)` (`> 5.583`). |
| `paired_s4_invariance` | Full `S₄` permutation invariance of `paired Binary.w Z` across all 24 permutations of `Fin 4`. |
| `SymTwistArray.phase_dichotomy`, `electric_branch`, `magnetic_branch` | Exact `S₄`-reduced phase dichotomy separating electric (`a ≥ 1/2`, `O(ε)` decay) and magnetic (`a ≤ 1/2`, `O(√ε)` / `O(ε)` bounds) branches. |
| `sharpSqrtWitness_spec`, `sharpLinearWitness_spec` | Explicit witnesses proving sharpness of the `√ε` magnetic scaling (`ε = 7δ²/4`) and linear electric scaling (`ε = 14p(1-p)`). |
| `eight_sector_assembly_sharp` | Full 8-sector (64-twist) assembly producing either the 8 magnetic or 8 electric top-eigenvalue bounds and gap `log (125/32) / (8*τ) ≤ E'`. |
| `holder_interp`, `cube_branch_no_switch`, `eventual_branch_constant` | Fixed-coupling Hölder interpolation (`y_{n+1} ≤ C y_n`, `y_n^(s+1) ≤ C y_{n+1}^s`, linear error transfer), 4-step cube branch stability, and eventual constancy in cube size `n`. |
| `branch_constant_on_connected`, `magnetic_continuation_from_basepoint` | Connected-component branch continuation: any locally continuous order parameter separating branches by `< 1/2` prevents branch switching on a preconnected region `U`. |
| `fluxPair_cutoff_bending_lower` | Direct finite-cutoff balance control for every `t > (E.cutoff n).cut`: `δ * M t ≤ E.net n t` and `δ * M t - (κ n / 2 * M t + vacuum n t) ≤ bend n t`, where `δ = log (125/32) / τ`. |
| `fluxPair_controls_vacuum_balance` | Routes the continuum edge bound `δ ≤ S.edge` through `E.survives_iff` to yield `E.Survives δ` and frequently-in-`t`, frequently-in-`n` bending dominance `r * M - (κ/2 * M + vacuum) ≤ bend` for all `r < δ`. |
| `fluxPair_family_mass_gap` | Family-level conditional bridge into `YMMassGap.Final.from_vacuum` giving `AtMass Q m` with `log (125/32) / τ ≤ m` (assuming the continuum edge satisfies the trace bound per centered probe). |

### 1.2 `Gromov.Quantum.RigidityFeedback.TraceFeedbackODE`
(`quantum/lean/gromov/quantum/rigidity_feedback/trace_feedback_ode.lean`)

Formalizes the non-Abelian trace-feedback ODE `t A' = A B - Q` and total-stress ODE of `ym/notes/bending/quantum-rigidity.md`, proving exact trapping, linear escape, superlinear blow-up, and genuinely coupled bridges to `YMMassGap.Vacuum.Experiment`, `YMMassGap.Final.AtMass`, and `YMMassGap.Infrared` (`flexibility_bridge.lean`).

| Symbol | Role / Exact Statement Summary |
|---|---|
| `projKer_norm_sq_div`, `projected_trace_sup_eq` | Exact Gram identity `‖projKer v w‖² / ‖v‖² = (‖v‖² ‖w‖² - ⟪w, v⟫²) / ‖v‖⁴` and variational characterization over unit vectors `h ⊥ v`, with explicit attaining witness. |
| `mean_drop_eq_integral_var` | Exact energy-loss FTC identity `M(u) = M(T) - ∫ t in T..u, Var(t)`. |
| `TraceFeedbackData.{energy_rate_eq, trace_feedback_ode, trace_ratio_deriv, L_eq_correlator}` | Exact conservation identities `Y = 4 + A + B`, `A' = (A B - Q)/t`, `(A/t)' = -L/t²`, and `L = (D X - C² + C(2 J - D)) / D²`. |
| `TotalStressData.{total_var_eq, x_feedback_ode, x_ratio_deriv}` | Total-stress identities `K/D = x(x+1) + V - 6`, `x' = (x + 6 - V)/t`, and `(x/t)' = -(V - 6)/t²`. |
| `ode_trapping_and_linear_escape` | General ODE invariance & linear escape theorem: if `f' = (f - R)/t`, `c < a_* ≤ f(T)`, and `f ≥ a_* → R ≤ c`, then `f(t) ≥ a_*` and `f(t) ≥ c + (t/T)(f(T) - c)` for all `t ≥ T`. |
| `trace_escape_linear`, `total_escape_threshold` | Quantitative trace-feedback and total-stress escape thresholds giving explicit mass-gap lower bounds `5(A(T)-c)/(3T) ≤ Γ` and `(x(T)-c)/T ≤ Γ`. |
| `superlinear_blowup_threshold` | Finite-time blow-up obstruction: if `t A' ≥ α A² - β` (`α > 0, β ≥ 0`) and `A(T) > √(β/α)`, any smooth solution terminates before `T * exp(1 / (α (A(T) - √(β/α))))`. |
| `maxwell_exact_control`, `free_scalar_unimproved_control` | Exact analytical controls showing conformal Maxwell sits at the fixed point `(A=0, B=4, Q=0, L=0, x=2, V=8)` and unimproved free scalar at `(A=1, B=3, Q=3, L=1, A B - Q = 0)` — neither triggers escape. |
| `four_time_overlap_rigidity` | Four-time overlap rigidity bound `log (η² D(T)/D(2T)) / T ≤ Γ` from dyadic products `η ≤ O₁₃² O₂₄`. |
| `trace_feedback_implies_experiment_survives` | Genuinely couples `D t = S.D t` (`t > T₀ ≥ S.cut`), deriving `M_TF = S.M`, `5(A(T)-c)/(3T) ≤ S.edge`, and `E.Survives (5(A(T)-c)/(3T))`. |
| `trace_feedback_family_mass_gap` | Family-level conditional bridge via `YMMassGap.Final.from_vacuum` giving `∃ m, AtMass Q m ∧ δ ≤ m` when each centered probe's detector correlator escapes (note: physically, the conserved Ward ODE holds for the stress tensor, giving `Γ` and `m ≥ Γ/2` via the separate total-charge bound). |
| `trace_feedback_to_flexibility_bridge` | Genuinely coupled bridge into `YMMassGap.Infrared.from_infrared_decomposition`: requires `D t = (detector Q.sector h).D t` (`t > T₀ ≥ cut`), proving trapping `A(t) ≥ a_*`, linear escape `A(t) ≥ c + (t/T)(A(T)-c)`, and `(detector Q.sector h).M t = (4 + A(t) + B(t))/t` on the escaped regime. |
| `trace_feedback_positive_model_obstruction` | Direct composition with `YMMassGap.Infrared.positive_model_forces_diverging_negative_remainder`: when `F.κ n → +∞` and `D t = (detector Q.sector h).D t` escapes, any nonnegative-Hessian model (`model n ≥ 0`) forces `rem n < -(F.κ n * ((6 + (5/3)(c + (t/T)(A(T)-c))) / t)) / 4` eventually (and `< -(F.κ n * (5(A(T)-c)/(3T))) / 4` whenever `0 ≤ 6 + (5/3) c`). |

### 1.3 `Gromov.Quantum.RigidityFeedback.SofteningBounds`
(`quantum/lean/gromov/quantum/rigidity_feedback/softening_bounds.lean`)

Formalizes the quantitative softening bounds of `quantum/notes/softening.md`, the cube spectral depletion bound of `ym/notes/locality/cube.md`, and the 3 explicit counterexamples ruling out naive softening/flexibility tests.

| Symbol | Role / Exact Statement Summary |
|---|---|
| `slope_bound_1_800`, `majorantH_rational_bounds` | Quantitative majorant estimates: `0 ≤ b ≤ 1/800 → U(b) ≤ 1/12 ∧ (2/9)(U(b)/(1/3 - U(b)))² ≤ 2/81`, plus `H(1/3, 1/16) < 1/4`, `H(2/9, 1/25) < 13/100`, `H(2/9, 1/20) < 1/3`. |
| `graph_stiffness_ratio`, `eq2_numerical_bound`, `eq3_grid_instantiation` | Exact stiffness ratio `(k²/4) q^k ≤ 9 q⁶` (`k ≥ 6, q ≤ 1/50`), Eq. (2) bound `< 1025 / 10²⁰`, and Eq. (3) instantiation of `Softening.grid_total`. |
| `momentum_3d` | 3D discrete momentum bound `|dᵢ| ≤ π H_* / L`, `‖d‖₂ ≤ √3 π H_* / L`, and `|⟨p, d⟩| ≤ √3 π H_* P_* / L`. |
| `continuous_reserve` | Continuous reserve law on `[L₀, L₁]`: if `m(L₀) ≥ E_*`, `m' ≥ -R`, `∫ R ≤ D < E_*`, then `m(L) ≥ E_* - D` and `∫ max(-m'/m, 0) ≤ log(E_* / (E_* - D))`. |
| `cube_spectral_depletion` | Nonlinear differential inequality `D ≤ C √(r (-D')) + C r²/m` yields algebraic decay `D(t) ≤ 4 C² r / (4 C² r + t) + 2 C r²/m` and spectral weight depletion `w ≤ e (4 C² r ω + 2 C r²/m)`. |
| `oscillatory_infinite_log_variation` | **Counterexample 1**: `mOsc(u) = m₀ exp(sin u / (4(1+u)))` converges to `m₀ > 0` with `(m + m')/m → 1`, yet its downward log variation diverges to `+∞`. |
| `acoustic_chain_counterexample` | **Counterexample 2**: finite acoustic chain gap `ω_k = 2 sin(π / (2(k+2)))` is strictly decreasing to `0` with diverging downward log variation. |
| `saturated_two_level_counterexample` | **Counterexample 3**: two-level avoided-crossing model `mExc M B γ u` proves uniform positive floor `(1-γ)MB/(M+B)` and bounded net log drop `log(m(0)) - log(m(u))` for `0 ≤ γ < 1`, whereas at critical saturation `γ = 1` the reserve is completely exhausted (`D = M`), `m(u) → 0`, `(m + m')/m → 1`, and log drop `→ +∞`. |

### 1.4 `Gromov.Quantum.RigidityFeedback.InfraredUpgrades`
(`quantum/lean/gromov/quantum/rigidity_feedback/infrared_upgrades.lean`)

Upgrades the "paper argument" analytic hypotheses of `regulated_vacuum.lean`, `greensite.lean`, and `cornwall.lean` to first-principles Lean 4 proofs on `SU(2)` and `(ZMod L)³`, exposing two hidden lattice-size hypotheses and one normalization bug.

---

## 2. Ruthless Audit Verdicts on Existing `infrared` & Virial Paper Arguments

### Verdict A — Wilson `SU(2)` Virial Bound `(3/2) b` (`ym/lean/ym_mass_gap/infrared/regulated_vacuum.lean`)
- **Status**: **PROVED FROM FIRST PRINCIPLES, SHARPENED, AND HIDDEN HYPOTHESIS EXPOSED.**
- **What was previously paper-only**: `regulated_vacuum.lean:virial_wilson_su2_bound` assumed the abstract Casimir eigenvalue `hcasimir` and summed link Hessian/gradient identities as hypotheses.
- **First-principles proof**:
  - `su2_plaq_laplacian_eigen` (and `hasDeriv2_plaqTrace` on `Conf L`) proves directly from right-translated 1-parameter `SU(2)` subgroups `Ue * su2ExpAxis a t` (`exp(t τ_a / 2)`, left-invariant vector fields) that for every link `Ue` appearing once in a plaquette with staple `V`, `-∑_{a=0}^2 ∂²/∂t²|_{t=0} normTrace(Ue exp(t τ_a/2) V) = (3/4) normTrace(Ue V)`.
  - `core_virial_wilson_su2` proves directly on abstract `YMMassGap.Vacuum.Magnetic.Core (Axis L) A` (requiring ONLY `frame`, `hb : 0 ≤ b`, `hlink`, `heigen`, and `hW` — proving the extra `hcasimir` hypothesis of `virial_wilson_su2_bound` was redundant!) the exact virial identity and sharpened bounds:
    - `linkHessSq C e + linkGradSq C e / 2 = (3/8) b ∑_{p:Fin 4} avg(W p)`
    - `linkHessSq C e + linkGradSq C e / 2 ≤ (3/2) b`
    - `linkGradSq C e ≤ 3 b` (sharp factor-of-3/2 (1.5×) upgrade over `(9/2) b` using `linkHessSq ≥ 0`).
- **Hidden geometric hypothesis exposed (`L ≥ 2` strictly required)**:
  - `su2_virial_fails_L1` gives an explicit counterexample on `L = 1` where a plaquette traverses the same edge forward and backward (`U_e * 1 * U_e⁻¹ * 1 = 1`), so `P_p ≡ 1`, `-Δ P_p = 0 ≠ (3/4) P_p`. Any genuine lattice instantiation of the virial bound MUST assume `L ≥ 2` (`plaqEdges_distinct`).

### Verdict B — Greensite Strong-Coupling Coefficients `(2/3) b + (73/702) b²` & `-(16/351)(1 - cos k) b²` (`ym/lean/ym_mass_gap/infrared/greensite.lean`)
- **Status**: **PROVED FROM FIRST PRINCIPLES ON `(ZMod L)³` FOR `L ≥ 3`, WITH HIDDEN GEOMETRIC HYPOTHESIS EXPOSED.**
- **What was previously paper-only**: `greensite.lean` only checked final arithmetic on `(2/3) b + (73/702) b²` and `-(16/351)(1 - cos k) b²`, leaving the actual 3D lattice `SU(2)` Laplacian PDE and weak-field limits of `ℓ₁`, `ℓ₂` unproved.
- **First-principles proof on `(ZMod L)³` (`3 ≤ L`)**:
  - Exact lattice geometry: `plaqTrace_incPlaq`, `plaqEdges_distinct`, `incPlaq_injective`, `staple_edges_disjoint`.
  - Exact lattice `SU(2)` Laplacian eigenvalues (`latLap_plaqTrace`, `latLap_plaqTrace_sq`, `latLap_mergedTrace`, `latLap_plaqProd_eigen`):
    - `-Δ P_p = 3 P_p`,
    - `-Δ (4 P_p² - 1) = 8 (4 P_p² - 1)`,
    - `-Δ M_{e,k₁,k₂} = (9/2) M_{e,k₁,k₂}`,
    - `-Δ (P_{e,k₁} P_{e,k₂}) = (13/2) P_{e,k₁} P_{e,k₂} - (1/2) M_{e,k₁,k₂}`.
  - Exact strong-coupling Schrödinger PDE (`su2_lattice_strong_coupling_pde`):
    - `-Δ ℓ₁ = ∑_p P_p`,
    - `-Δ ℓ₂ = ⟨∇ ℓ₁, ∇ ℓ₁⟩ - L³ / 4`,
    - `-2 (ℓ₁(U) - ℓ₁(1)) = (2/3) ∑_p (1 - P_p)`.
  - Exact weak-field limits:
    - `su2_lattice_nonabelian_const_b2_limit`: along the genuine non-Abelian constant commutator background `constNonAbConf L α` (`U_0 = exp(α τ_1 / 2)`, `U_1 = exp(α τ_2 / 2)`, `U_2 = 1`), as `α → 0⁺`:
      `-2 (ℓ₂(U_α) - ℓ₂(1)) / ∑_p (1 - P_p(U_α)) → 73 / 702`.
    - `su2_lattice_plane_wave_b2_limit`: along the Abelian transverse plane wave `abelPlaneWave L m ε` with wavevector `k = 2πm/L` (`sin(πm/L) ≠ 0`), as `ε → 0⁺`:
      `-2 (ℓ₂(U_ε) - ℓ₂(1)) / ∑_p (1 - P_p(U_ε)) → 73/702 - (16/351)(1 - cos k)`.
- **Hidden geometric hypothesis exposed (`L ≥ 3` strictly required)**:
  - `coplanar_collides_L2` exhibits an explicit edge collision at `L = 2`: `plaqE2 (incPlaq e 0) = plaqE0 (incPlaq e 1)`, i.e. the two opposite coplanar staples incident to `e` share their opposite parallel link! That invalidates the 6-link merged-loop eigenvalue `(9/2) M` (giving `-Δ M(1) = 3 ≠ 9/2`) and `(13/2) P₁P₂ - (1/2) M` at `L = 2`; `L ≥ 3` is sharp and strictly necessary (`staple_edges_disjoint`).

### Verdict C — Cornwall / Center-Vortex / Gribov / GNLS Identities (`ym/lean/ym_mass_gap/infrared/cornwall.lean`)
- **Status**: **TWO ANALYTIC UPGRADES PROVED + ONE NORMALIZATION BUG FOUND & CORRECTED.**
- **Upgrade 1 — Exact finite-amplitude Gribov drop (`cornwall_exact_finite_gribov_drop`)**:
  - Replaces the perturbative `O(s²)` Taylor argument in `cornwall.lean` with an exact finite-amplitude `L`-periodic `SU(2)` gauge transformation `gribovFiniteU k s x` (`k = 2π/L < α`), proving exact `L`-periodicity, exact differentiability, pure-imaginary gauge-transformed currents `J₁ 0 = J₂ 0 = 0`, and the exact identity for ALL `s, x ∈ ℝ`:
    `4(J₁₁² + J₁₂² + J₁₃²) = α² + 4 k (k - α) sin²(s/2)`, `4(J₂₁² + J₂₂² + J₂₃²) = α²`,
    yielding strict gauge-functional drop `< 2 α²` whenever `sin(s/2) ≠ 0`.
- **Upgrade 2 — Complete `O(γ¹..⁴)` Haar screening (`su2_haar_quartic_moments`, `su2_haar_integral_normTrace_fourth`, `su2_haar_plaquette_complete_screening`)**:
  - Proves from pure left/right Haar invariance on `SU(2)` (no coordinate parametrization axioms!) the exact quartic Haar moments `∫ g₀⁴ = 1/8` and `∫ g₀² g_m² = 1/24`, and the full iterated 4-vertex plaquette screening moments of `plaqGNLS`:
    - `O(γ¹)`: `0`
    - `O(γ²)`: `1` (exact plaquette-independent screening)
    - `O(γ³)`: `0`
    - `O(γ⁴)`: `11/4 + (3/8) normTrace(U₀ U₁ U₂ U₃)` (first plaquette dependence at 4th order).
- **Bug found & corrected — Factor-of-4 normalization mismatch (`cornwall_bare_coupling_factor_eight`)**:
  - In `cornwall.lean`'s docstring (`L42, L514`) and `ym/notes/reports/infrared.md:57`, matching the lattice GNLS link term `γ_lat (1 - normTrace(U_e))` to the continuum mass term `(2 Z M / g₀²) a³ (-Tr(J²)) = (Z M / g₀²) a³ α²` was stated as `γ_lat(a) = 2 Z M a / g₀²(a)`.
  - However, under the repo's exact conventions (`conventions.lean`: `Tr(t^a t^b) = (1/2) δ^{ab}`, `defs.lean`: `normTrace = (1/2) Tr`, `greensite.lean`: `exp(a α T^a) = cos(a α / 2) + sin(a α / 2) e_a`, `cornwall.lean:360`: `γ` multiplying `normTrace`), `1 - normTrace(U_e) = (a² α²)/8 + O(a⁴)` (proved rigorously as `Tendsto ... (𝓝 (α² / 8))`), dropping the factor `2 N = 4` between `Tr[(W - I)†(W - I)]` and `1 - normTrace W`.
  - Therefore exact matching requires **`γ_lat(a) = 8 Z M a / g₀²(a)`** — **4× larger** than `2 Z M a / g₀²(a)`!
  - Crucially, the qualitative asymptotic-freedom conclusion (`cornwall.lean`'s main theorem) **STILL HOLDS**: `8 Z M β₀ (a log(1/(a Λ))) → 0` as `a → 0⁺` (proved in the third conjunct of `cornwall_bare_coupling_factor_eight`).

---

## 3. Verification Gate Log

Command executed from repo root (`2ff9a74b2937d5c0d9568afd03dc26e5ec6252b1` + new `rigidity_feedback` files only):

```sh
LEAN_NUM_THREADS=1 ./checks/run.sh gromov.quantum.rigidity_feedback quantum/lean/gromov/quantum/rigidity_feedback here
```

Result: **EXIT CODE 0**

- `lake build +gromov.quantum.rigidity_feedback`: **0 errors, 0 warnings** across `flux_pair_sharp`, `trace_feedback_ode`, `softening_bounds`, `infrared_upgrades`, and hub `rigidity_feedback`.
- `statement_audit.lean` & `audit.lean` compiled with `-DwarningAsError=true`: **0 errors, 0 warnings** (1-to-1 bijection across all **75** theorem roots).
- **Theorem roots checked**: `Checked 75 theorem roots`
- **Axioms used**: strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe`).
- **Independent kernel replay (`49,547` exported declarations)**:
  - `Lean paranoid kernel accepts the solution`
  - `con-leche: accepted 49547 declarations (--verified)`
  - `con-ron: accepted 49547 declarations (--verified)`
  - `Lean default kernel accepts the solution`

