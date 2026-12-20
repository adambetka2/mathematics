# NEON 5 — 4D Quantum Yang–Mills Existence and Mass Gap Proof Search

- **Base commit verified**: `260d7c4f3ed2580ac0a69bee301e6f8541841cdd` (`origin/main`).
- **Working branch**: `codex/neon-yang-mills` (isolated checkout; zero existing files, definitions, `final.lean`, shared registries, or build files modified).
- **Public Lean entry point**: `ym/lean/ym_mass_gap/assembly.lean` (`ym_mass_gap.assembly`), re-exporting 8 new acyclic modules across `vacuum/assembly/`, `self_rotor/assembly/`, `continuum_target/assembly/`, and `assembly/`, independently checked by `assembly/statement_audit.lean` and `assembly/audit.lean` (65 theorem roots, only `[propext, Classical.choice, Quot.sound]`, replayed across 4 independent kernels).

---

## 1. Exact Target Statement

### Clay Problem (Jaffe–Witten, pp. 5–7)
For every compact simple gauge group $G$, establish the existence of a nontrivial four-dimensional quantum Yang–Mills theory on $\mathbb{R}^4$ satisfying axiomatic properties at least as strong as Gårding–Wightman / Osterwalder–Schrader (local quantum fields corresponding to gauge-invariant differential polynomials in $F$ and its covariant derivatives, a local stress–energy tensor, and short-distance behavior / OPE matching asymptotic freedom and perturbative renormalization), and prove that the Hamiltonian $H \ge 0$ has a positive finite mass gap:
$$\Delta > 0,\qquad \operatorname{spec}(H) \cap (0, \Delta) = \varnothing,\qquad m := \sup\{\Delta > 0 : \operatorname{spec}(H) \cap (0, \Delta) = \varnothing\} \in (0, \infty).$$

### Local Lean Target (`YMMassGap.Final.Problem tables`)
Defined in `ym/lean/ym_mass_gap/shared/target.lean` (equivalent to `AllGroups tables` by `Final.exact_target`):
```lean
def AtMass (Q : Theory R) (m : ℝ) : Prop :=
  0 < m ∧
  (∀ x : Q.H, Q.sector.law x {p | 0 < p 0 ∧ p 0 < m} = 0) ∧
  ∀ ε : ℝ, 0 < ε → ∃ x : Q.H, 0 < Q.sector.law x {p | m ≤ p 0 ∧ p 0 < m + ε}

def Problem (tables : (g : Gauge) → Reference g) : Prop :=
  Nonempty Gauge ∧ ∀ g : Gauge, ∃ Q : Theory (tables g), ∃! m : ℝ, AtMass Q m
```
Required obligations (strict quantifier order):
1. **Gauge presentations (`Gauge`)**: Supply concrete presentations (`Nonempty Gauge`, starting with $SU(2)$ and covering all compact connected simple Lie groups with metric Lie algebra, smooth Lie group structure, regular exponential map, orthogonal adjoint representation, and positive Casimir $C_A > 0$).
2. **Authentic perturbative prescription (`tables : (g : Gauge) → Reference g`)**: Fixed *before* selecting `Q`; must provide finite dimension-level bases spanning classical gauge-invariant differential polynomials `g.Label` (`Reference.span`) and authentic all-orders correlation and Wilson-coefficient series in $u(r) = (2 b_0 \log(1/r))^{-1}$, $b_0 = \frac{11 C_A}{48\pi^2}$, consistent with unit vacuum normalization (`Theory.empty_prediction`).
3. **Single continuum theory (`Q : Theory (tables g)`)**: One Hilbert space `Q.H`, one `Sector`, one `Fields` (separable, Poincaré covariance, common dense invariant domain $D$, adjoints, tempered product distributions, spacelike locality, vacuum cyclicity, nonzero centered curvature-pair state), one conserved symmetric `Stress` satisfying the weak commutator Ward identity and `TraceLaw` (leading spacelike connected trace limit $3\dim\mathfrak{g}/\pi^4$), and matching `UVMatch` and `OPE` against `tables g`.
4. **Infrared spectral gap (`∃! m, AtMass Q m`)**: For that *same* `Q`, a common positive excluded open energy interval $(0, \delta)$ across all centered vectors (equivalently across all centered field words, `Final.problem_iff_correlations`), yielding a unique finite positive threshold $m \ge \delta$ (continuous thresholds allowed).

---

## 2. Dependency Diagram Ending at `Final.Problem`

```
 [1] Gauge presentations: Nonempty Gauge (SU(2) + compact simple classification)
        │  • Lean-checked & instantiated:
        │      `su2Gauge : ContinuumTarget.Gauge`, `nonempty_gauge : Nonempty Gauge`
        │      (`SU2Q ≃ S³ ⊂ ℍ`, `d = 3`, `ca = 2`, smooth `LieGroup`, bijective `mfderiv Exp 0`,
        │      orthogonal `Ad`, exact tangent bracket); `su2_simple`, `su3_simple`.
        │  • Physical ID: matches SU(2) ≅ S³ with standard Casimir C_A = 2; su(3) Gell-Mann algebra.
        │  • Open: manifold/Lie-group `Gauge` instances for SU(N) (N ≥ 3), SO(N), Sp(N), exceptional.
        ▼
 [2] Authentic perturbative prescription: tables : (g : Gauge) → Reference g
        │  • Lean-checked & instantiated (classical basis part):
        │      `finiteDimensional_invSubmodule`, `exists_finite_label_span` ∀ g : Gauge
        │      (discharges `Reference.{count,output,dimension,span}`, Haar-free via `Module.finBasis`).
        │  • Open (EARLIEST SPECIFICATION ARROW):
        │      authentic all-orders YM `correlation` & `wilson` tables consistent with RG/mixing.
        ▼
 [3] Constructive continuum existence: ∀ g : Gauge, ∃ Q : Theory (tables g)
        │  • Lean-checked constraints on any candidate `Q`:
        │      `Stress.traceless_impossible` (pure traceless Belinfante violates `TraceLaw`);
        │      `belinfantePlusTrace_{dim,symm,tensor,trace}` (covariant classical trace-anomaly label 4cF²);
        │      `Fields.law_boost` & `Fields.unbounded_edge` (every `Fields` has unbounded detector edges).
        │  • Control check (analytical): Cartan-embedded free 4D Maxwell on H_+ satisfies
        │      `Sector` + `Fields` + `Stress`, failing ONLY `TraceLaw`, `UVMatch`, and `OPE`.
        │  • Open (EARLIEST EXISTENCE ARROW):
        │      4D regulated UV+IR continuum limit → OS/Wightman `Sector`, `Fields`, nonzero-trace
        │      `Stress`, `TraceLaw`, `UVMatch`, `OPE` (positive-time bridge in `positive-time.md`).
        │
        ├──► [4A] Vacuum route (`Y/vacuum/`):
        │         ├─ `Final.from_gauss`       [OBSTRUCTED / BLOCKED]
        │         │    • Lean-checked: `three_layer_step_{seven,six}` (47/8, 41/7),
        │         │      `Geometry.discarded_lower_of_outer`, `Family.gauss_obstructed`,
        │         │      `theory_gaussTest_obstructed` (kills `GaussTest` ∀ δ when κₙ → ∞ and A ≤ γ F, γ < 6).
        │         │    • Physical ID (paper): 3-layer incidence counting on 𝕋_N³ (N ≥ 5, 6) gives γ = 47/8, 41/7.
        │         ├─ `Final.from_flexibility` [OBSTRUCTED FOR liminf κₙ hₙ² > 0; COLLAPSES FOR κₙ hₙ → 0]
        │         │    • Lean-checked: `Prediction.gap_lower`, `prediction_time_quadratic_bound`,
        │         │      `PredictionTest.{quadratic_bound,edge_lt_of_pos,no_unbounded_probes,not_of_divergent}`,
        │         │      `theory_predictionTest_obstructed_of_divergent` (kills EVERY total F when κₙ hₙ² → ∞),
        │         │      `theory_predictionTest_obstructed_of_univ` (kills full-space F when liminf κₙ hₙ² > 0),
        │         │      `PredictionTest.not_of_adversarial_linear_divergent` (3D 2-moment kill for κₙ hₙ → ∞),
        │         │      `PredictionTest.of_survives_of_linear_zero` (converse collapse to `Survives` for κₙ hₙ → 0).
        │         │    • Open caveat: bounded-edge total probe subsets at 0 < liminf κₙ hₙ² < ∞ (not yet ruled out);
        │         │      4-moment κₙ hₙ² → 0 collapse is analytical (`midpoint_sub_loss_le` formalized).
        │         └─ `Final.from_vacuum`      [EQUIVALENT TO GAP by `vacuum_iff`]
        │              • Lean-checked: `SplitG.{compensation,bakry_emery_obstructed,bakry_emery_negative_seven}`,
        │                `shiftSplit_survives_iff`, `orbit_submersion_balance`, `submersion_uv_coeff_zero_iff`.
        │              • Open IR arrow: subleading O(1) lower bound surviving O(κₙ) UV cancellation.
        │
        ├──► [4B] Self-rotor / Force route (`Y/self_rotor/` → `vacuum/force.lean`):
        │         ├─ `Final.from_returns`     [BLOCKED — SPECTRAL-EQUIVALENT]
        │         │    • Lean-checked: `matches_iff_tendsto`, `drops_exact_iff_sparse`, `drops_of_sparse_lt`,
        │         │      `exists_baire_locallyTotal` (on H2 = ℓ²(ℕ, ℂ)), `adjoint_energy`/`adjoint_pair_error`,
        │         │      `gap0Sector_{not_hasGap,dense_meagre_sparse,not_locallyTotal_counterexample,
        │         │      dense_span_periods_counterexample}`.
        │         │    • Physical blocker: dressed-Maxwell & two-minimum `V_adj` controls pass local Ward/Gram
        │         │      identities without forcing nonmeagre `Drops` on infinite word superpositions.
        │         └─ `Final.from_shear`       [NON-CIRCULAR 4D BOOST/WARD ROUTE — OPEN IR BOUND]
        │              • Lean-checked: `seen_iff_tendsto`, `odd_test_iff_opNorm` (`test ↔ ‖F.K j‖ ≤ d j`),
        │                `cutoffMean_diagonal_counterexample` (separates diagonal vanishing from `Axis.CutoffMean`).
        │              • Open IR arrow: construct `AxisContinuum.Family Q` and prove `SmallMean (‖F.K ·‖)`
        │                (iterated limit `atTop.curry atTop`, mesh before period, `rotation.md` (63)).
        │
        └──► [4C] Thermal route (read-only cross-check, `Y/thermal/` & `Y/thermal_bridge/`):
                  └─ `Final.from_thermal` / `Final.thermal_floor`:
                     • Lean-checked: `trivial_calibrated_zero` (β ≡ 0, Z ≡ 0, D ≡ 1 satisfies `Calibrated`),
                       `crossing_shift_obstruction`, `crossing_log_obstruction`, `crossing_slope_le`,
                       `crossing_twoloop_obstruction`, `no_control_of_finite_crossing`.
                     • Open IR arrow: genuine asymptotically free 2-loop `Wilson.Control` with `D N → ∞`
                       plus matched `Periods.Selected` phase-selection link to the SAME continuum `Q.sector`.
        │
        ▼
 [5] YMMassGap.Final.Problem tables  (`problem_of_vacuum_discharged_nonempty` discharges `Nonempty Gauge`;
     continuum construction + IR gap remain explicitly on the left)
```

---

## 3. Research Mechanism Ledger (Final Formalized Status)

| ID | Mechanism / Route | Key Equation / Result | Status | Verified in Lean (`ym_mass_gap.assembly`) | Remaining / Exact Blocker | Cheapest Falsification Test | Owned File |
|---|---|---|---|---|---|---|---|
| M1 | `Y/vacuum/` — `from_flexibility` (`PredictionTest`) | $M - q \ge \frac{h^2 R^2}{3(M+2hR+h^2 m_3)}$; $\delta \le \Gamma - \frac{\alpha}{6}\Gamma^2 \le \frac{3}{2\alpha}$ | **Complete & Formalized** (Blocked for $\kappa_n h_n^2 \to \infty$ unconditionally & for $\liminf \kappa_n h_n^2 > 0$ on full-space families; collapses to `Survives` for $\kappa_n h_n \to 0$) | `Prediction.gap_lower`, `prediction_time_quadratic_bound`, `PredictionTest.{quadratic_bound,edge_lt_of_pos,no_unbounded_probes,not_of_divergent,of_survives_of_linear_zero,not_of_adversarial_linear_divergent}`, `theory_predictionTest_obstructed_of_{univ,divergent}` | Bounded-edge total probe set $P=\{\Omega,v_0\}\cup\{e_k+v_0\}$ evades finite $\alpha < 6/m$; `Fields.unbounded_edge` uses $L^2$-limit filter (not yet finite word); 4-moment $\kappa_n h_n^2 \to 0$ converse on paper | 3D rank-2 `adversarialPrediction` (`κₙ hₙ → ∞`); bounded-edge total subset; massive free 4D scalar | `vacuum/assembly/spacing.lean`, `assembly/synthesis.lean` |
| M2 | `Y/vacuum/` — General-$G$ Bochner, 3-layer Gauss, `from_gauss`, Bakry–Émery, Orbit Submersion | $M_2 = B + \frac{c_A\kappa}{4}M_1 + V$; 3-layer $A \le \frac{47}{8}F$ ($N\ge 5$), $\le \frac{41}{7}F$ ($N\ge 6$); $\text{Ric}_\rho < -\frac{55}{564}c_A < 0$ | **`from_gauss` & Bakry–Émery OBSTRUCTED & Formalized** | `adjoint_commutator_norm_sq_quarter`, `su2/su3_commutator_norm_sq_quarter`, `three_layer_step_{seven,six}`, `Geometry.{discarded_lower_of_outer,obstructed_of_tighter_outer}`, `Family.gauss_obstructed`, `theory_gaussTest_obstructed`, `SplitG.{compensation,bakry_emery_obstructed,bakry_emery_negative_seven}`, `shiftSplit_survives_iff`, `orbit_submersion_balance`, `submersion_uv_coeff_zero_iff` | $\mathbb{T}_N^3$ lattice incidence counting giving $A \le \frac{47}{8}F$ is on paper (passed as `htight`); repo `Geometry` hardcodes $SU(2)$ ($c_A=2$); genuine subleading $O(1)$ dynamics in `from_vacuum` remains open | Free massless $U(1)$ Maxwell ($c_A=0$); 1-link rotor $b > 3/4$; split shift $B\mapsto B+\chi, V\mapsto V-\chi$; $d_{\text{sp}}=2$ vs $3$ | `vacuum/assembly/bochner_gauss.lean`, `assembly/synthesis.lean` |
| M3 | `Y/self_rotor/` — `from_returns`, `from_shear`, `V_adj`, Baire `LocallyTotal` & Gap-0 Counterexamples | `Matches ↔ Tendsto`; `Seen ↔ Tendsto`; `odd_test ↔ ‖A‖ ≤ d`; `Drops ↔ Sparse`; `adjoint_energy` ($1/8, 1/64$) | **`from_returns` Spectral-Equivalent; `from_shear` Open Non-Circular IR Bound; Formalized** | `matches_iff_tendsto`, `seen_iff_tendsto`, `odd_test_iff_opNorm`, `drops_exact_iff_sparse`, `drops_of_sparse_lt`, `adjoint_energy`, `adjoint_pair_error`, `exists_baire_locallyTotal` (on `H2 = ℓ²(ℕ,ℂ)`), `gap0Sector_{not_hasGap,dense_meagre_sparse,not_locallyTotal_counterexample,dense_span_periods_counterexample}`, `cutoffMean_diagonal_counterexample` | Constructing `AxisContinuum.Family Q` and proving iterated-limit `Axis.CutoffMean` (`rotation.md` (63)) / `SmallMean (‖F.K ·‖)` at $L_j \gg \Lambda_{\text{YM}}^{-1}$ | $SO(3)$-dressed free Maxwell; $V_{\text{adj}}=G^2\sum(1-w_p^2)$; gap-0 $\ell^2$ $E_k=1/k$; rank-1 projection `A`; diagonal-0 array | `self_rotor/assembly/equivalences_and_controls.lean` |
| M4 | `Y/continuum_target/` — `su2Gauge`, `su3_simple`, `Reference.span`, `Stress`/`TraceLaw`, `Fields.unbounded_edge` | `su2Gauge : Gauge` via `SU2Q ≃ S³ ⊂ ℍ`; `exists_finite_label_span`; `¬ T.TraceLaw` if classically traceless; `Fields.unbounded_edge` | **Arrows `[1]` ($SU(2)$) & `[2a]` (`Reference.span`) Discharged & Formalized; Arrows `[2b]` & `[3]` Open** | `su2_nonabelian`, `su2_simple`, `su2Gauge`, `nonempty_gauge`, `su3_nonabelian`, `su3_simple`, `finiteDimensional_invSubmodule`, `exists_finite_label_span`, `Stress.{trace_eq_zero_of_traceless,traceless_impossible}`, `belinfantePlusTrace_{dim,symm,tensor,trace}`, `Fields.{law_boost,unbounded_edge}`, `problem_of_vacuum_discharged_nonempty` | General compact simple `Gauge` instances (`SU(3)` manifold etc.); authentic all-orders `correlation`/`wilson` tables; constructive 4D continuum `Theory (tables g)` & `positive-time.md` bridge | Cartan-embedded free 4D Maxwell on $H_+$ (passes `Sector`+`Fields`+`Stress`, fails ONLY `TraceLaw`/`UVMatch`/`OPE`); $c=0$ Belinfante tensor | `continuum_target/assembly/{su2_gauge,labels_and_stress,unbounded_edge}.lean`, `assembly/synthesis.lean` |
| M5 | Thermal Cross-Check (`Y/thermal_bridge/` & `Final.from_thermal`) | $\limsup b_t^*/\log t \le \sigma$; 2-loop $b_t^* \le \sigma\log t + \tau\log\log t + L$; `trivial_calibrated_zero` | **Obstructions & Audit Counterexample Formalized; Genuine 2-loop `Control` + `link` Open** | `crossing_shift_obstruction`, `crossing_log_obstruction`, `crossing_slope_le`, `crossing_twoloop_obstruction`, `no_control_of_finite_crossing`, `trivial_calibrated_zero` | Genuine asymptotically free `ThermalBridge.Wilson.Control` with $D(N)\to\infty$ matching the physical phase via `Periods.Selected` | $\beta \equiv 0, Z \equiv 0, D \equiv 1$ (`trivial_calibrated_zero`); fixed-$b$ crossing (`no_control_of_finite_crossing`) | `continuum_target/assembly/crossing_obstruction.lean`, `self_rotor/assembly/equivalences_and_controls.lean` |

---

## 4. Strongest Proved Results and Exact Scope Caveats

All 65 proof roots in `ym/lean/ym_mass_gap/assembly/audit.lean` are verified with zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms (only `[propext, Classical.choice, Quot.sound]`), and accepted by 4 independent kernels. Every implication leaves all unproved hypotheses explicitly on its left.

### A. Constructive Structural Discharges Toward `Final.Problem`
1. **`YMMassGap.ContinuumTarget.Assembly.su2Gauge : ContinuumTarget.Gauge`** and **`nonempty_gauge : Nonempty ContinuumTarget.Gauge`** (`continuum_target/assembly/su2_gauge.lean`):
   - Realizes $SU(2)$ as the unit quaternion 3-sphere `SU2Q ≃ Metric.sphere (0 : Quaternion ℝ) 1` with `ChartedSpace (Vec 3) SU2Q` transported from Mathlib's sphere atlas across `EuclideanSpace.equiv (Fin 3) ℝ`, proving `CompactSpace`, `ConnectedSpace`, `T2Space`, `LieGroup 𝓘(ℝ, Vec 3) ∞ SU2Q`, `d = 3`, `alg = su2`, `ca = 2`, `su2_hasAdjointCasimir`, smooth `su2Exp` with bijective `mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) su2Exp 0`, one-parameter flow, orthogonal `su2Ad`, conjugation identity, and exact tangent Lie bracket recovery `HasDerivAt (fun t => su2Ad (su2Exp (t • v)) w) (su2.bracket v w) 0`.
   - **`su3_simple`** proves algebraic simplicity of `YMMassGap.su3` via explicit Cartan root-plane projectors built from $\operatorname{ad}_{e_2}$ and $\operatorname{ad}_{e_7}$.
   - **`YMMassGap.Assembly.problem_of_vacuum_discharged_nonempty`** discharges `Nonempty Gauge` in `Final.problem_of_vacuum`, keeping the open `build` hypothesis explicitly on the left.
   - *Scope caveat*: Only $SU(2)$ is instantiated as a `ContinuumTarget.Gauge`; general compact simple Lie groups (including manifold/Lie-group `SU(3)`) remain open.
2. **`YMMassGap.ContinuumTarget.Assembly.exists_finite_label_span`** (`continuum_target/assembly/labels_and_stress.lean`):
   - Proves `finiteDimensional_invSubmodule g d` and constructs finite dimension-level spanning bases `(count, output)` satisfying `Reference.{count,output,dimension,span}` for EVERY `g : Gauge`, completely Haar-free (via finite-dimensionality of degree-$\le d$ jet polynomials and noncomputable `Module.finBasis`).
   - *Scope caveat*: Discharges the classical basis fields only; authentic all-orders `correlation` and `wilson` tables remain open.
3. **`YMMassGap.ContinuumTarget.Assembly.Stress.traceless_impossible`** and **`belinfantePlusTrace_{dim,symm,tensor,trace}`** (`continuum_target/assembly/labels_and_stress.lean`):
   - Proves that ANY classically traceless stress-tensor labeling (such as pure Belinfante at $c = 0$) forces `T.trace ≡ 0` via `Fields.linear`, hence violates `Stress.TraceLaw`.
   - Constructs an explicit gauge-invariant, symmetric, Lorentz-covariant dimension-4 classical stress family `belinfantePlusTrace g c` with exact trace $4 c F^2$.
   - *Scope caveat*: `belinfantePlusTrace` is a classical label family, not a quantum `Stress F` satisfying `ward` and `TraceLaw`.
4. **`YMMassGap.SelfRotor.Assembly.exists_baire_locallyTotal`** (`self_rotor/assembly/equivalences_and_controls.lean`):
   - For EVERY Wightman field theory `F : Fields g S`, constructs a continuous linear `LocallyTotal` map `A : H2 →L[ℂ] H` from the Baire Hilbert space `H2 = ℓ²(ℕ, ℂ)` whose basis vectors land on positively rescaled field words in `states F.Φ F.vacuum`.

### B. Cross-Directory Obstructions and Failed-Route Diagnoses
1. **Unconditional & Full-Space Obstructions of `Final.from_flexibility` (`PredictionTest`)**:
   - **`YMMassGap.Assembly.theory_predictionTest_obstructed_of_divergent`** (`assembly/synthesis.lean`): In ANY `Theory R` and ANY total `Vacuum.Family Q.sector` (no extra probe assumption beyond `F.total`), whenever $\kappa_n \to \infty$ and $\kappa_n h_n^2 \to \infty$, `¬ F.PredictionTest p spacing δ` holds for EVERY $\delta \in \mathbb{R}$.
   - **`YMMassGap.ContinuumTarget.Assembly.Fields.unbounded_edge`** (`continuum_target/assembly/unbounded_edge.lean`) + **`YMMassGap.Assembly.theory_predictionTest_obstructed_of_univ`** (`assembly/synthesis.lean`): In EVERY Poincaré-covariant Wightman theory `Fields g S`, Lorentz boosts + Hermite spectral filtering produce nonzero centered states with arbitrarily large detector edge; consequently, NO `Vacuum.Family` containing all vectors (`∀ z : Q.H, z ∈ F.probes`, or any unbounded-edge subset via `PredictionTest.no_unbounded_probes`) can satisfy `PredictionTest` for ANY $\delta > 0$ under ANY schedule with $\kappa_n \to \infty$ and $\liminf \kappa_n h_n^2 \ge \alpha > 0$.
   - **`YMMassGap.Vacuum.Assembly.PredictionTest.not_of_adversarial_linear_divergent`** (`vacuum/assembly/spacing.lean`): Even when $h_n \to 0$ and $\kappa_n h_n^2 \to 0$, if $\kappa_n h_n \to \infty$, the 2-moment `Vacuum.Prediction` interface admits an explicit 3D rank-2 contraction (`adversarialPrediction`) on which `PredictionTest` fails for ALL $\delta \in \mathbb{R}$ as soon as any probe has positive spectral variance. Conversely, **`PredictionTest.of_survives_of_linear_zero`** proves that when $\kappa_n h_n \to 0$, `PredictionTest` collapses directly to `F.Survives` (which is equivalent to `OpenGap` by `Final.vacuum_iff`).
   - *Exact scope caveats*: When $0 < \alpha = \liminf \kappa_n h_n^2 < \infty$, a **bounded-edge total** probe subset (e.g., $P = \{\Omega, v_0\} \cup \{e_k + v_0\}$ where every centered probe has edge $m < 6/\alpha$) is NOT ruled out by `quadratic_bound`. Also, `Fields.unbounded_edge` builds $z = F.V\Lambda y$ via an $L^2$-limit spectral filter rather than directly as a finite word in `states F.Φ F.vacuum`. The 4-moment semigroup collapse under $\kappa_n h_n^2 \to 0$ is derived analytically (with the Hilbert-space step `midpoint_sub_loss_le` formalized in Lean).
2. **Unconditional Obstruction of `Final.from_gauss` and Integrated Bakry–Émery**:
   - **`YMMassGap.Assembly.theory_gaussTest_obstructed`** (`assembly/synthesis.lean`) & **`YMMassGap.Vacuum.Assembly.Family.gauss_obstructed`** (`vacuum/assembly/bochner_gauss.lean`): In ANY `Theory R` and ANY total `Vacuum.Family Q.sector` with $\kappa_n \to \infty$, any `G : F.Blocks` satisfying `incident ≤ γ * disjoint` with $0 < \gamma < 6$ fails `F.GaussTest G δ` for EVERY $\delta \in \mathbb{R}$ because `G.discarded n t ≥ ((6 - γ)/(18 γ)) κₙ Mₙ + ((6 - γ)/(15 γ)) κₙ² Dₙ → +∞` (`Geometry.discarded_lower_of_outer`, giving exact SU(2) coefficients $1/846$ and $1/705$ at $\gamma = 47/8$).
   - **`three_layer_step_seven`** ($\gamma = 47/8$) and **`three_layer_step_six`** ($\gamma = 41/7$) formalize the local `Fin 5 → E` weighted Cauchy–Schwarz improvement.
   - **`SplitG.bakry_emery_obstructed`** and **`SplitG.bakry_emery_negative_seven`** show that for general compact simple $G$ with $C_A > 0$, any Gauss bending lower bound $\frac{\gamma+1}{6\gamma} C_A \kappa_n M_n \le B_n$ forces the integrated Bakry–Émery Ricci quotient strictly negative (`< -(55/564) C_A < 0` at $\gamma = 47/8$).
   - **`shiftSplit_survives_iff`**, **`orbit_submersion_balance`**, and **`submersion_uv_coeff_zero_iff`** confirm split-shift invariance and isolate why the 1-loop Faddeev–Popov UV coefficient $-1 + 2/d_{\text{sp}}$ cancels only at $d_{\text{sp}} = 2$.
   - *Exact scope caveats*: The 3D torus $\mathbb{T}_N^3$ ($N \ge 5, 6$) incidence counting linking lattice plaquettes to `incident ≤ (47/8) * disjoint` and the 1-loop Faddeev–Popov Jacobian derivation are analytical (the inequality `htight` / `hgauss` is an explicit premise in Lean). Repo `Vacuum.Geometry` hardcodes $SU(2)$ ($C_A = 2$); general $C_A$ is formulated in `SplitG`.
3. **Self-Rotor Equivalences & Exact Counterexamples (`self_rotor/assembly/equivalences_and_controls.lean`)**:
   - **`matches_iff_tendsto`**, **`seen_iff_tendsto`**, **`odd_test_iff_opNorm`**, and **`drops_exact_iff_sparse`** prove that `Final.from_returns` reduces to `massive_iff_nonmeagre` and `Final.from_shear`'s matrix-element condition reduces to `‖F.K j‖ ≤ d j`.
   - **`adjoint_energy`** and **`adjoint_pair_error`** prove the exact Gram-cancellation identity (`1/8`, `1/64`, error `13/4`) for the two-minimum adjoint action $V_{\text{adj}} = G^2 \sum (1 - w_p^2)$ (showing Gram cancellation alone cannot distinguish single-minimum Wilson from two-minimum $V_{\text{adj}}$).
   - Gap-0 $\ell^2$ counterexamples (`gap0Sector` with $E_k = 1/k$, `gap0Sector_not_hasGap`):
     - **`gap0Sector_dense_meagre_sparse`**: dense `U = span {e_k}` has `Sparse` on every $u \in U$ — `¬ IsMeagre U` cannot be weakened to `Dense U`.
     - **`gap0Sector_not_locallyTotal_counterexample`**: rank-1 projection `u ↦ ⟨e₁, u⟩ e₁` has `¬ IsMeagre univ` and uniform `Sparse` with $\Delta = 1$ — `LocallyTotal A` cannot be dropped (separating global totality from `LocallyTotal` requires a nonlinear continuous map).
     - **`gap0Sector_dense_span_periods_counterexample`**: `P = {e_0} ∪ {e_k ± k • e_1 | k ≥ 2}` has `Dense (span ℂ P)` and satisfies `Periods.loss` at $\delta = 1/2, s = 0, h = 1$ — `Dense P` in `Periods.fixed_iff` cannot be weakened to `Dense (span ℂ P)`.
   - **`cutoffMean_diagonal_counterexample`**: exhibits a scalar array `f : ℕ → ℕ × ℕ → ℝ` vanishing on the diagonal `(k, k)` yet failing `Axis.CutoffMean` (which takes the iterated limit mesh-before-period).
4. **Thermal Bridge Obstructions (`continuum_target/assembly/crossing_obstruction.lean`, `self_rotor/assembly/equivalences_and_controls.lean`)**:
   - **`trivial_calibrated_zero`**: constructs a zero-coupling witness (`D ≡ 1`, `β ≡ 0`, `Z ≡ 0`) of `ThermalBridge.Wilson.Calibrated`, proving that `Calibrated` alone is trivially satisfiable (with `Control` vacuous on `Ioo 0 0 = ∅` and `D N ↛ ∞`) and that `Final.from_thermal`'s nontrivial content sits in `link` + $D(N) \to \infty$.
   - **`crossing_shift_obstruction`**, **`crossing_log_obstruction`**, **`crossing_slope_le`**, and **`crossing_twoloop_obstruction`**: prove that under a lower-envelope crossing law `∀ t ≥ 3, b p N ≤ bStar t → defect (Z p N) t ≤ 1/1000` linked to a continuum theory via `Final.thermal_floor`, an asymptotically free trajectory $b(p,N) \le \sigma\log D(N) + \tau\log\log D(N)$ ($\sigma > 0, \tau \ge 0$) forces $b_t^* \le \sigma\log t + \tau\log\log t + L$ eventually (in particular $\limsup b_t^*/\log t \le \sigma$).
   - **`no_control_of_finite_crossing`**: rules out eventual `ThermalBridge.Wilson.Control n b C v` at any fixed bare coupling $b \ge 0$ where `high ≤ P n b` holds infinitely often.

---

## 5. First Genuinely Unproved Inequalities & Open Obligations

For the Yang–Mills team, the earliest missing arrows in the dependency diagram (with exact quantifiers) are:

1. **Earliest specification obligation (`Reference g`)**:
   Produce authentic perturbative `correlation` and `wilson` tables for `su2Gauge` (and all compact simple `g : Gauge`) matching asymptotic freedom and renormalization/mixing independently of any output theory `Q`.
2. **Earliest continuum-existence obligation (`Theory (tables g)`)**:
   Construct for `g = su2Gauge` a 4D continuum Wightman theory `Q : Theory (tables su2Gauge)` (one Hilbert space, `Sector`, `Fields`, nonzero-trace conserved `Stress`, `TraceLaw`, `UVMatch`, `OPE`) — in particular proving the uniform positive-time OS-to-Wightman continuum bridge sketched conditionally in `ym/notes/wightman/positive-time.md`.
3. **Earliest non-circular dynamical IR inequalities** (any ONE of the following on the constructed continuum `Q` yields `∃! m, AtMass Q m`):
   - **Shear / Boost–Ward route (`Final.from_shear`, cleanest non-circular 4D target)**:
     Construct an explicit `F : AxisContinuum.Family Q` and prove the uniform infrared operator-norm bound
     $$\exists^\infty n \in \mathbb{N},\qquad \sum_{j=0}^{n-1} \|F.K\,j\|_{\mathrm{op}} \le \frac{n}{10^{25}},$$
     or on the lattice side establish the iterated-limit bound `Axis.CutoffMean` (`atTop.curry atTop`, mesh $m \to \infty$ *before* period $r \to \infty$) corresponding to `ym/notes/self-rotor/rotation.md` (63).
   - **Vacuum balance route (`Final.from_vacuum`)**:
     Construct a genuine regulated realization `F : Vacuum.Family Q.sector` with common clock $\kappa_n \to \infty$ and prove a subleading $O(1)$ residual lower bound surviving the $O(\kappa_n)$ UV cancellation between bending + Ricci and the signed log-vacuum Hessian:
     $$\exists \delta > 0,\ \forall x \in F.\text{probes}\ (Q.\text{sector.center}\,x \neq 0),\ \forall r < \delta,\ \exists^\infty t \to \infty,\ \exists^\infty n \to \infty,\quad r\,M_n(t) \le B_n(t) + \frac{C_A}{4}\kappa_n M_n(t) + V_n(t).$$
   - **Thermal route (`Final.from_thermal`)**:
     Prove genuine $SU(2)$ Wilson two-loop `ThermalBridge.Wilson.Control` along an asymptotically free bare coupling trajectory $\beta(p,N)$ with $D(N) \to \infty$ (consistent with `crossing_twoloop_obstruction`), and prove `Periods.Selected Q.sector μ a (Q.sector.center y) h` linking those lattice partition-function steps to the **same** continuum phase `Q.sector` on a total probe family.

---

## 6. Verification Record

- `LEAN_NUM_THREADS=1 lake build +ym_mass_gap.assembly`: **PASS** (0 errors, 0 warnings).
- Hygiene grep across all new Lean files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`: **PASS** (0 occurrences in code).
- `LEAN_NUM_THREADS=1 ./checks/run.sh ym_mass_gap.assembly ym/lean/ym_mass_gap/assembly here`: **PASS**
  - `statement_audit.lean` with `-DwarningAsError=true`: PASS
  - `audit.lean` with `-DwarningAsError=true`: PASS — **Checked 65 theorem roots**, all depending only on `[propext, Classical.choice, Quot.sound]`
  - `leanexport` + 4 independent kernels (`Lean paranoid`, `con-leche`, `con-ron`, `Lean default`): **PASS** (accepted 52,487 declarations)
- `LEAN_NUM_THREADS=1 ./verify.sh ym-final`: **PASS** (57 theorem roots, only `[propext, Classical.choice, Quot.sound]`, accepted by all 4 kernels — 53,042 declarations; existing `ym-final` target completely untouched).
- Independent blind adversarial audit (`Independent Adversary` subagent): **PASS** (0 blocking Lean defects; optional hypothesis strengthenings applied to `crossing_*` and `orbit_vacuum_negative` and re-verified; all scope caveats documented above; `git diff --name-only` empty).
