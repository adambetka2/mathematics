# NEON 2: Wilson Confinement, Scalar Glueball Casimir Scaling, and the Neutral–Flux Bridge

**Base commit**: `260d7c4f3ed2580ac0a69bee301e6f8541841cdd` (`origin/main`)  
**Branch**: `codex/neon-confinement`  
**Public Lean entry point**: `ym_mass_gap.strings` (`ym/lean/ym_mass_gap/strings.lean`)  
**Submodules**: `ym/lean/ym_mass_gap/strings/{loops,confinement,purity_independence,casimir,channels,bridge,statement_audit,audit}.lean`

---

## Executive Verdicts

1. **Problem 1 — Wilson Confinement (Wilson 1974; Chatterjee 2018, Problem 4.1, fundamental $SU(2)$ in 4D)**: **OPEN** for arbitrary $\beta > 0$.
   - We prove unconditionally for **every** $\beta \in \mathbb{R}$ (no small-$\beta$ restriction) and **every** even 4-torus $(2m, 2M)$ the sharp finite-volume Tomboulis–Yaffe area-law inequality directly on `wilsonExpect4 (2 * m) (2 * M) β`, together with the cubic aspect-ratio-symmetric refinement and the infinite-volume area-law theorem (`wilson4D_rect_loop_le_flux_ratio`, `wilson4D_rect_loop_le_flux_ratio_symm`, `wilson4D_area_law_of_vortex_decay`).
   - We prove that the needed center-vortex decay is **logically independent** of the repository's paired-sector purity estimate (`Gromov.Quantum.FluxPair.Law`, `cost ≤ 1/1000`, `phase`), exhibiting explicit countermodels to that abstract implication on both the electric branch (wrong sign) and the magnetic branch (linear rate $e^{-c n}$ instead of quadratic area rate $e^{-\sigma n^2}$).

2. **Problem 2 — Scalar Glueball Casimir Scaling (Hong, Lee, Lucini, Piai, Vadacchino 2017, eqs. (2)–(4))**: **OPEN** as a dynamical theorem across confining 4D gauge groups; **refuted as a consequence of trace-anomaly moment sum rules or two-group agreement**.
   - We formalize non-circular definitions of sharp continuum string tension (`HasSharpStringTension`), the trace-anomaly scalar state and spectral edge (`exists_nonzero_centered_trace`, `scalarTraceEdge`, `global_mass_le_scalar_trace_edge`), and isolated scalar poles (`HasIsolatedScalarPole`), and prove the exact $SU(2)/SU(3)$ Casimir ratio $32/27$ (`su2_su3_casimir_ratio`), Lie-metric and physical-scale invariance, and separation criteria.
   - We prove via explicit countermodels that an area upper bound does not yield a sharp asymptotic string tension, a positive scalar spectral edge need not be an isolated particle pole, agreement for $SU(2)$ and $SU(3)$ does not imply universality for $SU(N)$, and positive two-peak and gapless continuum spectral measures can match all three trace-anomaly moments $(M_{-1}, M_0, M_1)$ exactly with arbitrary lowest mass or zero gap.

3. **Yang–Mills Team Bridge — Neutral Return Amplitudes vs. Externally Sourced Flux Sector**:
   - Keeping the externally sourced center-flux sector strictly separate from the local neutral Hilbert space throughout, we prove the **sharp constant-1 comparison** in the **same** 4D periodic $SU(2)$ Wilson law at every $\beta \in \mathbb{R}$ (`wilson4D_periodic_vs_neutral_sq_le_sharp`):
     $$(\mu_\varnothing(F) - \mu_+(F))^2 \le \frac{Z_\varnothing - Z_{\{03\}}}{Z_\varnothing + Z_{\{03\}}}\, Q_\varnothing(F), \qquad 0 \le Q_+(F) \le \frac{Z_\varnothing}{Z_+} Q_\varnothing(F) \le 2\, Q_\varnothing(F).$$
   - Because this bound uses only the separated reflected neutral return amplitude $Q_\varnothing(F)$ (never $\|F\|_\infty$ or coincident $\langle F^2\rangle$), it **survives continuum refinement** (`wilson4D_refinement_shift_vanishes`) and feeds directly into `ym_mass_gap.final` on the **total** probe family `Final.probes Q` (`continuum_mass_gap_of_wilson_flux_refinement`).
   - Conversely, we construct an explicit `lp 2` continuum `ContinuumTarget.Sector` (`single_channel_gap_leaves_other_channels_open`) showing that an isolated scalar glueball mass $m_0 > 0$ plus an exact sharp string tension $\sigma > 0$ still leaves orthogonal neutral channels gapless; this is explicitly a counterexample to single-channel sufficiency, **not** to 4D Yang–Mills.

---

## 1. Problem 1: Conventions, Derivation, Failed Routes, and Missing Estimate

### 1.1 Conventions and Quantifiers (`strings/loops.lean`)

- **Coupling conventions**: `wilsonAction4 β U = β ∑_x ∑_{μ < ν} (1/2) Tr(U_p(x, μ, ν))` sums each unoriented plaquette once with `SU2.normTrace = (1/2) Tr`. Thus $\beta = \beta_{\mathrm{Wilson}} = 4 / g_0^2$, while $\beta = 2 \beta_{\mathrm{Ch}}$ relative to unoriented $\operatorname{Re}\operatorname{Tr}$ actions (`betaOfUnorientedReTr`) and $\beta = 4 \beta_{\mathrm{Ch}}$ if both orientations are summed (`betaOfOrientedReTr`).
- **Orientation and screening**: `rectLoopSteps R T` traverses the $(0, 3)$-plane rectangle counterclockwise ($+0, +3, -0, -3$). Pseudoreality of defining $SU(2)$ gives exact orientation-reversal invariance (`rectWilsonLoop4_reverse_eq`). Under any $\mathbb{Z}_2$ center link flip $\sigma$, the fundamental loop picks up the exact crossing parity sign (`rectWilsonLoop4_centerFlip`), whereas the adjoint loop `adjRectWilsonLoop4 R T U = 4 (rectWilsonLoop4 R T U)^2 - 1` is strictly invariant (`adjRectWilsonLoop4_center_invariant`), capturing adjoint screening.
- **Limit quantifiers**: `IsPeriodicInfLimit β ω` quantifies over all subsequential infinite-volume limits of `wilsonExpect4 (L k) (T k) β` along growing periodic 4-tori $L_k, T_k \to \infty$ on `IsLocalObs4`; `IsEvenPeriodicInfLimit β ω` restricts to even tori $(2 m_k, 2 M_k)$. `wilson4DInfExpect_isPeriodicInfLimit` verifies that `wilson4DInfExpect β hβ` (for $0 < \beta < 1/72$) belongs to `IsPeriodicInfLimit`. `WilsonConfinementSU2` states Chatterjee (2018, Problem 4.1) with $\forall \beta > 0, \exists c, C > 0$ independent of $(R, T)$ and $\omega$.
- **Seam mobility**: `wilsonPlaneTwistedPartition4_eq_of_parity` proves that any $(0, 3)$-plane twist sign pattern $\tau$ depends only on its mod-2 parity (`Z_∅` for even, `Z_{03}` for odd); in particular, two distinct twists cancel identically (`wilsonPlaneTwistedPartition4_two_cancel`).

### 1.2 Pure-Integral All-$\beta$ Tomboulis–Yaffe Derivation (`strings/confinement.lean`)

All steps work directly on `wilsonExpect4 (2 * m) (2 * M) β` for **all** $\beta \in \mathbb{R}$ and **all** $m, M \ge 1$ using a single product-Haar boundary-disintegration engine (`reflectionTriEquiv`, `integral_piHaar_reflection_pair`, `integral_piHaar_reflection_pair_complex`), without transfer matrices, operator theory, or small-$\beta$ assumptions:

1. **Twisted partition bounds (`wilson4D_single_twist_abs_le`, `wilson4D_single_twist_nonneg`)**:
   - Direction-$3$ site reflection (`thetaLinkSite`) pairs one twisted half against one untwisted half to give $Z_{\{03\}}$, and two twisted halves to give two distinct twists at $(0, 0)$ and $(0, 2M - 1)$, which cancel to $Z_\varnothing$ by `wilsonPlaneTwistedPartition4_two_cancel`. Reflection Cauchy–Schwarz yields $|Z_{\{03\}}| \le Z_\varnothing$.
   - Direction-$1$ site reflection (via `swap01Link` + `thetaLinkSite0`) splits the $(0, 3)$-twist symmetrically across $x_1 = 0, m$, yielding $0 \le Z_{\{03\}}$.
   - Setting $Z_\pm = \frac{1}{2}(Z_\varnothing \pm Z_{\{03\}})$ and $r_{\mathrm{vort}} = Z_- / Z_+ = (Z_\varnothing - Z_{\{03\}}) / (Z_\varnothing + Z_{\{03\}})$, we have $0 < Z_+ \le Z_\varnothing$ and $0 \le r_{\mathrm{vort}} \le 1$.

2. **Temporal chessboard (`wilson4D_rect_loop_pow_le_wrapping`)**:
   - Shifting the $R \times (a + b)$ rectangle to $[-b, a]$ along axis $3$, its holonomy factors as $A(a)(U) \cdot (A(b)(\theta_3 U))^{-1}$ with $A(a)$ supported in $0 \le t \le M$. Using `SU2.normTrace_mul_inv` and 4-term reflection Cauchy–Schwarz gives $\langle W_{R \times (a + b)}\rangle^2 \le \langle W_{R \times 2a}\rangle \langle W_{R \times 2b}\rangle$ and $\langle W_{R \times 2a}\rangle \ge 0$.
   - Purely algebraic even/odd discrete log-convexity (`log_convex_even_odd_bound`, handling zeros without logarithms) yields $|\langle W_{R \times T'}\rangle|^{2M} \le \langle W_{R \times 2M}\rangle^{T'}$ for all $0 \le T' \le 2M$.

3. **Wrapping loop to Polyakov correlator (`wilson4D_wrapping_le_four_polyakov`)**:
   - Using the faithful $2 \times 2$ complex matrix representation `su2Mat` (`su2Mat_mul`, `su2Mat_inv`, `su2Mat_trace`, Frobenius norm squared $= 2$) and `rectWilsonLoop4_full_wrap`, complex boundary disintegration across $t = 0, M$ expresses $4 Z_\varnothing \langle P_0(0) P_0(R)\rangle = \int_B \sum_{p,q,r,s} |K_{pq;rs}(B)|^2\, dB$ and $2 Z_\varnothing \langle W_{R \times 2M}\rangle = \int_B \sum_{b,e} |\sum_{a,f} \overline{H_{af}(B)} K_{ab;fe}(B)|^2\, dB$. Four-term Cauchy–Schwarz gives $0 \le \langle W_{R \times 2M}\rangle \le 4 \langle P_0(0) P_0(R)\rangle$.

4. **Polyakov correlator to vortex ratio (`wilson4D_polyakov_le_flux_sharp`, `wilson4D_polyakov_le_flux_ratio`)**:
   - Disintegrating across direction-$0$ site hyperplanes $x_0 = 0, m$ (`thetaLinkSite0`) and splitting boundary integrands by parity under the $(x_0 = 0, x_3 = 0)$ center flip `sigma0Bdry` decomposes $Z_\varnothing \langle P_0(0) P_0(R)\rangle = J_-(R) + J_-(2m - R)$, where $J_-(0) \le Z_+$, $J_-(2m) \le Z_-$, and $J_-(a + b)^2 \le J_-(2a) J_-(2b)$ for $0 \le a, b \le m$.
   - Applying `log_convex_even_odd_rpow` yields
     $$0 \le \langle P_0(0) P_0(R)\rangle \le \frac{Z_+^{1 - R/(2m)} Z_-^{R/(2m)} + Z_-^{1 - R/(2m)} Z_+^{R/(2m)}}{Z_\varnothing} \le 2 \left(\frac{Z_-}{Z_+}\right)^{R/(2m)} \quad (0 \le R \le m).$$

5. **Master finite-volume and infinite-volume theorems**:
   - Combining Steps 2–4 gives (`wilson4D_rect_loop_le_flux_ratio`, all $\beta \in \mathbb{R}$, $R \le m$, $T' \le 2M$):
     $$|\langle W_{R \times T'}\rangle_{2m, 2M, \beta}| \le 8^{T' / (2M)} \left(\frac{Z_\varnothing - Z_{\{03\}}}{Z_\varnothing + Z_{\{03\}}}\right)^{\frac{R T'}{4 m M}}.$$
   - On cubic even tori ($m = M$), `swap03Link` symmetry (`wilson4D_rect_loop_le_flux_ratio_symm`) improves the edge prefactor to $8^{\min(R, T') / (2m)} \le 8$ uniformly for arbitrary aspect ratios $R / T'$.
   - Passing to the limit along growing even tori with $r_{\mathrm{vort}}(m_k, M_k, \beta) \le C_0 e^{-\sigma \cdot 4 m_k M_k}$ sends both $8^{T'/(2M_k)}$ and $C_0^{R T'/(4 m_k M_k)}$ to $1$, yielding $|\omega(W_{R \times T'})| \le e^{-\sigma R T'}$ (`wilson4D_area_law_of_vortex_decay`).

### 1.3 Failed Routes Documented

1. **Direct 2D $\mathbb{Z}_2$ center-averaging + $L^2$ Cauchy–Schwarz**:
   Averaging over center variables on the $(0, 3)$-plane writes $\langle W_{R \times T'}\rangle = \mathbb{E}_+[\prod_{\mathcal{R}} \tanh K_p]$. Applying Cauchy–Schwarz and 2D chessboard tiling produces $\mathbb{E}_+[\prod_G (\tanh K_p)^2]^{R T' / (2 L_0 L_3)}$, which squares $\tanh K_p$. Because $\mathbb{E}[X^2] \ge (\mathbb{E} X)^2$, this bound sits on the **wrong side** of $Z_- / Z_+ = \mathbb{E}_+[\prod_G \tanh K_p]$ and cannot deduce area-law decay from $Z_- / Z_+$.
2. **Direct direction-$0$ doubling of $W_{R \times 2M}$**:
   Doubling $W_{R \times 2M}$ along axis $0$ without first dominating it by $4 \langle P_0(0) P_0(R)\rangle$ yields the torus-spanning commutator loop $\operatorname{normTrace}([U_{\mathrm{Poly}}^{(3)}, U_{\mathrm{Poly}}^{(0)}])$, which is center-invariant and stays $O(1)$ at weak coupling.
3. **Deducing the confinement flux inequality from `Gromov.Quantum.FluxPair` purity (`strings/purity_independence.lean`)**:
   - *Sign/direction failure*: `FluxPair.Law` + `cost ≤ 1/1000` + `FluxPair.phase` allows the **electric branch**, where $Z_{\{03\}} / Z_\varnothing \to 0$ and $(Z_\varnothing - Z_{\{03\}}) / (Z_\varnothing + Z_{\{03\}}) \to 1$ — the opposite sign of confinement (`electric_branch_purity_countermodel`, `strictly_positive_electric_countermodel`).
   - *Rate failure on the magnetic branch*: even after restricting to the magnetic branch ($a \le 1/2$), `FluxPair.Law.symmetric` yields only linear exponential decay $r_{\mathrm{vort}}(n) \le \frac{64}{3} \exp(-\frac{\log(125/98)}{6 t} n)$ (`flux_pair_magnetic_implies_linear_vortex_decay`). Our explicit model `N_model = 1`, `R_model(a,b,d,t) = (1 + (1/200)^t)^{abd} - 1` satisfies `FluxPair.Law`, `cost N_model R_model 3 ≤ 1/1000`, and all magnetic-branch `FluxPair.phase` hypotheses, yet has $r_{\mathrm{vort}}(n) \ge \frac{1}{2} (1/200)^n$, forcing $(r_{\mathrm{vort}}(2m))^{RT/(4m^2)} \to 1$ for every $R, T \ge 1$ (`magnetic_linear_decay_countermodel`, `vortex_area_vs_linear_threshold`).
   - *Scope note*: Both countermodels refute the **abstract implication** from `FluxPair` purity data to area-law confinement; they are **not** counterexamples to 4D $SU(2)$ Yang–Mills.

---

## 2. Problem 2: Scalar Glueball Casimir Scaling (`strings/casimir.lean`)

- **Scale-invariant observable and $SU(2)/SU(3)$ comparison**:
  For `CasimirData` with $C_2(F)/C_2(\mathrm{adj}) = (N^2 - 1)/(2N^2)$ for $SU(N)$ (`suNCasimir`, giving $3/8$ for $SU(2)$ and $4/9$ for $SU(3)$) and $(2N + 1)/(4(N + 1))$ for $Sp(2N)$ (`sp2NCasimir`, matching $Sp(2) = SU(2)$), $\eta_G = (m_{0^{++}}^2 / \sigma_F) \cdot C_2(F)/C_2(\mathrm{adj})$ is invariant under both Lie-metric rescaling (`eta_lie_metric_invariant`) and physical length rescaling $m \mapsto m/\lambda, \sigma_F \mapsto \sigma_F/\lambda^2$ (`eta_physical_scale_invariant`). Universality predicts $(m^2/\sigma)_{SU(2)} / (m^2/\sigma)_{SU(3)} = 32/27$ (`su2_su3_casimir_ratio`), with explicit interval separation refutation (`casimir_refutation_of_interval_separation`). Agreement for $SU(2)$ and $SU(3)$ does not force universality for all $SU(N)$ (`two_groups_not_universality`).
- **Non-circular definitions and proxy countermodels**:
  - `HasSharpStringTension W σ` defines $\sigma_F$ via the joint $(R, T) \to (\infty, \infty)$ limit of $-\log|W(R, T)|/(RT)$ (uniqueness: `stringTension_unique`; lower bound from area upper bound: `stringTension_ge_of_area_upper_bound`). An area upper bound alone does not determine a sharp tension: we exhibit strictly sharper (`area_bound_not_sharp`), oscillatory non-convergent (`area_bound_no_limit`), and superlinear (`area_bound_superlinear`) countermodels.
  - Using `Stress.TraceLaw` (`trace_result.lean`) and `Fields.adjoint` (`fields.lean`), we prove that every `ContinuumTarget.Theory R` has a nonzero vacuum-centered scalar trace state (`exists_nonzero_centered_trace`), giving a well-defined trace spectral edge `scalarTraceEdge Q` obeying `Final.AtMass Q m → m ≤ scalarTraceEdge Q` (`global_mass_le_scalar_trace_edge`). However, a positive spectral edge need not be an isolated particle pole: `continuousThresholdSpectrum` builds a `Bending.Spectrum` with `edge = m₀ > 0`, `Excited`, and zero atoms everywhere (`continuous_threshold_no_particle_pole`).
- **Testing trace-anomaly sum rules against two peaks and a continuum**:
  - Any positive spectral measure supported on $[m_0^2, \infty)$ obeys $m_0^2 \le M_0/M_{-1} \le M_1/M_0$, with equality iff supported on a single peak (`moment_lower_bounds`, `moment_lower_bound_eq_iff`, `moment_cauchy_schwarz_eq_iff`).
  - **Two-peak test**: for any positive $(M_{-1}, M_0, M_1)$ with $M_0^2 < M_{-1} M_1$ and any $s_1 \in (0, M_0/M_{-1})$, `two_peak_matches_three_moments_any_low_mass` constructs $w_1, w_2 > 0$ and $s_2 = (M_1 - s_1 M_0)/(M_0 - s_1 M_{-1}) > M_0/M_{-1}$ matching all three moments exactly. Hence even exact Casimir scaling of $M_0/M_{-1}$ for $SU(2)$ and $SU(3)$ allows any ratio $r \ne 32/27$ for the actual lightest pole (`two_peak_violates_casimir_ratio`).
  - **Continuum test**: `continuum_matches_moments_any_edge` matches $(M_{-1}, M_0)$ with a zero-atom continuum on $(s_0, \infty)$ for any $s_0 \in [0, M_0/M_{-1})$, and `gapless_continuum_matches_moments` matches all three moments $(M_{-1}, M_0, M_1)$ with a zero-atom **gapless** Gamma density $c s^p e^{-\alpha s}$ on $(0, \infty)$ whose spectral edge is $0$.
  - `eta_decomposition` factors $\eta_{SU(N)}$ into the spectral concentration $m_0^2 / (M_0/M_{-1})$ times $(M_0/M_{-1})/\sigma_F \cdot C_2(F)/C_2(\mathrm{adj})$, isolating the exact dynamical cancellation needed for universality.

---

## 3. Yang–Mills Team Bridge: Neutral Return Amplitudes vs. Flux Sector (`strings/bridge.lean`, `strings/channels.lean`)

Throughout, the externally sourced flux sector $(Z_+, Z_-, r_{\mathrm{vort}}, W_{R \times T'})$ is kept strictly separate from the local neutral Hilbert space and its reflected return amplitudes $Q_\varnothing(F) = \langle F \cdot (F \circ \theta_0)\rangle_\varnothing$.

1. **Sharp constant-1 comparison in the same Wilson law (`wilson4D_periodic_vs_neutral_sq_le_sharp`, `wilson4D_periodic_vs_neutral_of_flux_ratio`)**:
   Splitting the boundary-integrated half-space observable $g_F = g_F^+ + g_F^-$ and half-space partition weight $h = h^+ + h^-$ by `sigma0Bdry` parity gives $I_\varnothing(F) = a + d$, $I_{\{03\}}(F) = a - d$, $Z_\varnothing Q_\varnothing(F) = P + M_g$, $a^2 \le P Z_+$, and $d^2 \le M_g Z_-$. Optimizing the 2-term Cauchy–Schwarz combination yields the **sharp constant-1** inequality at every $\beta \in \mathbb{R}$ and every $m, M \ge 1$:
   $$(\mu_\varnothing(F) - \mu_+(F))^2 \le \frac{Z_-}{Z_+}\, Q_\varnothing(F) = \frac{Z_\varnothing - Z_{\{03\}}}{Z_\varnothing + Z_{\{03\}}}\, Q_\varnothing(F).$$
   Whenever $Q_\varnothing(F) > 0$, this also gives the exact information-flow ceiling $(\mu_\varnothing(F) - \mu_+(F))^2 / Q_\varnothing(F) \le r_{\mathrm{vort}}$ (`wilson4D_flux_ratio_lower_of_neutral_shift`). Under `flip3Slice 0` invariance (automatic strictly inside `isSitePosLink0`), `wilson4D_neutral_return_bounds_projected_return` further proves $0 \le Q_+(F) \le (Z_\varnothing / Z_+) Q_\varnothing(F) \le 2 Q_\varnothing(F)$.
2. **Simultaneous control and continuum refinement**:
   `wilson4D_joint_wilson_and_neutral_control` binds the rectangular Wilson loop and the neutral expectation shift to the same `wilsonVortexRatio m M β`. Because the neutral shift depends only on the separated reflected return amplitude $Q_\varnothing(F_k)$ and **not** on $\|F_k\|_\infty$, it survives continuum refinement whenever $Q_\varnothing(F_k)$ stays bounded and `wilsonVortexRatio → 0` (`wilson4D_refinement_shift_vanishes`), and transfers `Periods.Linked` on the total probe family `Final.probes Q` into a sharp continuum mass gap `Final.AtMass Q m` via `ym_mass_gap.final` (`continuum_mass_gap_of_wilson_flux_refinement`).
3. **Necessity of totality (`single_channel_gap_leaves_other_channels_open`)**:
   On `ChannelHilbert := lp (fun _ : ℕ => ℂ) 2`, `multiChannelSector m₀ hm₀` constructs a full `ContinuumTarget.Sector` with vacuum $e_0$, an isolated scalar particle at $e_1$ of mass $m_0 > 0$, an independent exact area-law Wilson loop of tension $\sigma > 0$, and an orthogonal neutral tower $\{e_{n+2}\}$ at energies $1/(n+1) \to 0$, proving $\forall \delta, \neg S.\mathrm{HasGap}\,\delta$. This is a counterexample to single-channel/string-tension sufficiency, **not** to 4D Yang–Mills.

---

## 4. Remaining Obligations (First Missing Estimates for the Yang–Mills Team)

1. **First missing estimate for Wilson confinement (Problem 1, all $\beta > 0$)**:
   Prove that for every fixed $\beta > 0$, there exist $C_0(\beta), \sigma_\beta > 0$ such that on growing even 4-tori $(2 m_k, 2 M_k)$,
   $$\operatorname{wilsonVortexRatio}(m_k, M_k, \beta) = \frac{Z_\varnothing(2 m_k, 2 M_k, \beta) - Z_{\{03\}}(2 m_k, 2 M_k, \beta)}{Z_\varnothing(2 m_k, 2 M_k, \beta) + Z_{\{03\}}(2 m_k, 2 M_k, \beta)} \le C_0(\beta)\,\exp(-\sigma_\beta \cdot 4 m_k M_k).$$
   Once supplied, `wilson4D_area_law_of_vortex_decay` immediately yields $|\omega(W_{R \times T'})| \le \exp(-\sigma_\beta R T')$ for all $R, T' \ge 1$ (and extending from even tori to arbitrary periodic limits requires uniformity across odd/even parities or uniqueness of the infinite-volume Gibbs state).
2. **First missing estimate for the continuum mass gap via `continuum_mass_gap_of_wilson_flux_refinement`**:
   Along a continuum-refinement trajectory $(2 m_k, 2 M_k, \beta_k)$ with $\operatorname{wilsonVortexRatio}(m_k, M_k, \beta_k) \to 0$, realize every probe $y \in \mathrm{Final.probes}\,Q$ at separations $s, s + h, s + 2h$ by half-space observables $F_k$ with uniformly bounded separated reflected return amplitudes $Q_\varnothing(F_k)$ whose projected expectations satisfy `Periods.Linked` (e.g., via a uniform weak-coupling purity seed `cost ≤ 1/1000` at bounded physical duration).
3. **First missing estimates for scalar glueball Casimir scaling (Problem 2)**:
   Construct the continuum theories for the relevant confining gauge groups, establish both the sharp asymptotic tension $\sigma_F(G)$ and the isolated scalar glueball pole $m_{0^{++}}(G)$ non-circularly, and bound the spectral-concentration ratio $m_{0^{++}}(G)^2 / (M_0/M_{-1})$ together with $(M_0/M_{-1}) / \sigma_F(G)$ across groups.

---

## 5. Verification Record

Run from repository root `/home/antigravity/adambetka2/gromov-conjectures` using the pinned toolchain (`leanprover/lean4-nightly:nightly-2026-12-13`):

1. **Forbidden-token scan** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `set_option linter.*`) across `ym/lean/ym_mass_gap/strings.lean` and `ym/lean/ym_mass_gap/strings/`: **0 matches**.
2. **`lake build +ym_mass_gap.strings`**: succeeded (7856 jobs).
3. **`./checks/run.sh ym_mass_gap.strings ym/lean/ym_mass_gap/strings here`**: **PASSED** (exit code 0):
   - `statement_audit.lean`: passed with `-DwarningAsError=true`.
   - `audit.lean`: passed with `-DwarningAsError=true`; checked **57 theorem roots**, axioms exclusively `[propext, Classical.choice, Quot.sound]`.
   - `leanexport` + `lake check --from-export ... --paranoid`: **all 4 kernels accepted all 53,132 declarations** (`Lean paranoid`, `con-leche`, `con-ron`, `Lean default`).
4. **`./verify.sh ym-final`**: **PASSED** (exit code 0; 7840 jobs):
   - Checked **57 theorem roots**, axioms exclusively `[propext, Classical.choice, Quot.sound]`.
   - `leanexport` + `lake check --from-export ... --paranoid`: **all 4 kernels accepted all 53,042 declarations** (`Lean paranoid`, `con-leche`, `con-ron`, `Lean default`).
