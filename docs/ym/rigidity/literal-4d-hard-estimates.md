# Literal 4D $SU(2)$ Hard Analytical Estimates: Temporal-Axial Perron–Frobenius Decay, 4D O'Neill–GTG Curvature, and Concrete $2^4$-Block Weak-Coupling RG

[Quantum rigidity](../quantum-rigidity.md) · [Checks and scripts](checks.md) · [Crossover assumptions](crossover.md)

This note documents the **strictly non-bridge, unconditional analytical inequalities** proved directly on the literal 4D $SU(2)$ Wilson lattice (`Config4 L T`, `wilsonAction4`, `wilsonDefect4`, `wilsonExpect4`, `wilsonCov4`, `polyakovLoop4`, `SmallField4`, `quadCurv4`, `configHaar4`, `covLap4D`) in Modules 38, 39, and 44 ([sharp_4d_su2_decay_and_oneill.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/sharp_4d_su2_decay_and_oneill.lean), [literal_4d_weak_rg_block.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/literal_4d_weak_rg_block.lean), [curved_polchinski_and_4d_hessian.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/curved_polchinski_and_4d_hessian.lean)), the deletion of the auxiliary existential measure hypothesis `hlap` via `laplace_tail_kills_strip`, and the concrete falsifications observed in [hard_4d_gtg_attacks_lab.py](../../../ym/experiments/hard_4d_gtg_attacks_lab.py), [path1_path2_falsification_probe.py](../../../ym/experiments/path1_path2_falsification_probe.py), [polchinski_sl_4d_falsification.py](../../../ym/experiments/polchinski_sl_4d_falsification.py), and [polchinski_multiplaq_truth_test.py](../../../ym/experiments/polchinski_multiplaq_truth_test.py).

---

## 1. Unconditional Literal 4D Strong-Coupling Push (`0.1283 → 0.1582 → 0.2122`, $O(1)$ Polyakov Prefactor)

### 1.1 Zero-Arccos 4th-Moment Schwinger–Dyson & Degree-4 Riccati Subsolution $v_4(r)$
In [sharp_4d_su2_decay_and_oneill.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/sharp_4d_su2_decay_and_oneill.lean):
- `su2_poly_schwinger_dyson`: for every $C^1$ function $p : \mathbb{R} \to \mathbb{R}$,
  $$\int_{SU(2)} \bigl((r p(u_0) + p'(u_0))(1 - u_0^2) - 3 u_0 p(u_0)\bigr) e^{r u_0}\, d\mu_{\mathrm{Haar}}(u) = 0.$$
- `su2_fourth_moment_identities`: for all $r > 0$,
  $$\mathbb{E}_r[1 - u_0^2] = \frac{3 m(r)}{r}, \qquad \mathbb{E}_r[(1 - u_0^2)^2] = \frac{15(r - 4 m(r))}{r^3}.$$
- `su2Mean_ge_v4_rational`: the explicit degree-4 rational Riccati subsolution
  $$v_4(r) = \frac{r^4 + 4r^3 + 12r^2 + 12r}{r^4 + 6r^3 + 18r^2 + 48r + 48} \le m(r) \qquad (\forall r \ge 0)$$
  has strictly positive Riccati residual numerator $r^5(r^3 + 18r + 36) \ge 0$ and satisfies the all-positive SOS bound $v_4^2 + \frac{9 v_4^3}{5(r - 4 v_4)} \ge \frac{13}{20}$.
- `su2_radial_semicircle_var_le_seven_twentieths` & `su2_boltzmann_chordal_w1_sharp`: two-step Cauchy–Schwarz Hölder yields $\operatorname{Var}_r(u_0) + \operatorname{Var}_r(\sqrt{1 - u_0^2}) \le \frac{7}{20}$ and the zero-arccos, zero-Bessel global $S^3$ chordal-$W_1$ constant $\sqrt{3/20} \approx 0.3873$ (improving $\sqrt{3}/4 \approx 0.4330$), giving literal full-torus decay on $0 < \beta < \sqrt{15}/27 \approx 0.1434$.

### 1.2 Exact Periodic Temporal-Axial Perron–Frobenius Gauge Fixing
On the literal periodic 4D torus `Config4 L T` ($L, T \ge 2$):
- `gaugeTransform4_temporalAxial_eq_one` & `wilsonCov4_temporal_axial_reduction`: fixing the $L^3(T - 1)$ temporal links (`e.2 = 3 ∧ t < T - 1`) to $1$ preserves `wilsonExpect4` and `wilsonCov4` identically for all continuous gauge-invariant observables.
- `axialFreeStapleMult4_pf_row_sum`: assigning weight $w_t = -2 + \sqrt{10} \approx 1.1623$ to surviving temporal links ($t = T - 1$) and $1$ to spatial links reduces the uniform-in-$(L, T)$ weighted staple row sum from $18$ down to $10 + 2\sqrt{10} \approx 16.3246$.
- `polyakovHol4_fixTemporalAxial4`: every Polyakov holonomy collapses to a single surviving link `U ((x, T - 1), 3)`, eliminating the factor of $T$ from the prefactor!
- Combined with the zero-arccos constant $\sqrt{3/20}$ (`wilson4D_temporal_axial_weighted_decay`, `wilson4D_polyakov_confinement_axial_uniform`):
  $$0 < \beta < \frac{\sqrt{5}}{(5 + \sqrt{10})\sqrt{3}} \approx 0.158166 \quad (11.39\times \tfrac{1}{72}),$$
  with $O(1)$ prefactor $4(-2 + \sqrt{10}) \approx 4.65$ independent of both $L$ and $T$.
- Combined with Module 37's vMF-mollified Barta–Darboux $S^3$ constant $1/(2\sqrt{3}) \approx 0.2887$ (`wilson4D_temporal_axial_barta_darboux_decay`, `wilson4D_polyakov_confinement_axial_barta_darboux`):
  $$0 < \beta < \frac{\sqrt{3}}{5 + \sqrt{10}} \approx 0.212196 \quad (15.28\times \tfrac{1}{72}),$$
  strictly surpassing isotropic Barta–Darboux ($\sqrt{3}/9 \approx 0.19245$, prefactor $4T$) in both coupling threshold (+10.3%) and uniform $O(1)$ prefactor $4(-2 + \sqrt{10})$.

---

## 2. Discrete 4D O'Neill–GTG Curvature & Honest Falsifications

- **Unconditional Lean theorem (`su2AdMat_orth_and_mul`, `covLapAdjoint4D_dirichlet_and_ker`, `oneill_gtg_ad_invariance_and_su2_vs_u1_dichotomy`)**: on the literal 4D orbit space $SU(2)^E / SU(2)^V$, the adjoint covariant Laplacian $\Delta_U = d_U^* d_U$ is symmetric positive semidefinite with exact kernel $\ker(\Delta_U) = \{\varepsilon : \varepsilon_x = \operatorname{Ad}(U_e) \varepsilon_{x+\hat{\mu}}\}$, the O'Neill horizontal Ricci quadratic form is nonnegative and $\operatorname{Ad}$-invariant, and it is strictly positive on explicit divergence-free 4D horizontal modes for $SU(2)$ while vanishing identically for $U(1)$.
- **Falsified in Python ([hard-4d-gtg-attacks.txt](../../../ym/data/hard-4d-gtg-attacks.txt))**:
  1. **Naive pointwise Bakry–Émery on $SU(2)^E / SU(2)^V$**: on thermalized 4D $2^4$ $SU(2)$ lattices across $\beta \in \{0.5, 1.5, 2.2, 3.0\}$, $\operatorname{Ric}_A \in [0.24, 1.59]$ is strictly positive on all horizontal modes, **but** the horizontal Wilson Hessian has negative eigenvalues down to $-2.23$ ($\beta = 1.5$) and $-2.48$ ($\beta = 2.2$) due to large-field plaquettes ($\theta > \pi/2$). Pointwise $\operatorname{Ric}_{S^3} + \operatorname{Ric}_A + H_{W,\mathrm{hor}} \ge \lambda I$ fails; intermediate-coupling spectral gap requires non-pointwise (e.g., multiscale / large-field-excised) control.
  2. **Naive real-contour complex-$\beta$ reweighting**: $\operatorname{Re} Z(\beta + iy)/Z(\beta) = \mathbb{E}_\beta[\cos(y S)]$ decays as $O(V^{-1/2})$ without an explicit $SL(2, \mathbb{C})$ contour deformation or complex polymer contraction.

---

## 3. Concrete Literal 4D Weak-Coupling $2^4$-Block RG Estimates

In [literal_4d_weak_rg_block.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/literal_4d_weak_rg_block.lean) (all unconditional on literal `Config4 (2*L) (2*T)` and `Site4 L L`):
1. **`blockTreeGauge4D_fixes_tree_and_preserves_haar` & `blockTreeGauge4D_smallField_link_bounds`**: explicit 15-link spanning-tree gauge fixing per $2^4$ block preserves `configHaar4 (2*L) (2*T)` identically via Fubini + Haar invariance, and forces EVERY intra-block link of $U \in \mathrm{SmallField4}(2L, 2T, \eta)$ to satisfy
   $$\mathrm{su2ChordDist}(U'_e, 1) \le 3\sqrt{2\eta}, \qquad \mathrm{su2ChordSq}(U'_e, 1) \le 18\eta, \qquad 1 - (U'_e)_0 \le 9\eta.$$
2. **`su2_plaquette_exact_cubic_quartic_remainders`**: pure-quaternion expansion remainders (zero `arccos`, zero BCH series) on $\|(u_k)_{\mathrm{im}}\| \le r \le 1/2$:
   $$\bigl|(1 - P_0) - \tfrac{1}{2}|\operatorname{Im} P|^2\bigr| = \tfrac{1}{2}(1 - P_0)^2, \qquad \|\operatorname{Im} P - F_{\mathrm{lin}}\| \le 18 r^2, \qquad \|\operatorname{Im} P - F_{\mathrm{quad}}\| \le 28 r^3.$$
3. **`su2_haar_projection_jacobian_sandwich`**: on $1 - u_0 \le \eta < 1/2$, $1 \le (1 - |\operatorname{Im} u|^2)^{-1/2} \le (1 - 2\eta)^{-1/2}$.
4. **`wilson4D_small_large_integral_split` & `wilson4D_single_step_blocked_fluctuation_bounds`**: exact small/large integral split directly on `configHaar4 (2*L) (2*T)` with two-sided quadratic curvature sandwich (`β/(2-η)` vs. `β/2`), large-field complement bound $\le e^{-\beta\eta}$, and multi-block stratum bound $\le e^{-\beta\eta|\Omega|}$.
5. **`covLap4D_combes_thomas_propagator_decay`**: for every $L \ge 3$, every unitary background $U$, and every $m^2 > 0$, $H = \mathrm{covLap4D}(U) + m^2 I$ is invertible ($H H^{-1} = I$) and obeys the volume- and background-uniform Combes–Thomas bound
   $$\|H^{-1}(x, y)\| \le \frac{2}{m^2} \exp\!\bigl(-\log(1 + m^2/16)\, \mathrm{siteDist4}(x, y)\bigr).$$

---

## 4. Exact 4D Antipodal Wilson Hessian (`-24 β`), Curved-Manifold Polchinski Gap, and the Single-Scale Surface-Entropy Bottleneck

In Module 44 ([curved_polchinski_and_4d_hessian.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/curved_polchinski_and_4d_hessian.lean)), together with the numerical falsification probes ([path1_path2_falsification_probe.py](../../../ym/experiments/path1_path2_falsification_probe.py), [polchinski_sl_4d_falsification.py](../../../ym/experiments/polchinski_sl_4d_falsification.py), [polchinski_multiplaq_truth_test.py](../../../ym/experiments/polchinski_multiplaq_truth_test.py)):
1. **`su2_plaquette_antipodal_second_deriv_exact`**: for every unit axis $n \in S^2$, every four links $U_1, U_2, U_3, U_4 \in SU(2)$, and all tangent speeds $c_1, c_2, c_3, c_4 \in \mathbb{R}$,
   $$\left.\frac{d^2}{dt^2}\right|_{t=0}\bigl(1 - P(t)_0\bigr) \ge -4(c_1^2 + c_2^2 + c_3^2 + c_4^2),$$
   with **sharp attainment** $-16$ at the antipodal plaquette $U_1 = -1,\ U_2 = U_3 = U_4 = 1$, $c = (1, 1, -1, -1)$.
2. **`wilsonDefect4_second_deriv_lower_bound_24`**: summing over all 6 plaquettes per link on literal 4D `Config4 L T` ($\beta \ge 0$),
   $$\left.\frac{d^2}{dt^2}\right|_{t=0} \bigl(\beta\,\mathrm{wilsonDefect4}(U_t)\bigr) \ge -24\beta \sum_{e} c(e)^2$$
   uniformly in volume $L^3 T$, pinning down the exact bare Bakry–Émery threshold $\beta < 1/12$ against $\operatorname{Ric}_{S^3} = 2$.
3. **`curved_polchinski_poincare_of_nonconvex_kappa` & `su2_vs_u1_polchinski_curvature_floor`**: if a curved-manifold Polchinski flow has $V'(t) = -2 E(t)$, $V(t) \to 0$, and $E'(t) \le -2\kappa(t)E(t)$ with bare non-convexity $\kappa(t) \ge -M$ on $[0, t_*]$ recovering to $\kappa(t) \ge \kappa_\infty > 0$ on $[t_*, \infty)$, then
   $$V(0) \le \left(\frac{e^{2Mt_*} - 1}{M} + \frac{e^{2Mt_*}}{\kappa_\infty}\right) E(0).$$
   On $S^3$ ($\operatorname{Ric} = 2$), any heat-smoothed potential with $\operatorname{Hess} V_t \ge -h$ ($h < 1$) yields strictly positive Polchinski curvature $2 - 2h > 0$, whereas on $S^1$ ($\operatorname{Ric} = 0$) it stays $\le 0$.
4. **Exact Center of the Remaining Clay Bottleneck** (quantified in [polchinski-sl-4d-falsification.txt](../../../ym/data/polchinski-sl-4d-falsification.txt) and [polchinski-multiplaq-truth.txt](../../../ym/data/polchinski-multiplaq-truth.txt)):
   - Every **single-scale / bare-link** mechanism (single-link Dobrushin, bare Bakry–Émery $\beta < 1/12$, ultralocal curved Polchinski $e^{t\Delta_{(S^3)^E}}$, embedded link-level stochastic localization whose operator norm grows $2.22 \to 4.23$ from $2^3\times 2$ to $3^3\times 2$ at $\beta = 2.2$, and bare closed-surface character expansion) hits the same wall before $\beta \approx 2.2$: ultralocal heat flow $e^{t\Delta_{(S^3)^E}}$ leaves closed 2-surfaces ($\partial\Sigma = \emptyset$) completely undamped ($e^{0\cdot t} = 1$), while at $\beta = 2.2$, $u_{1/2}(2.2) = 0.4645$ loses to 4D closed-surface entropy.
   - Crossing $\beta \approx 2.2$ and proving continuum physical-unit survival therefore requires a genuinely **scale-changing** mechanism: either iterated non-Abelian multiscale RG (iterating Module 39's block-spin step or a gauge-invariant blocked-holonomy Polchinski flow) or a coupled scale-doubling finite-volume step $(\beta, L) \to (\beta + \Delta\beta, 2L)$ on the Giusti–Meyer shifted-boundary ratio $Z_{\mathrm{shift}}/Z_{\mathrm{per}}$.

---

## 5. Literal 4D Asymptotic Freedom (Module 45), Quaternionic Benignity & Gross Pinned Bridges (Module 47), and Honest Exhaustion of the Benignity Extension

In Modules 45 and 47 ([asymptotic_freedom_4d.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/asymptotic_freedom_4d.lean), [quaternionic_benignity_4d.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/quaternionic_benignity_4d.lean)), together with the acid tests ([conjecture_acid_test_134.py](../../../ym/experiments/conjecture_acid_test_134.py), [gate_test_blocks_and_decimation.py](../../../ym/experiments/gate_test_blocks_and_decimation.py), [verify_quaternionic_benignity_and_gap.py](../../../ym/experiments/verify_quaternionic_benignity_and_gap.py), [test_extension_4d_block_rg.py](../../../ym/experiments/test_extension_4d_block_rg.py), [verify_mk_4d_wrong_sign.py](../../../ym/experiments/verify_mk_4d_wrong_sign.py)):

1. **Exact 4D `SU(2)` vs. `U(1)` Paramagnetic Anti-Screening (Module 45, 9 theorems):**
   - Exact 2nd variation `wilsonDefect4_second_variation_exact = wilsonKinetic4 + wilsonParamag4`; Abelian small-field convexity `wilsonHess4_nonneg_of_abelian_smallField`.
   - Seam-free periodic constant-magnetic-flux background `constFluxBg4_su2_vs_u1_instability`: `U(1)` strictly positive while `SU(2)` has exact negative paramagnetic mode `(L³ * T) * (2 cos α - 4 sin α) < 0`.
   - Exact matrix log-det anti-screening `chiral_paramagnetic_logdet_antiscreening` and literal 4D `su2_4d_covLap_paramagnetic_antiscreening`: $\frac{1}{2}\log\det(K_B + P_B) - \frac{1}{2}\log\det K_B \le -\frac{2}{(16 + m^2)^2}\sum_x F_B(x)^2 < 0$ (vs. $= 0$ for 4D $U(1)$).
2. **Exact Quaternionic Transverse-Rotation Benignity, 4D Site-Star, 5-vs-4 Theorem, and Gross Pinned Bridges (Module 47, 10 theorems):**
   - `edgeDefect_diff_eq_half_transverse_hess` & `graph_abelian_local_min_is_global_min_su2`: exact edge-by-edge identity proving every Abelian-holonomy 2nd-order local minimum on **any** finite graph is globally optimal in $SU(2)^V$.
   - `wilsonDefect4_siteStar_diff_exact`, `wilsonDefect4_siteStar_no_abelian_metastability`, and `wilsonDefect4_siteStar_su2_destroys_u1_metastable`: exact 24-plaquette $K_{2,2,2,2}$ decomposition on literal 4D `Config4 L T` ($L, T \ge 3$), zero Abelian metastability, and explicit 16-corner witness `u1MetaConfig4 L T x` that is a suboptimal $U(1)$ local minimum destroyed by an $SU(2)$ negative mode.
   - `nonabelian_4vertex_local_min_is_global_min_su2`: 5-vs-4 Quaternionic Dimension Theorem ($\dim(\mathbb{R}^4 \times \mathbb{R}) = 5 > 4$) proving **arbitrary non-Abelian** 4-vertex $SU(2)$ systems have zero spurious local minima.
   - `pinnedBridgeSU2_critical_const_im`, `pinnedBridgeSU2_local_min_is_global_min`, and `pinnedBridgeSU2_long_geodesic_index_ge_2`: Gross (1991) discrete $N$-link pinned $SU(2)$ bridge global optimality for all $N \ge 1, g \in SU(2)$, exact Morse index $\ge 2$ (`2(cos(θ/N) - cos(π/N)) S_sin < 0`) on long geodesics $\theta \in (\pi, N\pi/2)$ (while $U(1)$ is metastable), and barrier-free $S^2$ antipodal manifold at $g = -1$.
3. **Honest Falsification — Why Extending Benignity / Pinned-Loop / MK Decimation Does NOT Close the 4D Mass Gap:**
   - **Breaks above 4 vertices on non-Abelian 4D blocks** ([test-extension-4d-block-rg.txt](../../../ym/data/test-extension-4d-block-rg.txt)): on literal 4D `[0,2]^4`, the 8-link site-star develops non-Abelian spurious local minima at moderate field $\epsilon = 0.6$ (`2/50`, gap `0.472`) and Haar (`1/50`, earlier `1/200`), and the full 152-link interior develops spurious local minima at $\epsilon = 0.5$ (`3/15`, gap `0.514`), $\epsilon = 0.8$ (`3/15`, gap `0.228`), and Haar (`2/15`, gap `1.346`). Global benignity therefore **cannot** eliminate Balaban's large-field/small-field split.
   - **Zero spurious local minima $\not\Rightarrow$ single-scale 4D gap**: pure $\mathbb{Z}_2$ frustrated $K_4$ still has equal-energy degenerate minima with midpoint barriers (`5/40`), a $\mathbb{Z}_2$ vortex boundary drives the 4D star's minimum physical Hessian eigenvalue to `0.00000`, and the harmonic ($\beta\to\infty$) 4D 8-link star $\ell_1$ boundary sensitivity is `2.0000 > 1` (`4.0000 > 2.0` on a 2-link coarse line), matching the asymptotic-freedom no-go ($m_{\mathrm{lat}}(\beta) \asymp C e^{-\frac{3\pi^2}{11}\beta}$) against any single-scale tensorization.
   - **4D Migdal–Kadanoff wrong sign at large $\beta$** ([verify-mk-4d-wrong-sign.txt](../../../ym/data/verify-mk-4d-wrong-sign.txt)): both Migdal ($\Delta\beta \to +3/8$) and Kadanoff ($\Delta\beta \to +3/2$) screen instead of anti-screen at large $\beta$ in 4D.

---

## 6. Hypothesis Deletion (`hlap` Removed) & Honest Clay Status

- `laplace_tail_kills_strip` eliminates the auxiliary existential compactly supported measure hypothesis `hlap` from `stripped_continuum_calibration_to_spectrum`, `three_regime_concrete_4d_gtg_to_stripped_gap`, and `openai_wightman_gap_of_calibration`, replacing it directly with positive-energy Laplace-tail decay $\int_{E>0} e^{-Et}\, d\nu(E) \le A e^{-\delta t}$.
- **Clay Millennium status: NO (still open).** Three concrete analytical barriers remain open unconditionally on literal 4D $SU(2)$:
  1. **Intermediate crossover window (`0.278` → `β_crit`)**: proving a volume-uniform positive mass gap / finite-block mixing contraction across the $\beta \approx 2.2$ crossover (past the single-scale closed-surface entropy barrier).
  2. **Iterated multi-step 4D UV RG flow**: iterating the single-step small/large-field block integration from arbitrarily large $\beta_0$ down to a fixed finite $\beta_{\mathrm{crit}}$ with full non-Abelian background gauge-fixing and BKAR polymer closure.
  3. **Continuum limit survival**: proving that the lattice mass gap survives in physical units $m_{\mathrm{phys}} = \lim m_{\mathrm{lat}}(\beta) / a(\beta) > 0$ and satisfies the Wightman clustering / Laplace-tail calibration hypotheses.
