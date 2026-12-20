# Concrete 4D SU(2) lattice assembly, chordal-$W_1$ push, GTG crossover simplification, and stripped OpenAI wiring

[Concrete 4D weak/strong lattice](../../../ym/lean/ym_mass_gap/quantum_rigidity/concrete_4d_weak_lattice.lean) · [GTG crossover simplification](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossover_simplification.lean) · [Stripped OpenAI adapter](../../../ym/lean/wightman/openai_continuum_adapter.lean) · [Statement checks](../../../ym/lean/ym_mass_gap/quantum_rigidity/statement_audit.lean) · [Axiom checks](../../../ym/lean/ym_mass_gap/quantum_rigidity/audit.lean)

Modules 32 (`Concrete4DWeakLattice`, 12 audited roots) and 33 (`GTGCrossoverSimplification`, 11 audited roots) together with the extended `OpenAIContinuumAdapter` (8 audited roots) advance three concrete fronts:

1. **Literal 4D weak- and strong-coupling `SU(2)` lattice assembly** directly on `Config4 L T`, `wilsonAction4`, `wilsonCov4`, and `covLap4D`.
2. **Crossover simplification via exact zero-Bessel $S^3$ Riccati barriers, literal 4D chordal-$W_1$ Dobrushin, all-$\beta$ non-freezing GTG curvature floors, and Heine–Borel compactness.**
3. **Direct wiring into the three pinned, unmodified upstream OpenAI continuum interface files** (`YangMills.Geometry`, `YangMills.Wightman`, `YangMills.WilsonLattice`) with 100% of OpenAI's UV perturbative machinery stripped away.

None of these results claims an unconditional proof of the Clay Millennium Yang–Mills mass-gap problem; every conditional dynamical input is stated explicitly in the theorem signatures below.

---

## 1. Unconditional literal 4D `SU(2)` strong-coupling upgrades (`8×` and `9.24×` beyond `1/72`)

Earlier formalizations on the literal 4D `SU(2)` Wilson measure (`wilson4_d.lean`) used a single-link density-ratio Dobrushin bound that contracted only for $0 < \beta < 1/72 \approx 0.0139$.

* **Total-variation upgrade to $0 < \beta < 1/9 \approx 0.1111$ (`8×` wider):**
  Using `wilsonAction4_update_eq_staple` and `singleLinkCond_wilsonAction4_eq_su2Expect`, changing any neighbor link $e' \neq e$ shifts the 4D staple sum by at most $\operatorname{stapleMult}_4(e, e') \cdot \|U_{e'} - V_{e'}\| \le 2\,\operatorname{stapleMult}_4(e, e')$ (`stapleSum4_diff_norm_le`, with exact row sum $\sum_{e'} \operatorname{stapleMult}_4(e, e') \le 18$ and nearest-neighbor support $\operatorname{siteDist}_4(e.1, e'.1) \le 1$). Combining this with the uniform $S^3$ TV sensitivity $1/4$ (`dobrushin_paramagnetic_shift_bridge.lean`) gives `wilson4D_strong_coupling_decay_one_ninth` and `wilson4D_polyakov_confinement_one_ninth` directly on literal `wilsonCov4 L T β` for all $L, T \ge 2$ and $0 < \beta < 1/9$ at decay rate $-\log(9\beta) > 0$.

* **Zero-arccos $S^3$ chordal-$W_1$ contraction ($\sqrt{3}/4$) and upgrade to $0 < \beta < 2/(9\sqrt{3}) \approx 0.1283$ (`9.24×` wider):**
  For any chordal 1-Lipschitz observable $f : SU(2) \to \mathbb{R}$, an exact Haar-preserving reflection $u^* = e_i u^{-1} e_i^{-1}$ yields the transverse bound $|\mathbb{E}_{r e_0}[f(u) u_{i+1}]| \le 1/4$ (`su2_transverse_chordal_w1_le_quarter`), while $SO(3)$ conjugation averaging onto a single meridian yields the radial covariance bound $|\operatorname{Cov}_{r e_0}(f, u_0)| \le 1/(2\sqrt{2})$ (`su2_radial_chordal_w1_le_inv_two_sqrt_two`), avoiding `Real.arccos` completely. Combining radial and transverse components gives the global chordal-$W_1$ Lipschitz constant $\sqrt{3}/4$ (`su2_boltzmann_chordal_w1_lipschitz`), which eliminates the TV diameter factor $2$ and upgrades literal 4D exponential decay and Polyakov confinement (`wilson4D_chordal_w1_strong_coupling_decay`, `wilson4D_polyakov_confinement_chordal_w1`) all the way to $0 < \beta < 2/(9\sqrt{3}) \approx 0.12830$ (and axial threshold $2/(7\sqrt{3}) \approx 0.16496$).

---

## 2. Concrete literal 4D `SU(2)` weak-coupling lattice assembly

In `Concrete4DWeakLattice`, the weak-coupling small-field / large-field and covariant-Laplacian structures are instantiated directly on literal 4D `Config4 L T`:

* **Arccos-free plaquette coercivity (`su2_algebraic_plaquette_coercivity`):**
  For every $P \in SU(2)$ with $1 + P_0 > 0$, $1 - P_0 = |\vec{P}|^2 / (1 + P_0)$, yielding the exact two-sided quadratic sandwich $\frac{1}{2}|\vec{P}|^2 \le 1 - P_0 \le \frac{1}{2 - \eta}|\vec{P}|^2$ whenever $1 - P_0 \le \eta < 1$.
* **Gauge-invariant 4D small-field set (`wilsonDefect4_gauge_invariant_and_coercive`):**
  `wilsonDefect4 U ≥ 0` and `SmallField4 L T η` are strictly invariant under `gaugeTransform4 g U`, `SmallField4 L T η` is closed (hence Borel measurable), and $\frac{1}{2} Q_{\mathrm{4D}}(U) \le S_{\mathrm{def}}(U) \le \frac{1}{2-\eta} Q_{\mathrm{4D}}(U)$ on `SmallField4 L T η`.
* **Literal 4D $2^4$-block Peierls bound (`wilson4D_multiblock_peierls_partition_bound`):**
  Under the canonical 4D blocking map `blockSite4 : Site4 (2*L) (2*T) → Site4 L T`, any configuration whose large-field blocks contain $\Omega$ satisfies $\eta |\Omega| \le S_{\mathrm{def}}(U)$ and $e^{-\beta S_{\mathrm{def}}(U)} \le e^{-\beta\eta|\Omega|}$.
* **Literal 4D periodic-torus covariant Laplacian (`covLap4D_hermitian_psd_and_traces`):**
  For every $L \ge 3$ and unitary background $U : \operatorname{Link}_4(L, L) \to U(1)$, `covLap4D U` is Hermitian, positive semidefinite as the sum of squared 4D covariant link differences, and has strictly field-independent first two traces $\operatorname{Tr}(\Delta_U) = 8 L^4$ and $\|\Delta_U\|_{\mathrm{HS}}^2 = 72 L^4$.

---

## 3. GTG & Riccati crossover simplification

In `GTGCrossoverSimplification`, the crossover window $[2/(9\sqrt{3}), \beta_{\mathrm{crit}}]$ is analyzed without special functions (zero Bessel $I_n$ approximations):

* **Exact all-$r$ two-sided $S^3$ Riccati sandwich:**
  From `su2Mean_hasDerivAt_riccati`, `su2Mean_le_riccati_upper` proves
  $$u(r) \le w_{\mathrm{up}}(r) = \frac{2r}{\sqrt{4r^2 + 9} + 3} < \frac{2r}{2r + 3} \qquad (r > 0),$$
  while the general Riccati subsolution principle (`su2Mean_ge_of_riccati_subsolution`) gives both the asymptotic barrier $1 - \frac{3}{2r} \le u(r)$ (`su2Mean_ge_asymptotic_lower`, residual $+\frac{3}{4r^2} > 0$) and the global rational subsolution
  $$v_3(r) = \frac{2r^2 + 6r}{2r^2 + 9r + 24} \le u(r) \qquad (r \ge 0)$$
  (`su2Mean_ge_rational_subsolution`, exact positive residual numerator $45 r^2 + 30 r > 0$).
* **Zero-Bessel 4D character-decimation contraction:**
  * Pure 4D $SU(2)$ decimation obeys $u(4\beta)^4 < u(\beta)$ unconditionally for all $0 < \beta \le 19/20$ (`su2_pure_4d_character_decimation_contraction`, proved via an exact positive 8-term Bernstein decomposition at $t \le 137/200$), contrasted with Abelian $U(1)$ failing near $\beta \approx 0.48$.
  * With any paramagnetic anti-screening shift $\gamma_2 \ge 1$, $u(4(\beta - \gamma_2))^4 < u(\beta)$ holds unconditionally for **every $\beta > \gamma_2$ on the entire half-line $(\gamma_2, \infty)$** (`su2_paramagnetic_shifted_character_all_beta_contraction`).
* **All-$\beta$ literal 4D non-freezing GTG floor (`wilson4D_all_beta_defect_and_chordal_floor`):**
  For every $n \ge 2$ and $\beta \ge 0$, $\frac{1}{4\beta + 1} \le \frac{1}{6 n^4}\mathbb{E}_{n,\beta}[S_{\mathrm{def}}]$ and $\frac{2}{4\beta + 1} \le \frac{1}{6 n^4}\mathbb{E}_{n,\beta}[\sum_{x,p} d_{\mathrm{chord}}(P_{x,p}, 1)^2]$.
* **Heine–Borel compact reduction (`heine_borel_crossover_uniform_ds_contraction`):**
  On any closed crossover interval $[\beta_{\mathrm{lo}}, \beta_{\mathrm{hi}}]$, pointwise finite-block Dobrushin–Shlosman mixing ($\forall \beta \in [\beta_{\mathrm{lo}}, \beta_{\mathrm{hi}}], \exists L, \alpha_L(\beta) < 1$) with continuous $\alpha_L$ automatically yields a single uniform finite block ceiling $L_{\max}$, a single uniform contraction factor $\theta_{\max} \in (0, 1)$, and a uniform decay floor $\mu_{\mathrm{cross}} = -\log\theta_{\max} / (L_{\max} + 1) > 0$.

---

## 4. Direct wiring into the stripped OpenAI continuum adapter

`ym/lean/wightman/openai_continuum_adapter.lean` now verifies **8 audited roots** against the three pinned, git-blob-hash-verified upstream files (`YangMills.Geometry`, `YangMills.Wightman`, `YangMills.WilsonLattice`):

1. `openai_wilson_plaquette_gtg_commutator_bounds`: exact unitary-invariant GTG parallel-transport frustration identity $\|W_1 P W_1^\dagger - W_2 P W_2^\dagger\|_{\mathrm{HS}}^2 = \|U_{\mathrm{rel}} P - P U_{\mathrm{rel}}\|_{\mathrm{HS}}^2$ and symmetric quadratic Wilson-action bounds directly on OpenAI's `YangMills.plaquette U x i j` for every `GaugeGroup`.
2. `openai_wightman_gap_of_shifted_thermal_rg`: pairs Giusti–Meyer shifted-boundary thermal-RG exponential decay (`shifted_boundary_exp_decay_of_thermal_rg`) directly with OpenAI's `YangMills.WightmanTheory H L`.
3. `openai_wightman_gap_of_three_regime_gtg_rg`: master end-to-end wiring of literal 4D strong-coupling chordal-$W_1$ confinement, Heine–Borel compact crossover uniformity, literal 4D weak-coupling coercivity & Peierls suppression, and OpenAI's `WightmanTheory H L` spectral mass gap (`Subsingleton Character`, `proj (0, δ) = 0`, unique finite sharp `m ≥ δ > 0`).

---

## 5. Honest status of what remains open

To turn the conditional end-to-end bridge into an unconditional proof of the 4D continuum Yang–Mills mass gap, two core dynamical theorems remain open:

1. **Literal multi-step 4D UV RG polymer assembly:** discharging the multi-step effective-action recursion (explicit Balaban/BKAR Gaussian integration + small-field non-Gaussian polymer control on literal `Config4 (2^k L) (2^k T)`) from arbitrarily large $\beta_0$ down to a fixed finite $\beta_{\mathrm{crit}}$.
2. **Concrete finite-block crossover certificate on $[2/(9\sqrt{3}), \beta_{\mathrm{crit}}]$:** exhibiting concrete continuous finite-block Dobrushin–Shlosman mixing coefficients $\alpha_L(\beta)$ on the literal 4D `SU(2)` Wilson measure and rigorously certifying $\forall \beta \in [2/(9\sqrt{3}), \beta_{\mathrm{crit}}], \exists L, \alpha_L(\beta) < 1$ (after which Heine–Borel uniformity is already proved), together with verifying the continuum-limit Laplace support / calibration hypotheses on the reconstructed Wightman theory.
