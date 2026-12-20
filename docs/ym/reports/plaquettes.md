# NEON 3 — Plaquette Correlation Length in 4D $SU(2)$ Wilson Lattice Gauge Theory

This note records the exact mathematical findings, Lean formalization (`ym_mass_gap.plaquette_decay`),
counterexample classifications, failed routes, and remaining Wilson-specific obligations for
[Sourav Chatterjee (2018), Problem 5.1](https://arxiv.org/pdf/1803.01950#page=9) in four dimensions
and its interface with the Yang–Mills mass-gap program (`ym_mass_gap.final`).

---

## 1. Model Conventions, Tie Rules, and Quantifier Scope

### 1.1 Exact alignment with the repository's Wilson law
In `ym/lean/ym_mass_gap/lattice/wilson4_d.lean`, the 4D $SU(2)$ Wilson action uses normalized trace
$\operatorname{normTrace}(U) = \frac{1}{2}\operatorname{Tr}(U) = U_0 \in [-1, 1]$ and Boltzmann weight
$\exp\!\big(\beta_{\mathrm{repo}} \sum_p \operatorname{normTrace}(U_p)\big)$.
Chatterjee's Problem 5.1 writes the action with the full trace $W(p) = \operatorname{Tr}(U_p) = 2\operatorname{normTrace}(U_p)$
and weight $\exp\!\big(-\beta_{\mathrm{Ch}}\sum_p (2 - W(p))\big)$. Dropping the configuration-independent constant yields the exact dictionary
(proved in `chatterjee_setup.lean`):

- **Coupling:** $\beta_{\mathrm{repo}} = 2\,\beta_{\mathrm{Ch}}$
  (`chatterjeeExpect4_eq_wilsonExpect4`, `chatterjeeCubeExpect_eq_wilsonCubeExpect`).
- **Two-point covariance:** $f_{\beta_{\mathrm{Ch}}}(p, q) = \langle W(p)W(q)\rangle - \langle W(p)\rangle\langle W(q)\rangle = 4\,\mathrm{Cov}_{2\beta_{\mathrm{Ch}}}(\operatorname{normTrace} U_p, \operatorname{normTrace} U_q)$
  (`chatterjeeInfCov_eq_four_mul`).
- **Euclidean norm & nearest-plaquette rules:** $|x| = \sqrt{\sum_{i=0}^3 x_i^2} = \|x\|_2$ (`euclNorm4_eq_euclideanSpace_norm`).
  `IsValidNearestRule pick` allows **any** nearest-plaquette tie-breaking rule `pick : (Fin 4 → ℝ) → PlaqZ4`,
  whether minimizing Euclidean distance to plaquette centers (`IsNearestCenterRule`) or to closed unit squares
  (`IsNearestSquareRule`). Every plaquette center lies uniquely in its own unit square, giving zero-tie uniqueness
  `pick (plaqCenter p) = p` (`validNearestRule_at_center`). Nonvacuousness (`∃ pick, IsValidNearestRule pick`) is verified in `statement_audit.lean`.
- **Honest real logarithm vs. Lean's total `Real.log`:** Lean defines `Real.log y = Real.log |y|` with `Real.log 0 = 0` (`lean_real_log_eq_log_abs`).
  Accordingly, `HasHonestRadialDecay f ξ` explicitly demands `0 < ξ`, eventual strict positivity
  `∃ R, ∀ x, R ≤ |x| → 0 < f x`, and `Tendsto (fun x => Real.log (f x) / |x|) (comap |·| atTop) (𝓝 (-1 / ξ))`,
  while `HasTotalLogRadialDecay f ξ` drops eventual positivity.

### 1.2 Finite-group quantifier scope check (not a resolution of connected $SU(2)$)
Problem 5.1 quantifies over compact non-Abelian Lie groups. Finite non-Abelian groups are zero-dimensional compact
Lie groups; `Q8 : Subgroup SU2` is a concrete 8-element non-Abelian subgroup of $SU(2)$ with discrete Wilson action
gap $1 - \operatorname{normTrace}(g) \ge 1$ for all $g \ne 1$ (`Q8_scope_properties`).
By [Adhikari & Cao (2022), Thm. 1.1](https://arxiv.org/pdf/2202.10375#page=5), finite-group lattice gauge theories
exhibit an inverse correlation length growing linearly with $\beta$, forcing $\xi(\beta) \to 0$ rather than $\xi(\beta) \to \infty$
(`finite_group_linear_decay_refutes_diverging_xi`).
This is purely a finite-group quantifier scope issue; it **cannot** settle the connected $SU(2)$ Yang–Mills problem.

---

## 2. Wilson-Model Counterexample: Refutation of the Literal Euclidean Radial Limit

**Theorem (`YMMassGap.PlaquetteDecay.chatterjee_problem_5_1_radial_limit_false`, `anisotropy.lean`).**
*Classification: genuine counterexample inside the actual 4D $SU(2)$ Wilson lattice gauge model.*

For every coupling $0 < \beta_{\mathrm{Ch}} < \mathrm{betaAniso}$ (in the unique strong-coupling infinite-volume state
with $\beta = 2\beta_{\mathrm{Ch}} < 1/72$), every valid nearest-plaquette rule `pick` (`IsValidNearestRule pick`),
and every candidate $\xi \in \mathbb{R}$, **both** `HasTotalLogRadialDecay f ξ` and `HasHonestRadialDecay f ξ` are **false**.

### Proof outline (uniform in separation $k$ and volume $K$)
Let $p_0 = \mathrm{pick}(0)$ and pick two distinct coordinate axes $\alpha, \gamma$ orthogonal to the plane of $p_0$
(`exists_ortho_axes`). Evaluating `pick` at plaquette centers eliminates all tie-breaking ambiguity (`validNearestRule_at_center`).

1. **Axis ray lower bound (`hypercubic_symmetry.lean`, `spectral_measure.lean`):**
   By hypercubic permutation and translation invariance of `wilson4DInfExpect` (`wilson4DInfExpect_perm`, `wilson4DInfExpect_siteShift`),
   moving $p_0$ by $k$ lattice steps along axis $\alpha$ equals the canonical time-axis correlation (`wilson4DInfCov_axis_ray_eq_osTransfer`).
   Its spectral representation `f_axis(k) = 4 ∫_[0,1] r^k dν(r)` with `wilson4D_plaq_one_step_lower` gives
   $r_{\mathrm{edge}}(\nu) \ge \frac{1}{4096}\beta^4 > 0$, hence strict positivity for all $k$ and exact axis rate
   $$\lim_{k\to\infty} \frac{\log f(x_{\mathrm{axis}}(k))}{|x_{\mathrm{axis}}(k)|} = \log r_{\mathrm{edge}}(\nu) \ge 4\log\beta - \log 4096.$$
2. **2D-diagonal ray upper bound (`anisotropy_comb.lean`, `anisotropy.lean`):**
   Moving $p_0$ by $(k, k)$ along the orthogonal plane $(\alpha, \gamma)$ gives Euclidean distance $|x_{\mathrm{diag}}(k)| \sim k\sqrt{2}$.
   Rather than keeping only leading diagrams, we control the **entire** strong-coupling cluster expansion (all connected
   surfaces and signed cancellations, uniformly in $k$ and cube size $K$):
   - Expand each Boltzmann factor $\exp(\beta \operatorname{normTrace} U_q) = c_0(\beta)(1 + \phi_q)$ in a two-replica
     representation `twoRep_conn_resum` so every non-contributing plaquette integrates to $0$ by Haar orthogonality
     (`integral_phiPlaq_prod_eq_zero_of_unique_link`), leaving only connected clusters $C$ touching both $p_0$ and $p_k$
     in which every interior link is covered by at least $2$ plaquettes.
   - **Combinatorial surface-area lower bound (`diag_slab_plaq_card_lower`):** slicing the 4D lattice along each
     of the $2k$ diagonal slabs $s = x_2 + x_3 \in \{0, \dots, 2k - 1\}$ yields a non-empty link boundary in a 3D slice
     whose vertices have minimum degree $\ge 2$; `z3_min_deg_two_bound` forces at least $4$ edges per slice and
     at least $6k$ plaquettes in total ($|C| \ge 6k$, since each slab requires at least $3$ non-overlapping plaquettes
     on average, compared to $4k$ plaquettes for a straight axis tube).
   - **Uniform lattice-animal and cluster sum (`cube_connected_clusters_card_le`, `wilsonCubeCov_diag_upper`, `wilson4DInfCov_diag_upper`):**
     every plaquette touches at most $24$ others (`plaqs_touching_card_le_24`), bounding the number of connected
     clusters of size $m$ containing $p_0$ by $(4 \cdot 24)^m$. Summing the geometric series over all cluster sizes
     $m \ge 6k$ uniformly in $K$ and passing to $K \to \infty$ gives
     $$|f_{\beta_{\mathrm{Ch}}}(x_{\mathrm{diag}}(k))| \le 32 \cdot 6912^2 \cdot (13824 \cdot 2\beta_{\mathrm{Ch}})^{6k}.$$
     Dividing by $|x_{\mathrm{diag}}(k)| = \sqrt{2}\,k + O(1)$ yields an upper rate along the 2D diagonal of at most
     $$\frac{6}{\sqrt{2}} \log(13824 \cdot 2\beta_{\mathrm{Ch}}) = 3\sqrt{2}\,\log(13824 \cdot 2\beta_{\mathrm{Ch}}).$$
3. **Disjoint rates (`rate_separation_strict`):**
   Because $3\sqrt{2} \approx 4.2426 > 4$, for all $0 < \beta_{\mathrm{Ch}} < \mathrm{betaAniso}$ we have
   $3\sqrt{2}\,\log(13824 \cdot 2\beta_{\mathrm{Ch}}) < 4\log(2\beta_{\mathrm{Ch}}) - \log 4096 \le \log r_{\mathrm{edge}}(\nu) < 0$.
   The axis ray and the 2D diagonal ray have strictly disjoint Euclidean exponential decay rates (and if $f(x_{\mathrm{diag}}(k)) = 0$
   frequently, Lean's total `Real.log 0 = 0` gives subsequence limit $0 \ne \log r_{\mathrm{edge}}(\nu) < 0$).
   Hence **no** radial limit exists in either the honest or total-log sense.

---

## 3. Salvaged Time-Axis Theorem for All $\beta > 0$ and Calibrations

Because the literal Euclidean radial limit fails due to lattice anisotropy, we salvage the exact **time-axis**
statement for parallel reflection-plane spatial plaquettes $p_0 = ((0,0,0,0), (0,1))$ and $T^k p_0 = ((0,0,0,k), (0,1))$
(exact OS offset $0$, `periodicPlaqTimeCov_eq_osConnected`).

### 3.1 Periodic-box link reflection positivity for all $\beta \ge 0$
In `all_beta_positivity.lean` (`wilson4D_masked_periodic_link_rp_int`, `wilson4D_periodic_link_reflection_positive`),
for **every** $\beta \ge 0$, $L \ge 1$, $M \ge 2$, and **any** subset mask on the crossing seam $t = M - 1 \leftrightarrow M$,
a single two-seam triangular gauge transformation on `isOpenLowerLink` simultaneously diagonalizes both disjoint
periodic seams ($t = M - 1 \leftrightarrow M$ and $t = 2M - 1 \leftrightarrow 0$), establishing unconditional
periodic-box link reflection positivity for all $\beta \ge 0$.

### 3.2 Volume-independent all-$\beta > 0$ one-step positivity
Removing the 4 temporal side plaquettes of $P_0$ across the seam $t = M - 1 \leftrightarrow M$ defines `cutMask L`.
Expanding the removed crossing term $\exp(\beta \sum_{i=0}^3 x_i)$ to fourth order and applying an exact
quaternion orthogonal projection in the basis $\{1, i, j, k\}$ (`sum_plaqAlpha_sq = 64`, `prod_four_su2_inner_sub_plaq_eq_sum`)
splits the bijective $n = 4$ term into $\frac{\beta^4}{64} P_0(U) P_0(\Theta U)$ plus a reflection-positive remainder
(`wilson4D_full_ge_cut_add_plaq`).
Combining this with:
- single-link conditional variance $\operatorname{Var}_{\mathrm{cut}}(P_0) \ge \frac{1}{4} e^{-12\beta}$ (`wilsonMaskedExpect4_plaq_var_lower`),
- partition ratio $Z_{\mathrm{cut}} / Z_{\mathrm{full}} \ge e^{-4\beta}$, and
- the exact algebraic identity $(1 + c m_1^2)(d^2 + c(v + m_1 d)^2) = ((1 + c m_1^2)d + c m_1 v)^2 + c v^2$,

yields for **every** $\beta > 0$ and **every** periodic box $L \ge 2, M \ge 2$ (`wilsonExpect4_plaq_one_step_lower_all_beta`,
`wilsonPeriodicBoxExpect_plaq_one_step_lower_all_beta`):
$$\mathrm{Cov}_{L, 2M, \beta}(P_0, \Theta P_0) \ge \frac{\beta^4}{16(64 + \beta^4)} e^{-28\beta} > 0.$$

### 3.3 Salvaged all-$\beta > 0$ time-axis theorem (`wilson4D_salvaged_time_axis_all_beta`)
By Prokhorov compactness and Urysohn/Lévy–Prokhorov metrizability of `ProbabilityMeasure ConfigZ4`, every $\beta \in \mathbb{R}$
admits periodic subsequential weak limits `IsWilson4DPeriodicLimit β μ` (`exists_wilson4D_periodic_subseq_limit`).
Every such limit inherits time-shift invariance, site-reflection positivity, link-reflection positivity, and a
`DiscreteOSSystem` (`wilson4DPeriodicLimitOS`). For **every** $\beta > 0$ and **every** periodic subsequential limit $\mu$:
- There exists a **unique** finite Borel spectral measure $\nu$ on $[0, 1]$ with $f_\mu(k) = \int_{[0, 1]} r^k\,d\nu(r)$ for all $k \in \mathbb{N}$.
- $0 < \frac{\beta^4}{16(64 + \beta^4)} e^{-28\beta} \le r_{\mathrm{edge}}(\nu) \le 1$ (ruling out support only at $r = 0$ at **every** $\beta > 0$,
  without any strong-coupling restriction).
- $f_\mu(k) > 0$ for **every** $k \in \mathbb{N}$ (honest real logarithm genuinely defined everywhere along the axis).
- Log-convexity $f_\mu(k)^2 \le f_\mu(k - 1) f_\mu(k + 1)$ for all $k \ge 1$.
- Monotone ratios $f_\mu(k + 1) / f_\mu(k) \uparrow r_{\mathrm{edge}}(\nu)$ and honest real-log limit
  $$\lim_{k \to \infty} \frac{\log f_\mu(k)}{k} = \log r_{\mathrm{edge}}(\nu).$$

### 3.4 Exact calibrations (`β = 0` and `0 < β < 1/72`)
- **Zero coupling (`wilson4D_beta_zero_calibration`):** at $\beta = 0$ (pure Haar), $f_\mu(0) = 1$, $f_\mu(k) = 0$ for all $k \ge 1$,
  and $r_{\mathrm{edge}}(\nu) = 0$, confirming that $\beta > 0$ is strictly necessary.
- **Strong-coupling calibration (`wilson4D_strong_coupling_time_axis_xi`):** for $0 < \beta < 1/72$, the limit $\mu$ agrees
  with `wilson4DInfExpect β hβ` (`wilson4DPeriodicLimit_eq_infExpect`) and satisfies $0 < r_{\mathrm{edge}}(\nu) \le 72\beta < 1$,
  giving a strictly positive finite time-axis correlation length $\xi_{\mathrm{axis}}(\beta) = (-\log r_{\mathrm{edge}}(\nu))^{-1}$.
  This calibration is restricted to $\beta < 1/72$; it **cannot** certify weak coupling ($r_{\mathrm{edge}} < 1$ at $\beta \ge 1/72$)
  or overlap with the lowest excited state.

---

## 4. Paper Pressure Estimate vs. Lean Consequences, Proof-Strategy Counterexamples, and Failed Routes

### 4.1 Explicit separation (`paper_susceptibility_vs_lean_consequences`)
In `quantum/notes/plaquettes.md` and `quantum/lean/gromov/quantum/susceptibility.lean`:
- **Paper-only input:** the chessboard / pressure second-derivative estimate `plaquettes.md` Eq. (1)–(6) showing
  $\sum_{k \ge 0} \langle f, T^k f \rangle \le (K / \delta) \|f\|^2$ at selected weak couplings for single-slice
  spatial-plaquette combinations $f$.
- **Lean consequences:** given `Transfer.Block T Ω` and `Susceptibility.Integrated T f M`, Lean proves the polynomial
  correction error $\|f - (I - T^b) y\| \le \sqrt{M / (2 b N + 1)}\,\|f\|$ and exclusion of an atom at $r = 1$
  (`ν {1} = 0`, `integrated_implies_no_atom_one`).

### 4.2 Proof-strategy counterexamples (distinct from the Wilson-model refutation)
1. **Zero-time summability cannot exclude $r_{\mathrm{edge}} = 1$ (`susceptibility_upgrade_obstruction`):**
   There exists a `Transfer.Block` and unit centered vector $\psi$ with probability spectral measure $\nu$ on $[0, 1]$
   satisfying `Susceptibility.Integrated T ψ 4` and $\int_{[0, 1]} (1 - r)^{-1}\,d\nu(r) = 4$, yet $r_{\mathrm{edge}}(\nu) = 1$,
   $\lim_{k \to \infty} \log \langle \psi, T^k \psi \rangle / k = 0$, and $\forall \Delta > 0,\;\neg \mathrm{HasTransferGap}\;T\;\Omega\;\Delta$.
2. **Single-detector decay cannot certify lowest-state overlap (`overlap_strategy_counterexample`):**
   There exists a `Transfer.Block` and nonzero centered detector $\psi$ with $r_{\mathrm{edge}}(\nu) = 1/4$,
   while the Hilbert-space transfer gap is $-\log(1/2) < -\log(1/4)$.
3. **Divergence of $\xi(\beta)$ alone does not determine physical mass (`xi_divergence_underdetermines_physical_mass`):**
   For any $m > 0$, one and the same diverging sequence $\xi_k \to \infty$ admits lattice spacings $a_k \to 0$
   making $a_k \xi_k \to 1/m$, $a_k \xi_k \to 0$, or $a_k \xi_k \to \infty$. Conversely, any single surviving
   continuum detector with positive correlation at time $t > 0$ bounds $-\log r_{\mathrm{edge}}(\nu_k) / a_k$
   from above (`detector_survival_bounds_physical_mass`).

### 4.3 Failed routes recorded
- **Failed route A — Upgrading zero-time plaquette susceptibility (`plaquettes.md` Eq. (1)) to $r_{\mathrm{edge}} < 1$:**
  Refuted unconditionally by `susceptibility_upgrade_obstruction`. Any positive measure with support up to $r = 1$
  and integrable $(1 - r)^{-1}$ satisfies Eq. (1) with zero mass gap because a light mode of small weight can hide
  at $t = 0$ and dominate after propagation.
- **Failed route B — Proving $\lim_{\beta \to \infty} \xi_{\mathrm{axis}}(\beta) = \infty$ via one-step Rayleigh quotients of single-slice spatial plaquettes or global $U(1) \subset SU(2)$ spin-wave shifts:**
  By `plaquettes.md` §3a, single-slice spatial-plaquette combinations satisfy $\|T_\beta f\|^2 / \|f\|^2 \le 1 - \eta < 1$
  uniformly in $\beta \ge 2$ (so the 1-step ratio never approaches $1$), while global/ramped Abelian shifts are killed by
  gauge invariance on gauge-invariant observables or obstructed by non-Abelian covariant derivatives on curved link backgrounds.

---

## 5. Exact Wilson-Specific Input Needed & First Missing Estimate for the Yang–Mills Team

### What overcomes the $(1 - r)^{-1}$ obstruction
Proved in `spectral_measure.lean`, `mass_gap_scaling.lean`, and `final_corollary.lean`:
- `rEdge_le_of_propagated_finite_block` upgrades `Gromov.Quantum.Susceptibility.finite_block` to a strict spectral-edge
  cap $r_{\mathrm{edge}}(\nu) \le (C / (2N))^{1 / (2 b N)} < 1$ whenever the **propagated-state** finite-block sum
  (`plaquettes.md` §5) holds for frequently many propagation depths $w$.
- `physical_mass_gap_of_total_propagated_susceptibility` and
  `final_mass_gap_of_total_lattice_propagated_susceptibility` (importing `ym_mass_gap.final`) convert a uniform
  propagated finite-block susceptibility bound across a total family $P$ (with physical rate $\ge \delta > 0$
  against an independently fixed lattice spacing $a_n \to 0$) directly into `∃ m, YMMassGap.Final.AtMass Q m ∧ δ ≤ m`.

### First missing estimate (actionable target for the Yang–Mills team)
1. **To exclude $r_{\mathrm{edge}} \to 1$ at weak coupling and deduce a continuum mass gap (`YMMassGap.Final.AtMass`):**
   Establish on a total family $P$ of centered gauge-invariant observables in the 4D $SU(2)$ Wilson infinite-volume limit
   at weak coupling $\beta_n \to \infty$ (with independently fixed physical scale $a_n > 0$, $a_n \to 0$) the
   **propagated finite-block susceptibility bound** (`plaquettes.md` §5):
   $$\exists^\infty w \in \mathbb{N}, \qquad
     \sum_{j = 0}^{2 b_n N_n} \big\langle T_{\beta_n}^w \psi_n,\; T_{\beta_n}^j (T_{\beta_n}^w \psi_n)\big\rangle
     \le C_n\, b_n\, \|T_{\beta_n}^w \psi_n\|^2,
     \qquad 0 < C_n < 2 N_n,$$
   with block scale $b_n \asymp 1/a_n$ so that
   $$\frac{-\log\big((C_n / (2 N_n))^{1 / (2 b_n N_n)}\big)}{a_n} \ge \delta > 0.$$
   (This is the exact missing Wilson-specific input separating the zero-time bound of `plaquettes.md` Eq. (1)
   from `final_mass_gap_of_total_lattice_propagated_susceptibility`.)
2. **To resolve Chatterjee's second limit $\lim_{\beta \to \infty} \xi_{\mathrm{axis}}(\beta) = \infty$ on the salvaged time axis:**
   Prove $1 - r_{\mathrm{edge}}(\nu_\beta) \to 0$ as $\beta \to \infty$ (controlling $r_{\mathrm{edge}}$ from below near $1$
   via multi-slice / spatially smeared gauge-invariant states that have nonzero overlap with the plaquette spectral
   measure $\nu_\beta$), together with an independent upper bound $r_{\mathrm{edge}}(\nu_\beta) < 1$ for all $\beta > 0$.
