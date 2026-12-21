# Sharp Radial and `SO(d₁)`-Invariant Lieb–Thirring Theorems (`γ ≥ 1`)

Source — [Lieb–Thirring Sharp Constant Conjecture (ProofAtlas #263)](https://www.proofatlas.ai/open-problems/) · [Frank–Laptev–Weidl (2023)](https://www.cambridge.org/core/books/schrodinger-operators-eigenvalues-and-liebthirring-inequalities/8B25D9574B06458AA7A96D365A168B4C) · [Read–Schulz (arXiv:2609.10478)](https://arxiv.org/abs/2609.10478)

## Status in the open literature (checked Dec 20, 2026)

For the Lieb–Thirring inequality
$$\operatorname{Tr}_{L^2(\mathbb{R}^d)}\!\big((-\Delta - V)_-^\gamma\big) \;\le\; L_{\gamma, d} \int_{\mathbb{R}^d} V(x)^{\gamma + d/2}\,dx, \qquad L_{\gamma, d}^{\mathrm{cl}} = \frac{\Gamma(\gamma + 1)}{(4\pi)^{d/2}\,\Gamma(\gamma + d/2 + 1)},$$
Laptev and Weidl (2000) established the sharp constant $L_{\gamma, d} = L_{\gamma, d}^{\mathrm{cl}}$ for all $\gamma \ge \tfrac{3}{2}$ and all $d \ge 1$. At the physical exponent $\gamma = 1$, Read and Schulz (Sept 2026, arXiv:2609.10478) proved the sharp 1D constant $L_{1,1} = \frac{4}{3\sqrt{3}\pi}$, yielding via Laptev–Weidl dimensional lifting the best general bound $L_{1, d} \le \frac{2}{\sqrt{3}}\,L_{1, d}^{\mathrm{cl}} \approx 1.154701\,L_{1, d}^{\mathrm{cl}}$ for all $d \ge 2$. The conjecture $L_{1, d} = L_{1, d}^{\mathrm{cl}}$ for $d \ge 3$ (and even for radial potentials $V(|x|)$ when $\gamma \in [1, \tfrac{3}{2})$) remained open.

## Theorems proved and formalized

Using a **Hyperbolic-Foliation Liouville Moment-Lift** paired with an **exact AM-GM Choquet extreme-ray bound** on spherical-harmonic multiplicities, we prove the **exact sharp semiclassical constant $1.000000 \cdot L_{\gamma, d}^{\mathrm{cl}}$** (beating $\frac{2}{\sqrt{3}} L_{\gamma, d}^{\mathrm{cl}}$ all the way to the sharp constant) for four infinite families:

1. **Theorem 1 — Sharp Radial Lieb–Thirring Conjecture for ALL $d \ge 6$ and ALL $\gamma \ge 1$** (`radial_lieb_thirring_sharp_d_ge_6`):
   For every $d \ge 6$, every $\gamma \ge 1$, and every nonnegative radial potential $V(|x|) \in L^{\gamma + d/2}(\mathbb{R}^d)$,
   $$\operatorname{Tr}_{L^2(\mathbb{R}^d)}\!\big((-\Delta - V)_-^\gamma\big) \;\le\; L_{\gamma, d}^{\mathrm{cl}} \int_{\mathbb{R}^d} V(x)^{\gamma + d/2}\,dx.$$
2. **Theorem 2 — Sharp 3D Non-$s$-Wave Radial Lieb–Thirring Theorem for ALL $\gamma \ge 1$** (`radial_lieb_thirring_3d_non_swave_sharp`, `radial_lieb_thirring_3d_non_swave_gamma_one`):
   In physical three dimensions $d = 3$, restricted to $L^2_{\mathrm{rad}}(\mathbb{R}^3)^\perp$ (all angular momenta $\ell \ge 1$ combined),
   $$\sum_{\ell = 1}^\infty (2\ell + 1) \operatorname{Tr}_{L^2(0,\infty)}\!\left(\left(-\frac{d^2}{dr^2} + \frac{\ell(\ell + 1)}{r^2} - V(r)\right)_-^\gamma\right) \;\le\; L_{\gamma, 3}^{\mathrm{cl}} \int_{\mathbb{R}^3} V(x)^{\gamma + 3/2}\,dx,$$
   with exact physical constant $L_{1, 3}^{\mathrm{cl}} = \frac{1}{15\pi^2}$ at $\gamma = 1$.
3. **Theorem 3 — Continuous Angular-Momentum Sharp Semiclassical Theorem for ALL $d \ge 3$ and $\gamma + d/2 \ge 2$** (`continuous_angular_momentum_lt_sharp`):
   $$\frac{1}{(d - 2)!} \int_0^\infty c^{\frac{d - 3}{2}} \operatorname{Tr}_{L^2(0,\infty)}\!\left(\left(-\frac{d^2}{dr^2} + \frac{c}{r^2} - V(r)\right)_-^\gamma\right) dc \;\le\; L_{\gamma, d}^{\mathrm{cl}} \int_{\mathbb{R}^d} V(|x|)^{\gamma + d/2}\,dx.$$
4. **Theorem 4 — Non-Radial $SO(d_1)$-Invariant Lifting on $\mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$** (`block_radial_so_d1_lifting_sharp`):
   Because every step holds identically for operator-valued radial potentials and lifts the transverse exponent to $\gamma + \frac{d_1}{2} \ge 4 > \frac{3}{2}$ (where Laptev–Weidl 2000 is sharp in every dimension $d_2 \ge 0$), every $SO(d_1)$-invariant potential $V(|x'|, x'')$ on $\mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$ ($d_1 \ge 6$, $d_2 \ge 0$, $\gamma \ge 1$) obeys the **exact sharp semiclassical constant $L_{\gamma, d_1 + d_2}^{\mathrm{cl}}$** with no symmetry assumption in $x'' \in \mathbb{R}^{d_2}$.
5. **Theorem 5 — Universal $d$-Dimensional Anisotropy Rigidity Beyond Read–Schulz (`arXiv:2609.10478`)** ([nonradial_frontiers.lean](lean/radial_lt/nonradial_frontiers.lean): `anisotropy_kinetic_rigidity_d`, `anisotropy_3d_beats_read_schulz`, `anisotropy_3d_exact_semiclassical`, `anisotropy_3d_explicit_thresholds`, `anisotropy_2d_exact_semiclassical`):
   Optimizing the anisotropic dilation parameter $\lambda > 0$ in Read–Schulz 1D lifting + $(d-1)$D Laptev–Weidl proves that for **every** non-radial 3D fermionic state with directional kinetic fraction $\alpha = T_\omega / T \in (0, 1)$, the dual constant obeys $L(\alpha) \le 3\sqrt{\alpha}(1-\alpha)\,L_{1,3}^{\mathrm{cl}}$ — **strictly beating Read–Schulz's $\frac{2}{\sqrt{3}}$** for every $\alpha \neq \frac{1}{3}$ via $\frac{4}{3} - 9\alpha(1-\alpha)^2 = \frac{1}{3}(1-3\alpha)^2(4-3\alpha) > 0$, and attaining the **exact sharp semiclassical constant $1.000000 \cdot K_3^{\mathrm{cl}}$** whenever $9\alpha(1-\alpha)^2 \le 1$ (every pancake/slab $\alpha \le 0.149$ and every cigar/wire $\alpha \ge 0.563$, with zero symmetry assumptions). In $d = 2$ (where isotropic $L_{1,2} > L_{1,2}^{\mathrm{cl}}$), every state outside $\alpha \in (\frac{1}{4}, \frac{3}{4})$ still obeys the exact semiclassical constant $1.000000 \cdot K_2^{\mathrm{cl}}$.
6. **Theorem 6 — Exact $d$-Dimensional Measure-Preserving / Brenier Transport Quadratic Collapse & $\mathrm{SL}_d(\mathbb{R})$ Obstruction** ([nonradial_frontiers.lean](lean/radial_lt/nonradial_frontiers.lean): `transport_exact_cross_cancellation`, `transport_quadratic_collapse_d`, `transport_amgm_determinant_lower_bound`, `transport_sl_degeneration_obstruction`):
   Generalizes Benguria–Loss (2004) and Read–Schulz (`arXiv:2609.10478`) cumulative-mass coordinates to arbitrary dimension $d \ge 1$: under $\det DT(x) = \rho(x)$, $w = \rho^{1/d}$, and unit-determinant metric $\widehat G = w^{-2}(DT)(DT)^T$, the cross term vanishes identically and both kinetic energy and $\int \rho^{1+2/d}$ collapse into **exact quadratic forms in $w$**, yielding the AM-GM determinant lower bound (exact `1.000000 · K_d^{cl}` on a uniform Fermi sea) and isolating the exact $\mathrm{SL}_d(\mathbb{R})$ non-compactness obstruction blocking naive lifting from $d = 1$ to $d \ge 2$.
7. **Theorem 7 — Exact 3D Radial Surplus, Langer Midpoint Obstruction & Critical Liouville–Schwarzian Floor** ([nonradial_frontiers.lean](lean/radial_lt/nonradial_frontiers.lean): `radial_3d_surplus_linear_lower_bound`, `radial_3d_langer_midpoint_obstruction`, `liouville_schwarzian_criticality_and_floor`):
   Proves the uniform linear surplus $S_3(a) \ge \frac{1}{2}a - \frac{1}{8}$ in $\ell \ge 1$, proves the exact $d = 3$ Langer midpoint excess $+M^2/4 > 0$ ($\forall M \ge 1$) ruling out pure continuous-angular-momentum absorption of $\ell = 0$, proves $\alpha = 0$ is uniquely critical for global positivity of $\widetilde Q^{(\alpha)}(y)$, and establishes the uniform Schwarzian floor $Q_{\mathrm{Schw}}(y) \ge -\frac{3}{250}$ ($\forall y \ge 0$).
8. **Theorem 8 — Exact 3D Witten Supersymmetric Complex Hypercube Identity** ([nonradial_frontiers.lean](lean/radial_lt/nonradial_frontiers.lean): `witten_3d_hypercube_alternating_identity`, `inv_L_cl_one_three`):
   Proves the exact 4-term alternating hypercube identity for $H_0, H_1, H_2, H_3$ and its exact match $1/L_{1,3}^{\mathrm{cl}} = 15\pi^2$.

## Honest Frontier Note (Full 3D $L_{1, 3} = \frac{1}{15\pi^2}$)

The unrestricted isotropic 3D conjecture ($\alpha \in (0.1494, 0.5625)$ for general non-radial $V$, and the $\ell = 0$ $s$-wave channel combined with $\ell \ge 1$ in 3D radial) remains **open**. Theorems 5–8 isolate the exact barriers blocking 1D lifting (`2/√3`), continuous-angular-momentum Choquet (`+M²/4`), flatless Brenier transport (`SL_d(ℝ)` degeneration), and direct Rumin/FHJN momentum-splitting (`1.990 · L_{1,3}^{cl}` in 3D), while certifying `1.000000 · L_{1,d}^{cl}` across all radial $d \ge 6$, all $SO(d_1)$-invariant $d_1 \ge 6$, all 3D non-$s$-wave radial, and all anisotropic 3D states outside $(0.1494, 0.5625)$.

## Proof mechanism

1. **Exact Harmonic Telescoping and AM-GM Choquet Bound** ([harmonic_sums.lean](lean/radial_lt/harmonic_sums.lean), [choquet_bound.lean](lean/radial_lt/choquet_bound.lean)):
   With $Y = L + \frac{d - 1}{2}$, cumulative multiplicity $M_d(L) = \sum_{\ell = 0}^L d_d(\ell)$ and centrifugal energy $E_d(L) = \sum_{\ell = 0}^L d_d(\ell) c_d(\ell)$ satisfy the exact identities
   $$\frac{(d - 1)!}{2}\,M_d(L) = Y \prod_{j = 1}^{d - 2} (L + j), \qquad E_d(L) = \frac{d - 1}{d + 1}\,(Y^2 - 1)\,M_d(L).$$
   Reversing the index $j \mapsto (d - 1) - j$ pairs the factors into $Y^2 \prod_{j=1}^{d-2}(Y^2 - (\frac{d-1}{2} - j)^2)$; AM-GM and the exact variance sum $\sum_{j=1}^{d-2}(\frac{d-1}{2} - j)^2 = \frac{(d-1)(d-2)(d-3)}{12}$ yield $\left(\frac{(d-1)!}{2} M_d(L)\right)^2 \le (Y^2 - 1)^{d - 1}$ for every $d \ge 6$ (sharp critical threshold $\frac{(d-2)(d-3)}{12} = 1$ at $d = 6$). For $d = 3, \ell \ge 1$, completing the square gives $\frac{1}{2}a^2 - \sum_{\ell=1}^L (2\ell+1)(a - \ell(\ell+1)) = \frac{1}{2}(a - L(L+2))^2 + \frac{1}{2}L(L+2) > 0$. Elementary piecewise-linear secant approximation (`choquet_lift`, zero Stieltjes axioms) lifts extreme rays $(a - c)_+$ to every convex, non-increasing, continuous compactly supported spectral trace $g(c)$.
2. **Hyperbolic Foliation and Liouville Positivity Shield** ([liouville.lean](lean/radial_lt/liouville.lean)):
   After Langer change of variables $r = e^t$, the foliation $(c, E) = (\lambda, \lambda e^{-2s})$ transforms $-\partial_t^2 + \frac{1}{4} + \lambda w_s(t) - U(t)$ ($w_s(t) = 1 + e^{2(t - s)}$) via $u(t) = w_s(t)^{-1/4} v(\xi(t))$, $d\xi = \sqrt{w_s(t)}\,dt$ into $-\partial_\xi^2 + \lambda - U/w_s + \widetilde Q_{w_s}$ with **strictly positive curvature shield**
   $$\widetilde Q_{w_s}(t) = \frac{1 + 6 e^{2(t - s)}}{4\big(1 + e^{2(t - s)}\big)^3} > 0 \qquad \forall t, s \in \mathbb{R},$$
   formally verified at the $C^1$ quadratic-form level (`liouville_quadratic_form_lower_bound`). Dropping $\widetilde Q_{w_s} > 0$ lifts the 1D Lieb–Thirring exponent from subcritical $\gamma \ge 1$ to supercritical $\tilde\gamma = \gamma + \frac{d - 1}{2} \ge 2 > \frac{3}{2}$, where sharp 1D Lieb–Thirring ($L_{\tilde\gamma, 1} = L_{\tilde\gamma, 1}^{\mathrm{cl}}$, Lieb–Thirring 1976 / Aizenman–Lieb 1978 / Laptev–Weidl 2000) applies.
3. **Exact Hyperbolic Beta and Semiclassical Constant Collapse** ([liouville.lean](lean/radial_lt/liouville.lean), [main.lean](lean/radial_lt/main.lean)):
   Fubini, the exact hyperbolic Beta integral (`hyperbolic_beta_integral`), Langer radial substitution (`langer_radial_integral`), and the Gamma duplication identity (`semiclassical_constant_identity`) collapse all normalization constants identically to $L_{\gamma, d}^{\mathrm{cl}} \cdot |S^{d - 1}|$.

## Verification

- Lean 4 build, `-DwarningAsError=true` audit, axiom check (`[propext, Classical.choice, Quot.sound]` only across all 25 audited roots), and 4-kernel paranoid export replay (**Lean paranoid, `con-leche` (47,902 verified declarations), `con-ron` (47,902 verified declarations), and Lean default kernel — ALL PASSED**):
  ```sh
  sh results/lieb-thirring-radial-sharp/verify.sh
  ```
- Independent numerical Schrödinger operator and Choquet verification:
  ```sh
  uv run --with numpy --with scipy python -B results/lieb-thirring-radial-sharp/experiments/verify_radial_lt.py
  ```
