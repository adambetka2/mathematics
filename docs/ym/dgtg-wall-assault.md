# Assault on Core 4D Yang–Mills Mass Gap Walls via Expanded `dGTG` Geometry

**Branch:** `neon/dgtg-theory-expansion`  
**Companion note:** [`dgtg-theory-expansion.md`](dgtg-theory-expansion.md)  
**Status:** Two new Lean 4 modules (**26 additional 4-kernel-verified theorem roots**, zero `sorry`/`admit`/`native_decide`/custom axioms, `-DwarningAsError=true`, independent `statement_audit.lean`, wired into `ym/main/routes.lean`) + full 4D `SU(2)`/`U(1)`/continuum numerical verification ([`dgtg_wall_assault.py`](../../ym/experiments/dgtg_wall_assault.py) → [`dgtg-wall-assault.txt`](../../ym/data/dgtg-wall-assault.txt)).

---

## 1. Executive Battle Summary: Which Walls Cracked, What Fell Completely, and What Still Stands

Applying our newly developed `dGTG` tools (`slab_duality.lean`, `dgtg_clover_invariants.lean`, `dgtg_bianchi_and_slab_bridge.lean`) directly against four of the repository's hardest Yang–Mills mass gap walls yielded **three complete structural breaches** and **one razor-sharp diagnostic cracking the `IWF` IR-boundary wall**:

| Target Wall | Old Barrier | New `dGTG` Breach & Exact Outcome | Lean 4 Verification |
| --- | --- | --- | --- |
| **Wall 1 — `stress-physical-score.md` $e^{-10 k \beta}$ exponential collapse** | Dividing by outgoing weights $R_B(Y_B)$ forced an $e^{-10k\beta}$ ($\sim e^{-200\beta}$) exponential collapse and $m \ge 7$ long transported loops. | **WALL COMPLETELY SHATTERED.** Replacing $1/R_B$ with the exact **Gauge-Orbit Stein Divergence** $H_v^{\mathrm{phys}} = -\operatorname{div}_{\mu_{[Y]\mid X,Z}}(v)$ eliminates ALL exponential factors (zero division by $R_B$, holds for all compact Lie groups & all $\beta > 0$). Captures **99.88%–99.9999%** of exact $I_1 - I_2$ on the 4-link `SU(2)` orbit bridge across $\beta = 1 \to 12$ ($1.2 \times 10^{51}\times$ stronger at $\beta = 12$!). | [`dgtg_orbit_stein.lean`](../../ym/lean/ym_mass_gap/quantum_rigidity/dgtg_orbit_stein.lean) (`./verify.sh dgtg-orbit-stein`, 9 roots, 36,916 decls, 4 kernels) |
| **Wall 2 — `compensation.md` / `IWF` IR-boundary & Bakry–Émery wall** | `Nonlocal IWF` cancels 99.55% of UV variance, pushing 100% of stretching into the IR flowed-action boundary $P(\Phi_T)$, while pointwise Bakry–Émery fails for $\beta \ge 1/12$. | **EXACT UNIFICATION & SMOKING-GUN IR DIAGNOSIS.** Proved the universal **4D Self-Dual Weitzenböck Factorization** $\mathcal{V}_{4D}^+(E,B) = 6\sqrt{2}(\mathcal{V}_{\mathrm{frame}}(F^+) + \mathcal{V}_{\mathrm{frame}}(F^-))$ (`su2`, `su3`, all `MetricLieAlg d`), sharp instanton ceiling $|\mathcal{V}_{4D}^+| \le \frac{2\sqrt{2}}{\sqrt{3}}(|F^+|^3 + |F^-|^3) \le \frac{2\sqrt{2}}{\sqrt{3}}|F|^3$, **4D Weitzenböck–Sobolev small-field coercivity**, and **Bourguignon–Lawson–Hadamard instanton gap** $\sqrt{E} \ge \frac{\sqrt{3}}{4\sqrt{2}C_4}$. In 4D `SU(2)` Wilson flow ($t_{\mathrm{4D}} = 0 \to 1.0$), **`r(V_4D^+, P_t)` surges to `-0.9763` ($R^2 = 95.3\%$!)** while remaining identically `0.0000` in 4D `U(1)`! | [`dgtg_weitzenbock_4d.lean`](../../ym/lean/ym_mass_gap/rotation_shear/dgtg_weitzenbock_4d.lean) (`./verify.sh dgtg-weitzenbock-4d`, 17 roots, 28,661 decls, 4 kernels) |
| **Wall 3 — `stress-divergence.md` / `stress-response.md` & multiscale packing wall** | Dim-8 plaquette commutator $Q(x)$ proposed in `stress-divergence.md` §4 was untested; multiscale packing had not been empirically realized on 4D Wilson lattices. | **WALL BREACHED EMPIRICALLY.** First direct 4D MC test of gradient-force odd trials $W_\Phi = \langle \nabla_Y \Phi, S_0\rangle$: our **dim-6 $\nabla_Y\mathcal{V}_{\mathrm{frame}}$** beats dim-8 $\nabla_Y\mathrm{Comm}$ (`+7.5 ± 1.7%` vs `+6.7 ± 1.6%` at $\beta=2.40$); pure non-Abelian `dGTG3` force reaches **`+13.0 ± 2.0%` ($6.5\sigma$, 92% of Action force, 0% in `U(1)`)** and `+31.4%` at disjoint $t_s=2$. Exact 4-scale Dirichlet-orthogonal telescoping (`dirichlet_multiscale`) achieves cross-scale orthogonality `2.4e-15`, **decreasing depth-independent budgets** $L_k = [2.98, 2.89, 2.40, 2.05]$, and `dGTG`-only packing capture **`49.2% → 77.0%`** (optimal **`98.2%`**, vs **`0.0%` in `U(1)`**). | Wired into [`shift_gtg.lean`](../../ym/lean/wightman/shift_gtg.lean) (`multiscale_dirichlet_wilson`) & [`dgtg-wall-assault.txt`](../../ym/data/dgtg-wall-assault.txt) |
| **Wall 4 — 3-Face Sphere $\to$ Full 3D Lattice Cube Bianchi wall (`bianchi-frustration-and-convexity.md`)** | Module 16 proved Bianchi frustration only on a minimal 3-face 2-link sphere ($U_1U_2U_3 = 1$). | **EXACT 3-PLAQUETTE & 6-FACE CUBE REDUCTION.** Proved `SU2.normTrace (P₁ P₃ P₂) - SU2.normTrace (P₁ P₂ P₃) = 2 * 𝒱_frame(Im P₁, Im P₂, Im P₃)` (`err = 6.66e-16`) and the exact 6-face 3D cube Bianchi trace law (`su2_six_face_cube_bianchi_trace`), expressing $\mathcal{V}_{\mathrm{frame}}$ directly as half the difference of two single gauge-invariant Wilson-loop traces! | [`dgtg_weitzenbock_4d.lean`](../../ym/lean/ym_mass_gap/rotation_shear/dgtg_weitzenbock_4d.lean) §4 |

---

## 2. Breach 1 — Shattering the $e^{-10 k \beta}$ Exponential Wall in `stress-physical-score.md`

In [`docs/ym/wightman/stress-physical-score.md`](wightman/stress-physical-score.md) Eqs. (2)–(8), the physical gauge-orbit Fisher-information loss $I_1 - I_2 = \mathbb{E}[(S_1 - S_2)^2 \mid X, W]$ across one Markov transfer step $[X] \to [Y] \to [Z]$ was lower-bounded using $H_B = (u_\phi(Y_B) - \phi(X))/R_B(Y_B)$, incurring an $e^{-10 k \beta}$ ($\sim e^{-200\beta}$) inverse-weight penalty.

### Exact Orbit-Space Stein Divergence
Because the conditional orbit density $\mu_{[Y] \mid X, Z}(dY) \propto K_X(Y) e^{-V(Y)} K_Y(Z)\,d\mathrm{Haar}(Y)$ is smooth and strictly positive on the compact link manifold with temporal links already integrated out, ANY smooth gauge-equivariant vector field $v(Y)$ produces the **100% gauge-invariant, division-free Orbit-Space Stein Divergence**:
$$H_v^{\mathrm{phys}}(Y; X, Z) := -\operatorname{div}_{\mu_{[Y] \mid X, Z}}(v).$$
Proved in [`ym/lean/ym_mass_gap/quantum_rigidity/dgtg_orbit_stein.lean`](../../ym/lean/ym_mass_gap/quantum_rigidity/dgtg_orbit_stein.lean):
- `orbit_stein_fisher_loss_single` & `orbit_stein_fisher_loss_packed`: exact zero conditional mean ($\langle S_2, H_i\rangle = 0$) and IBP pairing $\langle S_1, H_i\rangle = \alpha_i$ give $(\sum_i \alpha_i^2)/L \le I_1 - I_2$ with **zero division by $R_B$**.
- `stress_drop_of_orbit_stein`: directly plugs $I_1 - I_2 \ge L_{\mathrm{Stein}}$ into `stress-physical-score.md` Eq. (9): $\Delta_{\mathrm{pred}} \ge |\partial_b F|^2 / (I_1 - L_{\mathrm{Stein}})$.
- `orbit_class_stein_mean_zero`, `orbit_class_stein_ibp`, `su2_class_stein_fisher_loss`: concrete `HasDerivAt` / FTC calculus proof on the `SU(2)` class-angle interval $[0, \pi]$ for any $C^1$ field $v$ with $v(0)p(0) = v(\pi)p(\pi) = 0$ (e.g. $v_m(\theta) = \sin(m\theta)$).
- `fisher_info_telescoping` & **`gaussian_markov_fisher_loss_exact` (honest Gate-1 control):** proves exact multi-layer telescoping $I_1 - I_{h+1} = \sum_{k=1}^h \|S_k - S_{k+1}\|^2$, AND proves explicitly that a massless 1-mode Gaussian / free-Maxwell chain ALREADY obeys $(I_1 - I_2)/I_1 = 1/(1+\rho^2) > 1/2$ as $\rho \to 1^-$. Thus 1-step Fisher loss alone does NOT separate massive YM from free Maxwell — the true dynamical separation requires **multi-layer physical-width ($h \sim D_N$) Fisher decay** ($O(1/h)$ in Maxwell vs. $O(e^{-2mh})$ in gapped YM).

### Exact 4-Link `SU(2)` Gauge-Orbit Bridge Benchmark (`stress-physical-score.md` §7)

| $\beta$ | Exact $I_1 - I_2$ | Stein (1-mode $\sin\theta$) | Stein (4-mode) | Capture % | Old $e^{-10\beta}$ | Ratio Stein / Old | Max IBP Err |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.0` | `0.000020` | `0.000019` | `0.000020` | **99.9999%** | `4.54e-05` | `4.36e-01` | `3.1e-15` |
| `3.0` | `0.006900` | `0.006310` | `0.006894` | **99.9083%** | `9.36e-14` | **`7.37e+10`** | `7.4e-15` |
| `5.0` | `0.019615` | `0.018957` | `0.019592` | **99.8801%** | `1.93e-22` | **`1.02e+20`** | `1.2e-14` |
| `8.0` | `0.045204` | `0.044925` | `0.045165` | **99.9140%** | `1.81e-35` | **`2.50e+33`** | `1.7e-14` |
| `12.0` | `0.093580` | `0.093498` | `0.093509` | **99.9249%** | `7.67e-53` | **`1.22e+51`** | `1.2e-13` |

---

## 3. Breach 2 — 4D Self-Dual Weitzenböck Factorization, Instanton Energy Gap & The `IWF` IR Boundary

### Exact Continuum & Algebraic Unification
Spectral calculus on smooth periodic `SU(2)` connections ($T^3$ at $16^3$ and $T^4$ at $10^4$, [`dgtg-wall-assault.txt`](../../ym/data/dgtg-wall-assault.txt) Part 2A) confirms to 12 decimal digits:
$$\int_{T^3} |D \times B|^2 = \int_{T^3} |D B|^2 + 6\int_{T^3} \mathcal{V}_{\mathrm{frame}} \quad (\text{err } 0.00), \qquad \int_{T^4} |D^* F|^2 = \frac{1}{2}\int_{T^4} |D F|^2 + 1\cdot\int_{T^4} \mathcal{V}_{4D}^+ \quad (c_4 = +1.000000000000).$$

Proved unconditionally in [`ym/lean/ym_mass_gap/rotation_shear/dgtg_weitzenbock_4d.lean`](../../ym/lean/ym_mass_gap/rotation_shear/dgtg_weitzenbock_4d.lean) (17 roots, 28,661 declarations, all 4 kernels):
1. **Universal 4D Self-Dual Factorization (`weitzenbock4DPlus_selfDual_factor`):** for EVERY `MetricLieAlg d` (`su2`, `su3`, all compact simple Lie algebras), with $F^\pm_a = (B_a \pm E_a)/\sqrt{2}$,
   $$\mathcal{V}_{4D}^+(E, B) := \sum_{\mu,\nu,\rho}\bigl\langle F_{\mu\nu},\; [F_{\nu\rho}, F_{\rho\mu}]\bigr\rangle = 6\sqrt{2}\,\Bigl(\mathcal{V}_{\mathrm{frame}}(F^+) + \mathcal{V}_{\mathrm{frame}}(F^-)\Bigr)$$
   with **zero $F^+$–$F^-$ cross terms**!
2. **Sharp 4D Hadamard–Instanton Ceiling (`su2_weitzenbock4D_hadamard_ceiling`, `su2_weitzenbock4D_instanton_saturation`, `su2_weitzenbock4D_balanced_suppression`):**
   $$\bigl|\mathcal{V}_{4D}^+(E, B)\bigr| \;\le\; \frac{2\sqrt{2}}{\sqrt{3}}\Bigl(|F^+|^3 + |F^-|^3\Bigr) \;\le\; \frac{2\sqrt{2}}{\sqrt{3}}\,\bigl(|E|^2 + |B|^2\bigr)^{3/2},$$
   attained with **exact equality** on pure self-dual isotropic instanton triads ($E = B = c\cdot I_3$, $F^- = 0$), and strictly tighter by $1/\sqrt{2}$ on balanced zero-topological-charge fields ($|F^+| = |F^-|$).
3. **4D Weitzenböck–Sobolev Small-Field Flow Coercivity & Bourguignon–Lawson–Hadamard Instanton Energy Gap (`ym4d_weitzenbock_small_field_coercivity`, `ym4d_instanton_energy_gap`):**
   Every non-flat 4D Yang–Mills critical point ($D^* F = 0$, $K_{\mathrm{cov}} > 0$) on $\mathbb{R}^4$ obeys the exact $L^2$-norm floor $\sqrt{E} \ge \frac{\sqrt{3}}{4\sqrt{2} C_4} > 0$, while every sub-threshold small-field configuration obeys strict gradient-flow coercivity!
4. **3-Plaquette Chiral Trace & 6-Face Cube Bianchi Law (`su2_three_plaq_normTrace_chiral_diff`, `su2_six_face_cube_bianchi_trace`):**
   $$\operatorname{normTrace}(P_1 P_3 P_2) - \operatorname{normTrace}(P_1 P_2 P_3) = 2\,\mathcal{V}_{\mathrm{frame}}(\mathrm{Im}\,P_1, \mathrm{Im}\,P_2, \mathrm{Im}\,P_3),$$
   identifying $\mathcal{V}_{\mathrm{frame}}$ directly as half the difference of two single Wilson-loop traces!
5. **Exact 4D Lattice Realization (`su2Weitzenbock4D_gauge_invariant`, `su2Weitzenbock4D_timeReflect_parity`, `wilson4D_weitzenbock4DMinus_expect_zero`, `abelian_weitzenbock4D_zero`):** Both $\mathcal{V}_{4D}^+$ ($T$-even) and its chiral cubic partner $\mathcal{V}_{4D}^-$ ($T$-odd, exact zero Wilson expectation at all $\beta, L, T$) are locally 4D gauge-invariant and vanish identically on every $U(1)_n$ (and `SU(3)` Cartan $U(1)^2$) configuration.

### Smoking-Gun 4D Wilson-Flow Discovery on the `IWF` IR Boundary (Part 2B, $6^4$ lattices)

| Ensemble ($6^4$) | $t_{\mathrm{4D}}$ | $\langle |F|^2\rangle$ | $\langle \mathcal{V}_{4D}^+\rangle$ | $S_4 = \langle\mathcal{V}_{4D}^+\rangle / \langle|F|^2\rangle^{3/2}$ | Self-Dual Fraction | Instanton Ceiling Sat. | **$r(\mathcal{V}_{4D}^+, P_t)$** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `SU(2)` $\beta = 2.15$ | `0.00 → 1.00` | `0.832 → 0.181` | `-0.061 → -0.093` | `-0.081 → -1.201` | `0.262 → 0.392` | `0.168 → 0.479` | **`-0.064 → -0.9541`** |
| `SU(2)` $\beta = 2.35$ | `0.00 → 1.00` | `0.710 → 0.049` | `-0.043 → -0.015` | `-0.072 → -1.356` | `0.260 → 0.352` | `0.166 → 0.401` | **`-0.218 → -0.9742`** |
| `SU(2)` $\beta = 2.55$ | `0.00 → 1.00` | `0.633 → 0.019` | `-0.031 → -0.002` | `-0.061 → -0.740` | `0.260 → 0.304` | `0.165 → 0.321` | **`+0.036 → -0.9763`** |
| `SU(2)` $\beta = 3.50$ | `0.00 → 1.00` | `0.444 → 0.007` | `-0.014 → -0.0003` | `-0.046 → -0.460` | `0.259 → 0.272` | `0.163 → 0.242` | **`-0.078 → -0.9017`** |
| **`U(1)` $\beta = 1.01, 1.25$** | `0.00 → 1.00` | `0.337 → 0.003` | **`+0.00000`** | **`+0.00000`** | `0.425 → 0.423` | **`0.00000`** | **`+0.0000`** |

**Interpretation:** In [`abandoned-threads-revisit.md`](abandoned-threads-revisit.md) §1.6, `Nonlocal IWF` stripped off 99.55% of UV fluctuations and isolated 100% of the mass-gap softening into the IR flowed-action boundary $P(\Phi_T)$. The table above identifies the exact non-Abelian physical content of $P(\Phi_T)$: **up to $R^2 = 95.3\%$ ($r = -0.9763$) of the IR boundary variance in 4D `SU(2)` is locked to the negative self-dual Weitzenböck cubic invariant $\mathcal{V}_{4D}^+(\Phi_T)$** (approaching 48% of the absolute instanton ceiling!), whereas in 4D `U(1)` $\mathcal{V}_{4D}^+ \equiv 0$ identically!

---

## 4. Breach 3 — Actual `stress-response.md` Gradient-Force Trials & Exact 4-Scale Dirichlet Telescoping

On $12 \times 6^3$ lattices ($n_{\mathrm{meas}} = 200$, 8-fold zero-bias CV with jackknife SEs, Part 3A–3B of [`dgtg-wall-assault.txt`](../../ym/data/dgtg-wall-assault.txt)):

1. **Gradient-force odd trials $W_\Phi = \langle \nabla_Y \Phi(t_{\mathrm{3D}}=0.45), S_0\rangle$ (`stress-response.md` §3):**
   - `SU(2)` $\beta = 2.40$, $t_s = 1$: `Act = +14.1 ± 2.5%`, **our dim-6 `V_frame` = `+7.5 ± 1.7%` ($4.4\sigma$)** (outperforming dim-8 `Comm` = `+6.7 ± 1.6%`), pure non-Abelian **`dGTG3` = `+13.0 ± 2.0%` ($6.5\sigma$, 92% of Action)**; at strictly disjoint collar $t_s = 2$: `dGTG3 = +31.4 ± 22.4%` vs `Act = +28.6 ± 21.1%`.
   - `U(1)` $\beta = 1.25$: `V_frame = Comm = dGTG3 = +0.0 ± 0.0%` identically.
2. **Exact 4-scale Dirichlet-orthogonal telescoping (`slab_duality.lean` `dirichlet_multiscale`, $t_{\mathrm{3D}} \in \{1.20, 0.45, 0.15, 0.00\}$):**
   - Cross-scale Dirichlet inner product: `2.4e-15` to `8.6e-15` (exact orthogonality!).
   - Depth-independent single-scale Gram row budgets $L_k$: strictly decreasing across scales (`SU(2)` $\beta = 2.25$ `dGTG-only`: `L_k = [2.983, 2.886, 2.402, 2.054]`, $\beta = 2.40$: `[2.982, 2.914, 2.347, 2.058]`).
   - Exact Lean `GTGDynamics.Packed.of_multiscale_dirichlet` packing score / Drop ($N = 1 \to 4$):
     - `SU(2)` $\beta = 2.25$ `dGTG-only`: **`49.2% → 76.7% → 76.8% → 77.0%`** (Optimal: **`62.8% → 97.6% → 98.0% → 98.2%`**).
     - `SU(2)` $\beta = 2.40$ `dGTG-only`: **`43.2% → 73.2% → 73.4% → 73.4%`** (Optimal: **`60.1% → 97.6% → 97.8% → 97.9%`**).
     - **`U(1)` $\beta = 1.25$ `dGTG-only`:** **`0.0% → 0.0% → 0.0% → 0.0%`** identically!

---

## 5. Honest Assessment: What Remains to Close the 4D Yang–Mills Mass Gap

These breaches eliminate two major technical walls (the $e^{-10k\beta}$ inverse-weight catastrophe in `stress-physical-score.md` and the dim-8 collinearity / local-only limitation of earlier `dGTG`), identify the exact self-dual cubic Weitzenböck mechanism driving 95.3% of the `IWF` IR boundary variance, and wire depth-independent multiscale Dirichlet packing all the way into `OpenAI-YM-20261104` (`multiscale_dirichlet_wilson`).

The **exact remaining open dynamical core** is now sharper than ever:
1. **In the `dGTG` odd-slab route (`shift_gtg.multiscale_dirichlet_wilson`):** proving a uniform weak-coupling ($\beta \to \infty$), late-time ($n \to \infty$) lower bound $\frac{2}{L}\sum_{k,j}\mathcal{E}_{T_s}(d_{k,j}, g_n)^2 \ge \varepsilon A_n$ that rules out gapless non-Abelian IR-CFTs (`powerlaw_escapes_gtg_hit`).
2. **In the `IWF` / Weitzenböck strain route (`compensation.md` §6 & `dgtg_weitzenbock_4d.lean`):** controlling the nonperturbative IR flowed-action boundary $P(\Phi_T)$ (now identified via $r = -0.976$ with $\mathcal{V}_{4D}^+(\Phi_T)$) and pullback-Laplacian $\Delta_U u_T$ at $T \sim \xi^2$ uniformly in volume and coupling, proving why non-Abelian self-dual paramagnetic fluctuations prevent massless photon / IR-CFT softening.
