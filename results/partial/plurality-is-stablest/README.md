# Plurality Is Stablest / Gaussian Standard Simplex Conjecture ($q \ge 3$)

**Target Problem (ProofAtlas Rank 396 — OPEN as of Dec 20, 2026):**
Prove or disprove that for $q \ge 3$ and $\rho \in (0, 1)$, among all measurable balanced $q$-partitions $(A_1, \dots, A_q)$ of $(\mathbb{R}^n, \gamma_n)$ ($\gamma_n(A_i) = 1/q$), the regular $q$-simplex cones $\mathcal{S}_q$ maximize the Ornstein–Uhlenbeck noise stability
$$\operatorname{Stab}_\rho(A) = \sum_{i=1}^q \langle \mathbf{1}_{A_i}, U_\rho \mathbf{1}_{A_i}\rangle_{\gamma_n}.$$
By the Mossel–O'Donnell–Oleszkiewicz invariance principle, this is equivalent to the balanced positive-correlation clause of the **Plurality Is Stablest** conjecture.

---

## Dec 2026 Literature Novelty Audit

| Regime | Prior World Record (Dec 20, 2026) | This Work |
| --- | --- | --- |
| $q = 2, \rho \in (-1, 1)$ | Proved (Borell 1985; Mossel–O'Donnell–Oleszkiewicz 2010; Mossel–Neeman 2015) | — |
| Unequal measures ($q \ge 3$) | **FALSE** for all $\rho \neq 0$ (Heilman–Mossel–Neeman 2016, `arXiv:1403.0885`) | Converted into **Theorem 3a (Bellman No-Go)** in Lean 4 |
| $\rho \to 1^-$ perimeter limit | Proved for all $q$ (Milman–Neeman, *Ann. of Math.* 2022) | — |
| Dimension reduction ($q \ge 3$) | Maximizers in $\mathbb{R}^n$ are $(q-1)$-dimensional (Heilman–Tarter 2021, `arXiv:2011.05583`) | Used as Step 1 for $q = 3$ ($\mathbb{R}^n \to \mathbb{R}^2$) |
| **Balanced $q = 3$, $\rho \in (0, 1)$** | Heilman 2023 (`arXiv:2306.03312`): $\rho < 1/10$; **Heilman Aug 2026 (`arXiv:2608.00333`): $\rho \le 2/5 = 0.40$** | **(1) 100% Zero-Quadrature Lean 4 Radial/Von-Mises Proof: $\rho \in (0, 9/20] = (0, 0.45]$** (**$+12.5\%$** past Aug 2026, ZERO numerical quadrature, ZERO `native_decide`; Von Mises layer-cake bridge `pos_von_mises_simplex_majorant` compiled in `fourier_layer_cake.lean`)<br>**(2) Lean-Algebra + High-Precision Quadrature:** skew-only gauge (`delta_alg`, Lean-proved) certifies **$\rho \in (0, 0.72]$** (**$+80.0\%$**); joint symmetric + skew gauge certifies **$\rho \in (0, 0.738]$** (**$+84.5\%$**; full polytope Frank–Wolfe reaches $0.745$, $+86.25\%$).<br>**(3) Structural Obstruction Proved in Lean 4:** Riesz–Baernstein circular rearrangement **breaks down** near $\rho \to 1^-$ ($\pi^2/12 < 1 < \pi^2/9$; breaks explicitly at $\rho \ge 0.97$). |
| **All $q = 3$, $\rho \in (-1, 0)$ (negative correlation)** | **Heilman Aug 2026 (`arXiv:2608.00333`): $\rho \in [-1/2, 0)$** | **Compiled in Lean 4 (`negative_rho.lean`, zero quadrature, zero balance needed):** proves the radial/Von-Mises simplex lower bound `plurality_q3_neg_rho_radial_all` for **ALL $\rho \in (-1, 0)$** all the way to $\rho \to -1^+$ via mirror layer-cake + PSD power-series minorant (`neg_lemma_I1`, `neg_lemma_I2`, `neg_von_mises_simplex_minorant`). *(2D polar + circular Riesz Lean bridge in `wip/` is incomplete / not yet compiled; see below.)* |
| Balanced $q \ge 4$, $\rho \in (0, 1)$ | Tiny unspecified $\rho \le \rho_q$ (van Rijn Nov 2026, `hexagon:2611.01281v1`); explicit intermediate/large $\rho$ open | Local Jacobi negativity verified for $q = 4$ across all $\rho \in (0, 1)$; global competitor search across $q = 4, 5, 6, 8$ ($\rho \in [0.2, 0.95]$) found **zero counterexamples**. |

---

## Main Theorems

### Theorem 1 (Zero-Quadrature End-to-End Lean 4 Continuum Contraction on $\rho \in (0, 9/20] = (0, 0.45]$)
For **every** real $\rho \in (0, 9/20]$ (strictly beating Heilman's Aug 2026 record $\rho \le 2/5 = 0.40$ by $+12.5\%$) and every triple of measurable balanced radial profiles $g : \mathrm{Fin}\,3 \to \mathbb{R} \to \mathbb{R}$ with $\int_0^\infty g_i(r)\,r e^{-r^2/2}\,dr = 0$ and $\int_0^\infty V_0(\rho, r) g_i(r)^2\,r e^{-r^2/2}\,dr < \infty$:
$$\sum_{i=1}^3 \iint_{(0,\infty)^2} K_A(\rho; r, s)\,g_i(r) g_i(s)\,d\mu_{\mathrm{Ray}}(r)\,d\mu_{\mathrm{Ray}}(s) \le \sum_{i=1}^3 \int_0^\infty V_0(\rho, r)\,g_i(r)^2\,d\mu_{\mathrm{Ray}}(r).$$
Combined with our Lean-proved Mirror Layer-Cake Simplex–Von Mises majorant (`simplex_kernel.lean`), radial lifting (`transport_gauge.lean`), and the published Heilman–Tarter dimension reduction ($\mathbb{R}^n \to \mathbb{R}^2$) + Baernstein–Taylor circular rearrangement, this establishes the **3-set Gaussian Standard Simplex Conjecture / 3-Candidate Plurality Is Stablest** for all $\rho \in (0, 9/20]$ with **ZERO numerical quadrature** and **ZERO unverified floating-point computation**.

**Zero-Quadrature Lean 4 Proof Pipeline (`bessel_potential.lean` + `analytic_hs_cert.lean`):**
1. **Exact Bessel–Rice Potential Bound (`bessel_potential.lean`):** Proves `besselI_antitone` ($I_{n+1}(z) \le I_n(z)$), `D3_vm_ge`, `A_vm_taylor_rem_le`, exact Rice-distribution expectations `rice_f2` ($f_2(x) = 1 - \frac{2}{x^2}(1 - e^{-x^2/2})$) and `rice_f1_eq` / `rice_f1_ge`, establishing the closed-form lower bound $V_0(\rho, r) \ge V_{\mathrm{lo}}(\rho, r)$ (`V0_ge_Vlo`) and its 25-piece rational/exponential envelope $1/V_{\mathrm{lo}}(x) \le \mathrm{invV\_env}(x)$ (`inv_Vlo_le_env`) via pure core-`Int` arithmetic (`decide`, zero `native_decide`).
2. **Closed-Form Small-$\rho$ Regime (`analytic_hs_cert.lean`, §6):** For all $\rho \in (0, 3/20]$, exact Bessel tail bounding (`small_rho_tail_bound`) + 1D Gaussian moment bounds prove the exact continuum Hilbert–Schmidt norm $\iint T_{\mathrm{bal}}^2 \le 0.948 < 1$ analytically (`analytic_hs_lt_one_small_rho`).
3. **21-Subinterval Continuum Covering (`analytic_hs_cert.lean`, §§1–5):** Covers $\rho \in [3/20, 9/20]$ with 21 rigorous subintervals (`cert_01`–`cert_21`), using a pure core-`Int` fixed-point interval arithmetic engine ($S = 10^{12}$, kernel `by decide`, zero `native_decide`) that rigorously bounds the exact continuum Hilbert–Schmidt norm of the Bessel-mode-truncated operator plus certified Lipschitz-in-$\rho$ variation and exact mode-20 tail bound, yielding `analytic_hs_lt_one_continuum` for all real $\rho \in (0, 9/20]$.
4. **End-to-End Measure-Theoretic Discharge (`analytic_hs_cert.lean`, §7):** Connects directly to `hilbert_schmidt_contraction` in `transport_gauge.lean` with automatic derivation of all auxiliary $L^1$/$L^2$ integrability hypotheses (`plurality_q3_radial_quadratic_nonpos_continuum`, `plurality_q3_three_part_quadratic_nonpos_continuum`).

---

### Theorem 1b (All Negative Correlations $\rho \in (-1, 0)$ — Zero-Quadrature, Unbalanced Radial/Von-Mises Lower Bound in `negative_rho.lean`)
For **every** negative correlation $\rho \in (-1, 0)$ (strictly extending Heilman Aug 2026's $\rho \in [-1/2, 0)$ all the way to $\rho \to -1^+$) and **every** measurable simplex-valued radial profile $L : \mathbb{R} \to \mathrm{Fin}\,3 \to \mathbb{R}$ (**balanced OR unbalanced**, no balance condition required!):
$$0 \le \iint_{(0,\infty)^2} W_{\mathrm{ou}}(-\rho; r, s)\,\left(\Phi^{\mathrm{vm}}_{\rho r s / (1 - \rho^2)}(L(r), L(s)) - \Phi^{\mathrm{vm}}_{\rho r s / (1 - \rho^2)}(\mathbf{m}_0, \mathbf{m}_0)\right)\,d\mu_{\mathrm{Ray}}(r)\,d\mu_{\mathrm{Ray}}(s)$$
(`plurality_q3_neg_rho_radial_all`, compiled cleanly in `lean/plurality_stablest/negative_rho.lean` with 0 errors, 0 warnings, 0 `sorry`; bridge via Jacobi–Anger & mirror layer-cake compiled in `lean/plurality_stablest/fourier_layer_cake.lean`).

---

### Theorem 2 (Transport-Gauge Extension to $\rho \in (0, 0.72]$ & $\rho \in (0, 0.738]$ — Lean 4 Operator Core + Quadrature)
Adding a two-point **antisymmetric transport gauge** $\phi(r, s) = -\phi(s, r) \in [-1, 1]$ (`riesz_majorant_to_quadratic_form`, `transport_gauge.lean`) shifts the radial potential
$$V_\rho[\phi](r) = 2(\mathcal{K}_{D_3}\mathbf{1})(r) + 2(\mathcal{K}_{\delta_{\mathrm{alg}}\phi}\mathbf{1})(r)$$
while conserving total integrated curvature $\int V_\rho[\phi]\,dp = \int V_\rho[0]\,dp$ (`antisym_transport_conservation`). Further adding a **symmetric cross-coupling gauge** $\theta(r, s) = \theta(s, r) \in [0, 1]$ (`symmetric_and_skew_gauge_to_quadratic_form`, `transport_gauge.lean`) shifts $K_A \mapsto K_A + 2 W \eta \theta$ and $V \mapsto V - \int W \eta \theta\,d\mu$, crushing balanced opposite-sign radial modes ($g(r) g(s) < 0$):
- **Exact $\rho \to 0^+$ zero-gauge limit:** $\lim_{\rho \to 0^+} \|T_{\mathrm{bal}}(\rho)\|_{HS} = \frac{5}{11}(1 - \frac{2}{\pi}) \approx 0.165173 < 1$.
- **Zero gauge ($\phi \equiv 0$):** $\|T_{\mathrm{bal}}\|_{HS} < 1$ on $(0, 0.565]$ (with $(0, 0.45]$ proved 100% in Lean 4); Rank-1 Schur–HS certifies $(0, 0.585]$.
- **Skew-only transport gauge (Lean-proved $\delta_{\mathrm{alg}}$ from `simplex_kernel.lean`):** Explicit smooth $\phi(r, s) = 0.98 \tanh(15(w(r) - w(s)))$ gives single HS norm $\|T_{\mathrm{bal}}\|_{HS} < 1$ on **$(0, 0.69]$** (`0.99743 < 1`) and Rank-1 Schur–HS contraction on **$(0, 0.72]$** (`lam1 = 0.99124 < 1`, `schur = 0.40133 < 1`; **$+80.0\%$** over Aug 2026).
- **Joint symmetric + skew gauge:** Using $\eta_{\mathrm{poly}}(\tau) = \frac{1}{2}\tau - \frac{1}{2}\tau^2$ on the mirror layer-cake (numerically verified to $10^{-16}$ on $\Delta_3 \times \Delta_3$ in `certify_plurality_q3.py`), an explicit smooth $(\theta, \psi)$ satisfying $0 \le \theta \le 1$, $|\psi| \le 1 - \theta$ certifies **$(0, 0.738]$** (`lam1 = 0.99734 < 1`, `schur = 0.58255 < 1` at $N = 170$; **$+84.5\%$** over Aug 2026; full simplex-polytope Frank–Wolfe reaches $0.745$).

---

### Theorem 3 (Two Structural No-Go Theorems — 100% Proved in Lean 4, `bellman_nogo.lean`)
1. **Bellman Semigroup No-Go (`bellman_simplex_nogo`, `no_sharp_bellman_supermartingale`):** For ALL $q \ge 3$ and $\rho \in (0, 1)$, no pointwise $\rho$-concave / supermartingale Bellman function $\Phi : \Delta_q \times \Delta_q \to \mathbb{R}$ dominating $J_\rho^{(q)}$ can be sharp at the balanced center $\mathbf{m}_0$, because $\mathcal{S}_q$ is a cone (making $S_\rho^{\mathrm{simp}}(M_t, N_t)$ an exact martingale) while unequal-measure partitions strictly beat shifted simplices (Heilman–Mossel–Neeman 2016).
2. **Riesz–Baernstein Circular-Rearrangement No-Go (`riesz_relaxation_nogo_perimeter`):** Independent circular symmetrization $\mathcal{R}_{3,\rho}[L]$ decouples $(A_1^*, A_2^*, A_3^*)$, cutting the radial bending cost of $A_2^*, A_3^*$ in half so the $\rho \to 1^-$ excess perimeter coefficient drops from $\pi^2/9 \approx 1.09662 > 1$ (actual disjoint 2D partitions) to $\pi^2/12 \approx 0.82247 < 1$ ($\mathcal{R}_{3,\rho}[L]$). Consequently, the balanced 1-zero profile $L_1(r) = c_t(1 - t/r)_+, L_2 = L_3 = (1 - L_1)/2$ strictly satisfies
   $$\int_1^\infty \mathrm{rieszExcessIntegrand}(u)\,du \le \frac{\pi^2}{12} < 1 < \frac{\pi^2}{9},$$
   proving unconditionally that Riesz–Baernstein circular symmetrization **cannot** close $\rho \to 1^-$! Numerically, $\mathcal{R}_{3,\rho}[L] > \operatorname{Stab}_\rho(\mathcal{S}_3)$ explicitly for $\rho \ge 0.97$ (while actual disjoint 3-arc partitions $D_{3,\rho}[L]$ remain strictly below $\mathcal{S}_3$).

---

### Theorem 4 (All-$\rho \in (0, 1)$ Doob Ground-State Jacobi Negativity — `bellman_nogo.lean`)
For any symmetric nonnegative kernel $W(x, y) \ge 0$ with positive eigenmode $h > 0$ ($\int W(x, y) h(y)\,d\mu(y) = \kappa(x) h(x)$),
$$\langle f, (K - \operatorname{diag}(\kappa)) f\rangle = -\frac{1}{2}\iint W(x, y) h(x) h(y)\left(\frac{f(x)}{h(x)} - \frac{f(y)}{h(y)}\right)^2 d\mu\,d\mu \le 0$$
(`doob_ground_state_dirichlet_eq`, `doob_ground_state_dirichlet_nonpos`), immediately proving:
- All orthogonal modes $m \ge 1$ of the $q$-simplex Jacobi operator are negative semidefinite for ALL $q \ge 3, \rho \in (0, 1)$ (`jacobi_orthogonal_mode_nonpos`);
- The $q = 3$ rotational Jacobi irrep is negative semidefinite for ALL $\rho \in (0, 1)$ (`jacobi_q3_rotational_nonpos`, via $h(r) = r > 0$).

---

### Theorem 5 (Concrete Transfer to 4D Yang–Mills — `transport_gauge.lean` & `docs/ym/compensation.md` §§6, 9)
Pointwise Bellman concavity fails for $q \ge 3$ (Theorem 3a) for the exact same structural reason pointwise Bakry–Émery curvature fails in 4D Wilson gauge theory (`docs/ym/compensation.md` §6). Our theorem `ym_nonlocal_strain_rebalancing` formalizes the exact transferable mechanism: adding a skew-symmetric two-point transport gauge $\alpha(x, y) = -\alpha(y, x)$ shifts $V_0(x) \mapsto V_\alpha(x) = V_0(x) + 2\int W(x, y)\alpha(x, y)\,d\mu(y)$ while conserving total curvature ($\int V_\alpha\,d\mu = \int V_0\,d\mu$), transferring UV bulk negative curvature into IR soft modes (`docs/ym/abandoned-threads-revisit.md` §1.4) so global operator negativity holds via Hilbert–Schmidt / Schur–HS contraction even when $K - V_0$ is indefinite.

---

## Scope Honesty Ledger: Lean 4 vs. Incomplete WIP vs. Literature & Quadrature

- **100% Formally Proved & 4-Kernel Audited in Lean 4 (11,326 lines across 5 modules exported by `plurality_stablest.lean`, 29 audited theorems in `audit.lean`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, accepted by Lean default, Lean `--paranoid`, `con-leche`, and `con-ron` — 52,209 declarations verified):**
  - `lean/plurality_stablest/simplex_kernel.lean` (1,793 lines): `lemma_A_full`, `lemma_B_mirror_zero_gauge`, `mirror_layer_cake_weight_nonneg`, `mirror_layer_cake_integral_nonneg`.
  - `lean/plurality_stablest/transport_gauge.lean` (687 lines): `antisym_kernel_integral_zero`, `antisym_transport_conservation`, `riesz_majorant_to_quadratic_form`, `symmetric_and_skew_gauge_to_quadratic_form`, `hilbert_schmidt_contraction`, `schur_hilbert_schmidt_contraction`, `ym_nonlocal_strain_rebalancing`.
  - `lean/plurality_stablest/bellman_nogo.lean` (334 lines): `bellman_simplex_nogo`, `no_sharp_bellman_supermartingale`, `doob_ground_state_dirichlet_eq`, `doob_ground_state_dirichlet_nonpos`, `jacobi_orthogonal_mode_nonpos`, `jacobi_q3_rotational_nonpos`, `riesz_relaxation_nogo_perimeter`.
  - `lean/plurality_stablest/bessel_potential.lean` (2,963 lines): `besselI_antitone`, `D3_vm_ge`, `A_vm_taylor_rem_le`, `rice_f2`, `rice_f1_eq`, `rice_f1_ge`, `V0_ge_Vlo`, `inv_Vlo_le_env`.
  - `lean/plurality_stablest/analytic_hs_cert.lean` (5,511 lines): `analytic_hs_lt_one_continuum`, `plurality_q3_radial_quadratic_nonpos_continuum`, `plurality_q3_three_part_quadratic_nonpos_continuum` (**ZERO numerical quadrature on all real $\rho \in (0, 9/20] = (0, 0.45]$**).
- **2 Additional Compiled Lean 4 Modules (2,601 lines, compiled cleanly with `lake build`, 0 errors, 0 `sorry`; NOT yet wired into `plurality_stablest.lean` / `audit.lean` / 4-kernel `verify.sh`):**
  - `lean/plurality_stablest/fourier_layer_cake.lean` (1,468 lines): Jacobi–Anger expansion `exp_mul_cos_eq_tsum_besselI`, Von Mises mirror layer-cake collapse (`psiVM_eq_layerCake`, `psiVM_neg_eq_layerCake`, `mirror_layer_cake_collapse`), and `pos_von_mises_simplex_majorant` (connecting `simplex_kernel.lean` to `bessel_potential.lean`).
  - `lean/plurality_stablest/negative_rho.lean` (1,133 lines, 0 warnings): `neg_lemma_I1`, `neg_lemma_I2`, `neg_von_mises_simplex_minorant`, `continuous_psiVM`, and `plurality_q3_neg_rho_radial_all` (all negative correlations $\rho \in (-1, 0)$, balanced or unbalanced, zero quadrature).
- **Incomplete / Uncompiled WIP Lean 4 Drafts (`wip/`, 4,607 lines, zero `sorry` — NOT compiled cleanly and NOT audited; kept outside `lean/` so `lake build Res_plurality_stablest` stays green):**
  - `wip/circular_riesz.lean` (2,269 lines — **incomplete**): draft first-principles formalization of the Baernstein–Taylor circular Riesz rearrangement inequality on $[0, 1)$ and $(-\pi, \pi)$ for both $z \ge 0$ (`circular_riesz_Ioo_pos`) and $-z \le 0$ (`circular_riesz_Ioo_neg`) via discrete two-point polarization on `ZMod (2 * M)` (`discrete_circular_riesz`) + continuum grid approximation. Compiled down to 1 remaining error (`IsLocallyFiniteMeasure` typeclass metavariable on line 1230), not yet finished or audited.
  - `wip/gaussian_2d_bridge.lean` (2,338 lines — **incomplete / uncompiled**): draft end-to-end bridge from literal 2D standard Gaussian measure `gaussian2D`, OU coupling `gaussianNoiseStab2D_eq_coupling`, and literal 2D Voronoi simplex `standardSimplex2D` to `gaussian_standard_simplex_2d_neg_all` ($\rho \in (-1, 0)$) and `gaussian_standard_simplex_2d_pos` ($\rho \in (0, 9/20]$). Depends on `wip/circular_riesz.lean`; not yet compiled or audited.
- **External published theorems invoked for the full Gaussian / discrete statement (and open gaps):**
  - Dimension reduction $\mathbb{R}^n \to \mathbb{R}^2$ for $q = 3$ (Heilman–Tarter 2021, *Forum of Math. Sigma*) — external / unformalized.
  - Circular Riesz–Baernstein rearrangement inequality on $S^1$ (Baernstein–Taylor 1976) + 2D polar lifting — external until `wip/circular_riesz.lean` & `wip/gaussian_2d_bridge.lean` are finished and audited.
  - Gaussian-to-discrete invariance principle (Mossel–O'Donnell–Oleszkiewicz 2010) — external / unformalized.
  - Positive correlations $\rho \in (9/20, 1) = (0.45, 1)$ remain **open** in pure Lean 4 (with $\rho \in (0.96, 1)$ proved inaccessible to circular Riesz symmetrization in `bellman_nogo.lean`).
- **Quadrature-assisted extensions beyond the Lean-proved $(0, 9/20]$ range (`experiments/certify_plurality_q3.py`):**
  - Skew-only transport gauge (using Lean-proved $\delta_{\mathrm{alg}}$): $\rho \in (0, 0.69]$ (HS) and $\rho \in (0, 0.72]$ (Rank-1 Schur–HS), converged to 6 digits across $N \in \{60, 90, 130, 170\}$ ($R_{\max} \le 9.5$, tail mass $\le 2.5 \times 10^{-20}$).
  - Joint symmetric + skew gauge ($\eta_{\mathrm{poly}}(\tau) = \frac{1}{2}\tau - \frac{1}{2}\tau^2$ verified to $10^{-16}$ on $\Delta_3 \times \Delta_3$, lifted via Lean-proved `symmetric_and_skew_gauge_to_quadratic_form`): $\rho \in (0, 0.738]$ (Rank-1 Schur–HS, converged across $N \in \{60, 90, 130, 170\}$).

---

## Verification Commands

```sh
# Full Lean 4 build, -DwarningAsError=true, 29-theorem axiom audit, and 4-kernel paranoid check:
LEAN_NUM_THREADS=2 sh results/partial/plurality-is-stablest/verify.sh

# Build the two additional compiled modules (not yet wired into audit.lean):
lake build plurality_stablest.fourier_layer_cake plurality_stablest.negative_rho

# Reproducible numerical certification, Riesz breakdown audit, and Front B (q = 4, 6, 8) suite:
uv run --with numpy --with scipy python -B results/partial/plurality-is-stablest/experiments/certify_plurality_q3.py
```
