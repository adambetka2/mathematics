# 2nd-Order Dual-Thomson 1-Loop AF Variational Theory, Universal $W_2$-Invariance, Continuum Mass-Gap Bridge, and Flat-$V_c$ ($p = 0$) Obstruction

Self-contained, 100% unconditional Lean 4 library in [`lean/ym_dual_thomson_1loop_af.lean`](lean/ym_dual_thomson_1loop_af.lean) (namespace `Results.YMDualThomson1LoopAF`, built directly atop `ym_mass_gap.scale_anomaly.quantum_greenkubo_uv_theorems` and `ym_mass_gap.scale_anomaly.two_loop_greenkubo_bridge`).

It formalizes BOTH:
1. **The positive 2nd-order Dual-Thomson 1-loop variational machinery & continuum mass-gap bridge** — exact Sylvester Hodge-optimality, Universal $W_2$-Invariance across all cubic-annihilating fluxes, exact $O(\beta^{-3/2})$ Dual-Thomson rate upgrade, strict `< 4` asymptotic-freedom contraction above an explicit $\beta_*$, exact Gate-1 `4D U(1)` zero-shift control, and full wiring into both Pivot 1A (`quantum_greenkubo_subexp_continuum_gap`) and the 2-loop `(β_0 / β_UV)^{51/121}` master bridge (`quantum_gk_two_loop_master_continuum_gap`); AND
2. **The exact Gate-7 flat-$V_c$, $p = 0$ thermodynamic-limit obstruction** — proving rigorously how a deeply negative $k_0 = 0$ temporal slice ($1/L_c$ weight) produces transient negativity at small coarse volumes ($L = 2, 4$) while any positive bulk average $c_{\mathrm{bulk}} > 0$ on $k_0 \neq 0$ slices forces a sign flip $c_{\mathrm{1loop}}(L_c) > 0$ for all $L_c > 1 + |s_0| / c_{\mathrm{bulk}}$ and a strict weak-coupling obstruction $\theta(L_c, \beta) > 4$ uniformly in large $L_c$.

---

## 1. Unconditional Kernel-Verified Lean 4 Theorems (`lean/ym_dual_thomson_1loop_af.lean`)

Verified via `LEAN_NUM_THREADS=1 lake build Res_ym_dual_thomson_1loop_af` and `lake env lean -DwarningAsError=true results/ym-dual-thomson-1loop-af/lean/ym_dual_thomson_1loop_af.lean` with ZERO errors, ZERO warnings, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`sorryAx`, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### §1. Exact Sylvester Hodge-Optimality & Zero-Divergence of $W_1^{\mathrm{Sylv}}$
- `M_sylv`, `M_naive`, `energy1`: eigenbasis 1-loop flux matrices $M^{\mathrm{Sylv}}_{ab} = Q_{ab}/(\lambda_a + \lambda_b)$, $M^{\mathrm{naive}}_{ab} = Q_{ab}/(2\lambda_a)$, and Gaussian energy $\mathcal{E}_1(M) = \mathrm{Tr}(H^{-1} M^\top M) = \sum_{a,b} M_{ab}^2 / \lambda_b$.
- `sylvester_symm`, `sylvester_cancels_quadratic`, `naive_cancels_quadratic`: exact symmetry of $M^{\mathrm{Sylv}}$ and exact quadratic drift cancellation $\lambda_a M_{ab} + \lambda_b M_{ba} = Q_{ab}$.
- `sylvester_gradient_energy_optimal`: **Exact Pythagorean Hodge Orthogonality & Global Uniqueness** — for EVERY quadratic-canceling $M$,
  $$\mathcal{E}_1(M) = \mathcal{E}_1(M^{\mathrm{Sylv}}) + \sum_{a,b} \frac{(M_{ab} - M^{\mathrm{Sylv}}_{ab})^2}{\lambda_b} \ge \mathcal{E}_1(M^{\mathrm{Sylv}}),$$
  with strict inequality whenever $M \neq M^{\mathrm{Sylv}}$.
- `naive_minus_sylvester_energy_exact`: closed-form excess
  $$\mathcal{E}_1(M^{\mathrm{naive}}) - \mathcal{E}_1(M^{\mathrm{Sylv}}) = \sum_{a,b} \frac{Q_{ab}^2 (\lambda_a - \lambda_b)^2}{4 \lambda_a^2 \lambda_b (\lambda_a + \lambda_b)^2} \ge 0.$$
- `sylvester_trace_zero_of_diag_zero`, `sylvester_trace_zero_of_color_offdiag`: exact vanishing diagonal and zero linear divergence $\sum_a M^{\mathrm{Sylv}}_{aa} = 0$ on traceless / color-off-diagonal commutator sources (flat $V_c = 1$).

### §2. Exact Euler Cubic Annihilation & Universal $W_2$-Invariance Theorem
- `IsSymm3`, `G_grad`, `G_euler`, `quadFlux`, `cubicPot`, `cCross`, `cDiv`, `cTotal`: full $S_3$-symmetric cubic tensors, gradient flux $G^{\mathrm{grad}}_{abc} = T_{abc}/(\lambda_a+\lambda_b+\lambda_c)$, Euler flux $G^{\mathrm{Euler}}_{abc} = T_{abc}/(3\lambda_a)$, direct cross-term $c_{\mathrm{cross}}(G) = \sum_{a,b} w_{0,a} G_{abb}/\lambda_b$, and divergence-counterterm shift $c_{\mathrm{div}}(G) = 2\sum_{a,b} (w_{0,a}/\lambda_a) G_{bab}$.
- `grad_cubic_annihilation`, `euler_cubic_annihilation`, `cubic_annihilation_poly`: both $G^{\mathrm{grad}}$ and $G^{\mathrm{Euler}}$ satisfy $\lambda_a G_{abc} + \lambda_b G_{bca} + \lambda_c G_{cab} = T_{abc}$, annihilating $\varphi_3(u) = \frac{1}{6}\sum T_{abc} u_a u_b u_c$ identically on every configuration $u$.
- `universal_w2_invariance`: **Universal $W_2$-Invariance Theorem** — for EVERY $(b,c)$-symmetric cubic-annihilating tensor $G$,
  $$c_{\mathrm{cross}}(G) + c_{\mathrm{div}}(G) = \sum_{a,b} \frac{w_{0,a}}{\lambda_a}\frac{T_{abb}}{\lambda_b} = c_{\mathrm{total}}(T)$$
  is **identically independent of $G$**.
- `w2_grad_eq_euler`, `w2_euler_split_ratios`, `w2_grad_split_ratios`: exact equality of gradient and Euler shifts, exact $\frac{1}{3} + \frac{2}{3}$ split for $W_2^{\mathrm{Euler}}$, and exact mode-wise $\frac{\lambda_a}{\lambda_a + 2\lambda_b} + \frac{2\lambda_b}{\lambda_a + 2\lambda_b} = 1$ split for $W_2^{\mathrm{grad}}$.
- `dual_thomson_1loop_min_energy_shift`: combines §1 and §2 to show the total 1-loop Dual-Thomson shift $\mathcal{E}_1(M) + c_{\mathrm{cross}}(G) + c_{\mathrm{div}}(G)$ is independent of $G$ and uniquely minimized at $M = M^{\mathrm{Sylv}}$ with exact floor $\mathcal{E}_1(M^{\mathrm{Sylv}}) + c_{\mathrm{total}}(T)$.

### §3. Exact $O(\beta^{-3/2})$ Dual-Thomson Upgrade, Strict `< 4` AF Continuum Bridge, & Gate-1 `4D U(1)` Control
- `dual_thomson_order2_asymptotic_bound` & `dual_thomson_order2_hilbert_bound`: given $E_W \le 4 + c_1/\beta + C_2/\beta^2$, $E_r \le C_r/\beta^2$, and $\gamma_{\mathrm{fluct}} \ge \gamma_0 \beta$, proves
  $$\bigl(\sqrt{E_W} + \sqrt{E_r / \gamma_{\mathrm{fluct}}}\bigr)^2 \le 4 + \frac{c_1}{\beta} + \frac{K_{\mathrm{rem}}}{\beta^{3/2}}$$
  with explicit closed-form $K_{\mathrm{rem}} = C_2 + 2\sqrt{4 + \max(c_1,0) + C_2}\sqrt{C_r/\gamma_0} + C_r/\gamma_0$ (composed directly with `dual_thomson_greenkubo_bound` in Hilbert space).
- `dual_thomson_2loop_strictly_lt_four`: whenever $c_1 = -c_{\mathrm{neg}} < 0$, provides the explicit constructive threshold $\beta_* = \max\bigl(1, (2 K_{\mathrm{rem}} / c_{\mathrm{neg}})^2\bigr) > 0$ guaranteeing for all $\beta \ge \beta_*$:
  $$\theta_{\mathrm{DT}}^{(2)}(\beta) \le 4 - \frac{c_{\mathrm{neg}}/2}{\beta} < 4, \qquad \theta_{\mathrm{DT}}^{(2)}(\beta) \le 4\,\frac{\beta - \Delta\beta}{\beta} \quad (\text{whenever } 4\Delta\beta \le c_{\mathrm{neg}}/2).$$
- `dual_thomson_2loop_continuum_gap`: wires `dual_thomson_2loop_strictly_lt_four` directly into Pivot 1A `quantum_greenkubo_subexp_continuum_gap` to establish strictly positive `HasContinuousGap` and dyadic `Axis.SmallMean` for any compact simple `g : Gauge` (including `su2Gauge`).
- `u1_1loop_shift_eq_zero`: exact **Gate-1 `4D U(1)` Zero-Shift Control** — when $Q = 0$ and $T = 0$ (Abelian $[A, B] = 0$), $\mathcal{E}_1(M^{\mathrm{Sylv}}) = 0$ and $c_{\mathrm{cross}}(G) + c_{\mathrm{div}}(G) = 0$, so $c_{\mathrm{1loop}}^{U(1)} = 0$ identically.

### §4. Exact Flat-$V_c$, $p = 0$ Thermodynamic-Limit Obstruction Theorem (Gate 7)
- `sliceAvg`, `bzAvg`, `bzModel`, `bzAvg_eq_avg_sliceAvg`: exact 4D coarse Brillouin-zone average over $L_c^4$ momenta $(k_0, k_\perp) \in \mathrm{Fin}\,L_c \times (\mathrm{Fin}\,3 \to \mathrm{Fin}\,L_c)$ factored into 3D spatial slice averages.
- `brillouin_slice_sign_flip_obstruction`: whenever the $k_0 = 0$ slice is bounded below by $s_0$ (even deeply negative) while every $k_0 \neq 0$ slice satisfies $\ge c_{\mathrm{bulk}} > 0$:
  1. $\mathrm{bzAvg}(L_c) \ge \frac{1}{L_c} s_0 + \frac{L_c - 1}{L_c} c_{\mathrm{bulk}}$;
  2. Small-volume negativity holds at $L_c = 1$ ($= s_0$) and $L_c = 2$ ($= (s_0 + c_{\mathrm{bulk}})/2$ when $s_0 < -c_{\mathrm{bulk}}$);
  3. Strict sign flip $\mathrm{bzAvg}(L_c) > 0$ holds for ALL $L_c > 1 + |s_0| / c_{\mathrm{bulk}}$, with uniform floor $\ge c_{\mathrm{bulk}}/2$ for all $L_c \ge 2 + 2|s_0|/c_{\mathrm{bulk}}$ and exact limit $\to c_{\mathrm{bulk}} > 0$ as $L_c \to \infty$.
- `positive_c1loop_no_go_below_four`: any family with $\theta(\beta) \ge 4 + c_{\mathrm{pos}}/\beta - C_{\mathrm{rem}}/\beta^{3/2}$ ($c_{\mathrm{pos}} > 0$) satisfies $\theta(\beta) > 4$ strictly for all $\beta > (C_{\mathrm{rem}} / c_{\mathrm{pos}})^2$.
- `flat_polyakov_p0_thermodynamic_obstruction`: combines both into per-volume and **volume-uniform** ($\beta > (2 C_{\mathrm{rem}} / c_{\mathrm{bulk}})^2$ for all $L_c \ge 2 + 2|s_{\min}|/c_{\mathrm{bulk}}$) strict no-go thresholds $\theta(L_c, \beta) > 4$.

### §5. Unified 2-Loop Continuum Mass-Gap Bridge & 1-Loop Sign Trichotomy
- `dual_thomson_2loop_master_continuum_gap`: wires `dual_thomson_2loop_strictly_lt_four` directly into `quantum_gk_two_loop_master_continuum_gap`, cancelling the 2-loop asymptotic-scaling factor $(\beta_0/\beta_{\mathrm{UV}})^{51/121}$ into `HasContinuousGap` and dyadic `Axis.SmallMean`.
- `dual_thomson_1loop_dichotomy`: packages the complete weak-coupling trichotomy ($c_1 < 0 \Rightarrow \theta < 4$; $c_1 = 0 \Rightarrow$ Gate-1 `U(1)` zero shift; $c_1 > 0 \Rightarrow \theta > 4$ obstruction).

---

## 2. Empirical Separation: Live Finite-Volume Results vs. $L = 6$ Gate-7 Obstruction

The unconditional theorems above explain and formally separate the exact empirical regimes observed in our 2nd-order Dual-Thomson flat-$V_c$, $p = 0$ Polyakov-mode benchmarks:

| Lattice Size | Coarse $L_c = L/2$ | Observed 1-Loop Shift $c_{\mathrm{1loop}}$ | Live 2nd-Order Dual-Thomson Bound $\theta_{\mathrm{DT}}^{(2)}$ | Formal Regime (§1–§5) |
| --- | ---: | ---: | --- | --- |
| $L = 2$ | $L_c = 1$ | $-47.75 < 0$ | $\theta_{\mathrm{DT}}^{(2)} = 3.905\text{--}3.994 < 4$ (strictly below $4$) | $k_0 = 0$ slice only (`1/L_c = 1`); §3 strict `< 4` regime |
| $L = 4$ | $L_c = 2$ | $-0.854 < 0$ | Marginal negative residual ($1/2$ weight on $k_0 = 0$) | Small-$L_c$ negative window (`brillouin_slice_sign_flip_obstruction`) |
| $L = 6$ | $L_c = 3$ | $+1.539 > 0$ | Sign flip to $> 4$ at weak coupling ($2/3$ weight on $k_0 \neq 0$) | **Gate-7 Thermodynamic Obstruction** (`flat_polyakov_p0_thermodynamic_obstruction`) |

> **Update, 21 December 2026.** The sign flip in this table belongs to the non-gradient trial flux used
> here. For the *optimal* flux on the same flat background the coefficient stays negative: `-4.24, -2.32,
> -2.12` at `L = 4, 6, 8` and `-2.0815` in large volume, against the required `-1.03`
> ([results](../../ym/data/hodge-one-loop.txt), [script](../../ym/experiments/hodge_one_loop.py)).
> The theorems in §4 are unaffected. They concern the trial flux.

### Honest Status & Next Architectural Consequence
- **What IS unconditionally proved here:** Every algebraic identity (§1–§2), the sharp $O(\beta^{-3/2})$ upgrade and conditional continuum mass-gap bridges under $c_1 < 0$ (§3, §5), exact Gate-1 `4D U(1)` separation (§3), and the rigorous Gate-7 no-go theorem for the flat-background $p = 0$ unrenormalized-metric Polyakov mode (§4).
- **What is NOT claimed:** Because the flat-$V_c$, $p = 0$ Polyakov mode flips sign to $c_{\mathrm{1loop}} = +1.539 > 0$ at $L = 6$ ($L_c = 3$) as the positive non-Abelian blocking-map variance $c_{W_1}$ on $k_0 \neq 0$ bulk slices overwhelms the $1/L_c$-suppressed $k_0 = 0$ slice, this single flat-$V_c$, $p = 0$ unrenormalized-metric construction **cannot** feed the $c_1 < 0$ hypothesis of `dual_thomson_2loop_continuum_gap` uniformly as $L \to \infty$. Achieving a genuinely volume-uniform $c_1(L) \le -c_{\mathrm{neg}} < 0$ requires moving beyond the flat-$V_c$, $p = 0$ unrenormalized-metric Polyakov mode (e.g., gauge-covariant / renormalized coarse metric or nontrivial $p \neq 0$ / background-field modes where the true 1-loop asymptotic-freedom coefficient $-4 b_0 \ln 2 < 0$ governs the bulk Brillouin zone).

---

## 3. Reproducibility & Verification

```bash
LEAN_NUM_THREADS=1 lake build Res_ym_dual_thomson_1loop_af
# Exact L=6 (Lc=3, 81 blocks) Brillouin-zone p=0 sign-flip & L=4 transverse F_{01} != 0 C probes:
cc -O3 -framework Accelerate results/ym-dual-thomson-1loop-af/c/probe_c1loop_L6.c -lm -o /tmp/probe_c1loop_L6 && /tmp/probe_c1loop_L6
cc -O3 -framework Accelerate results/ym-dual-thomson-1loop-af/c/probe_c1loop_transverse_L4.c -lm -o /tmp/probe_c1loop_trL4 && /tmp/probe_c1loop_trL4
```
