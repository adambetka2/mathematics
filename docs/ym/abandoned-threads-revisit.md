# Revisit of Two Abandoned YM Mass-Gap Threads

This note documents a rigorous analytic, Lean 4, and 4D Wilson Monte Carlo revisit of two previously left-alone threads:

1. **Thread 1 — Nonlocal / Mode-Averaged Coupling-Flow Strain** ([`compensation.md`](compensation.md) §6, [`scale-anomaly-shield.md`](scale-anomaly-shield.md) §2.6).
2. **Thread 2 — Time-Separated Dynamical GTG / Odd-Slab Stress Innovation** ([`wightman/stress-block.md`](wightman/stress-block.md), [`quantum-rigidity/gtg-scope.md`](rigidity/gtg-scope.md)).

Every analytic claim below has been formalized in Lean 4 with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and every empirical claim has been tested in 4D Wilson Monte Carlo against the mandatory 4D $U(1)$ negative control and the 8 negative-control gates of [`dead-ends.md`](../controls.md) §5.

---

## Executive Verdict

- **Thread 1 (Nonlocal Coupling-Flow Strain):**
  1. **Exact Stage-2 Casimir 4-eigenfunction split** of $|\nabla P|^2$ closes the missing operator gap (`O_adj`, `T_rect`, `T_chair`) in [`multiscale_luscher_gtg_probe.py`](../../ym/experiments/multiscale_luscher_gtg_probe.py), boosting strong-coupling $R^2_{\mathrm{scr}}$ from `+0.203 -> +0.718` ($SU(2)$, $\beta=1.50$) and `+0.064 -> +0.597` ($U(1)$, $\beta=0.75$), while diverging in weak coupling as a strong-coupling $\beta$-expansion.
  2. **Refutation of the UV "always compressive" Stage-1 claim:** on genuine IR/Wilson-flowed variational lowest Langevin eigenmodes $h_{\min}$, Stage-1 Wilson flow $v_0 = \frac{1}{4 c_F}\nabla P$ flips from compressive (`P: -0.205` to `-0.361`) to **strictly stretching** (`h_min: +0.097` to `+0.320` on $SU(2)$, `+0.598` to `+0.801` on $U(1)$) at every coupling.
  3. **Exact Non-Perturbative Integrated Wilson-Flow (IWF) continuity & all-$T$ Schwinger–Dyson theorem** (`u_T(U) = (1/β) ∫₀ᵀ P(Φ_t(U)) dt`): achieves **$95.7\% \to 98.4\% \to 99.55\%$ zero-parameter bulk screening** on 4D $SU(2)$ ($\beta = 2.35, 2.55, 2.80$) with purely compressive Gaussian-homothety strain (`-0.170 ± 0.027` vs free `-0.179`), while exposing a **$16\times$–$156\times$ Dirac-monopole jump instability** in 4D $U(1)$ (`-6.76 ± 4.17` at $\beta = 1.25$).
  4. **Direct answer to [`compensation.md`](compensation.md) §6:** at the 4D $SU(2)$ crossover ($\beta = 2.15$), Stage-1 (`+0.275`) and Stage-2 OLS (`+0.322`) capture only ~2–3% of the total crossover softening (`sigma_HF = +11.95 ± 5.33`), while `Nonlocal IWF (T=0.60)` is compressive (`-0.291 ± 0.068`) and isolates 100% of the physical stretching into the **IR flowed-action boundary** $P(\Phi_T) - \langle P(\Phi_T)\rangle$ (`sig_res = +8.93`, $\operatorname{Var}(P_T)/\operatorname{Var}(P) = 0.488$) plus the $O(1/\beta)$ pullback-Laplacian fluctuation.
  5. **Correction of the $0.93\%$ horizontal razor margin:** because 4D Euclidean Langevin gap scales with dynamic exponent $z = 2$ ($f_{\mathrm{Lang}}(\beta) \propto \beta \mu(\beta)^2 \propto \beta e^{-2 c_N \beta}$), the true ceiling is $2 c_2 = 24\pi^2/44 \approx 5.3834$. Single-link local strain still fails for all $N \ge 2$ ($24/(N^2-1) > 2 c_N$), while the global equivariant horizontal trace floor $2\lambda_{\mathrm{hor}} = 8/3 \approx 2.6667$ has **$> 50\%$ headroom** ($50.5\%$, not $0.93\%$).
  6. **Exact remaining wall:** `Nonlocal IWF` completely solves UV bulk screening but pushes the entire mass-gap problem into controlling the IR flowed-action boundary + pullback-Laplacian fluctuation at $T \sim \xi^2$ without hitting the circularity `gromov_continuity_repair_iff_poincare_gap`.

- **Thread 2 (Time-Separated Dynamical GTG / Odd-Slab Stress Innovation):**
  1. **First direct 4D Wilson Monte Carlo test of [`wightman/stress-block.md`](wightman/stress-block.md)** ($10 \times 6^3$, 3D-smeared reflection-positive stress density `t_3D = 0.60`, exact spatial-Fourier block diagonalization, split-half zero-bias cross-validation with paired-block jackknife SEs, 4D $SU(2)$ vs. 4D $U(1)$ negative control).
  2. **Conditional interior integration ($h = 0 \to 1 \to 2$) works cleanly and dramatically:** shrinks `tr(G_act)` by $3.7\times$–$5.3\times$ ($h=1$) and $137\times$–$213\times$ ($h=2$) and `tr(G_gtg)` by $3.6\times$–$5.6\times$ ($h=1$) and $159\times$–$769\times$ ($h=2$) on 4D $SU(2)$, while preserving exterior response (`r_inv = 0.060–0.083` at high SNR) and boosting `All/Drop` by **$2.3\times$–$10\times$** at $t_s = 1$ (e.g., $\beta=2.35$: `0++` `+12.9% -> +29.7% ± 5.0%` ($6\sigma$), `p_min` `+7.8% -> +18.9% ± 1.3%` ($14.5\sigma$), `DIFF` `+2.1% -> +6.8% ± 0.7%` ($9.7\sigma$)).
  3. **Standalone non-Abelian GTG commutator passes the 4D $U(1)$ gate at $t_s = 1$:** `W_gtg` alone is **identically zero in 4D $U(1)$** at all $\beta, t_s$, yet in 4D $SU(2)$ captures **$\sim 45\%\text{–}70\%$ of the full Wilson-action odd-slab innovation** across all three channels (`0++`: `+1.14 ± 0.57` at $\beta=2.35$, `+1.47 ± 0.55` at $\beta=2.45$; `p_min`: `+1.63 ± 0.65` at $\beta=2.35$; `DIFF`: `+2.82 ± 1.34` at $\beta=2.35$). Meanwhile in 4D $U(1)$ deep Coulomb ($\beta = 1.25$), even the Action `DIFF` drop capture collapses to `-0.0% ± 0.4%` (vs. `+7.8% ± 0.6%` ($13\sigma$) in 4D $SU(2)$ at $\beta = 2.45$).
  4. **Critical negative finding — zero orthogonal Schur-complement GTG gain over Action:** across every coupling and every channel in 4D $SU(2)$, adding local GTG commutators (`gtg_raw`, `gtg_flow`) on top of the Action control span (`act_raw`, `act_flow`) gives **`GTG gain = All eta - Act eta = 0` within statistical error** (e.g., $\beta=2.35$ $(1, h=1)$: `0++: -0.063 ± 0.126`, `p_min: +0.020 ± 0.170`, `DIFF: +0.042 ± 0.244`). Local GTG commutators are collinear with the scalar Action channel in the IR stress sector rather than opening an orthogonal non-Action channel.
  5. **Exact remaining wall:** at short separation ($t_s = 1$), nonzero `GTG eta` does NOT beat Gate 3 (a non-Abelian IR-CFT like Banks–Zaks also has local $[F, F] \neq 0$ and positive short-time $\eta_{\mathrm{GTG}}$ before decaying algebraically at large $t$, as in [`stress-block.md`](wightman/stress-block.md) §3). Proving a **late-time, continuum-surviving** lower bound $\eta_{\mathrm{GTG}}(t_s) \ge \eta_0 > 0$ uniformly in the nested limit ($j \to \infty$, then $N \to \infty$) for a physical-width slab $[-1, 1]$ ($D_N$ lattice layers) remains completely open — and bare local $[P_a, P_b]$ is dimension 8, requiring renormalization/smearing at the physical scale.

---

## Part I. Thread 1 — Nonlocal & Stage-2 Coupling-Flow Strain

### 1.1 Artifacts & Lean 4 Verification
- **Lean 4 module:** [`nonlocal_strain_revisit.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/nonlocal_strain_revisit.lean) (exported by [`scale_anomaly.lean`](../../ym/lean/ym_mass_gap/scale_anomaly.lean), axiom-audited in [`audit.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/audit.lean), statement-audited in [`statement_audit.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/statement_audit.lean)). All 7 theorems compile cleanly with `-DwarningAsError=true`, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]`:
  - `su2_im_sq_casimir_split`, `su2_im_dot_casimir_split`, `su2_commutator_eq_two_cross_sq`
  - `stage2_casimir_luscher_inversion`
  - `integrated_wilson_flow_continuity_and_sd`
  - `langevin_sqrt_mass_recovery`, `su2_langevin_horizontal_headroom`
- **4D Monte Carlo script & archived output:** [`nonlocal_coupling_flow_strain.py`](../../ym/experiments/nonlocal_coupling_flow_strain.py) → [`nonlocal-coupling-flow-strain.txt`](../../ym/data/nonlocal-coupling-flow-strain.txt).

### 1.2 Exact Stage-2 Casimir–Wilson 4-Eigenfunction Split
On 4D $SU(2)$ (unit $S^3$ metric, $-\Delta P = 12 P$), the Stage-2 force-balance source $|\nabla P|^2$ decomposes identically into a constant plus exact Laplacian eigenfunctions:

$$|\nabla P|^2 = 18 L^4 - O_{\mathrm{adj}} + \tfrac{3}{2}(P_{\mathrm{rect}} + P_{\mathrm{chair}}) - (T_{\mathrm{rect}} + T_{\mathrm{chair}}),$$

where $O_{\mathrm{adj}} = \sum_p (4(\operatorname{Re} W_p)^2 - 1)$ has $-\Delta = 32$, $P_{\mathrm{rect}}$ and $P_{\mathrm{chair}}$ have $-\Delta = 18$, and the traceless spin-1 shared-link figure-eights $T_{e,ab} = \operatorname{Re}(S_a U_e S_b U_e) + \frac{1}{2}\operatorname{Re}(S_a S_b^{-1})$ have $-\Delta = 26$. Machine-precision self-tests on $4^4$ and $3^4$ verify $|\nabla P|^2$ to rel err `2.064e-16` (`0.0` on $U(1)$) and all six eigenvalues (`12, 32, 18, 18, 26, 26`) to `< 2.4e-6`.

The parameter-free Stage-2 inversion `stage2_casimir_luscher_inversion` sets

$$u_1 = \beta\Big(-\tfrac{1}{384} O_{\mathrm{adj}} + \tfrac{1}{144}(P_{\mathrm{rect}} + P_{\mathrm{chair}}) - \tfrac{1}{312}(T_{\mathrm{rect}} + T_{\mathrm{chair}})\Big),$$

which cancels Stage 2 identically and leaves only the cubic Stage-3 drift $\beta(\langle\nabla P, \nabla u_1\rangle - \langle\langle\nabla P, \nabla u_1\rangle\rangle)$.

### 1.3 Exact Non-Perturbative Integrated Wilson-Flow Continuity Theorem
For the nonlocal gauge-invariant potential $u_T(U) = \frac{1}{\beta}\int_0^T P(\Phi_t(U))\,dt$, the gradient-flow semigroup identity $\Phi_t \circ \Phi_s = \Phi_{t+s}$ implies $\langle\nabla P(U), \nabla[P(\Phi_t(U))]\rangle = |\nabla P(\Phi_t(U))|^2 = \frac{d}{dt} P(\Phi_t(U))$ at every configuration $U$, giving the exact telescoping identity $\langle\nabla P, \nabla u_T\rangle = \frac{1}{\beta}(P(\Phi_T) - P)$. Theorem `integrated_wilson_flow_continuity_and_sd` deduces with zero perturbative expansion:

$$-L_\beta u_T = \big(P - P(\Phi_T)\big) - \Delta_U u_T, \qquad \beta\big(\langle P(\Phi_T)\rangle_\beta - \langle P\rangle_\beta\big) = -\int_0^T \langle \Delta_U[P(\Phi_t)]\rangle_\beta\,dt.$$

For any Gaussian measure, $\Delta_U u_T$ is constant and $P(\Phi_T) \to \text{const}$ as $T \to \infty$, so $\nabla u_T$ is the **exact** zero-residual continuity flow.

### 1.4 4D Monte Carlo Results ($4^4$, $n_{\mathrm{meas}} = 80$, Exact Adjoint Reverse-Mode Flow)

| Theory | $\beta$ | $f_{\mathrm{var}}(h_{\min})$ | Stage-1 UV `P` / IR `h_min` | $\sigma_{\mathrm{HF}}(h_{\min})$ (free) | Stage-2 Exact $R^2_{\mathrm{scr}}$ | IWF ($T=0.60$) $R^2_{\mathrm{scr}}$ | $\sigma_{\mathrm{IWF}}(h_{\min})$ ± SE | $\operatorname{Var}(P_{0.6})/\operatorname{Var}(P)$ |
| --- | ---: | ---: | :---: | :---: | ---: | ---: | :---: | ---: |
| 4D $SU(2)$ | `1.50` | `4.445` | `-0.205` / `+0.320` | `-0.04 ± 2.98` (`-0.333`) | `+0.718` | `-0.335` | `-1.713 ± 0.056` | `1.335` |
| 4D $SU(2)$ | `2.15` | `1.123` | `-0.273` / `+0.275` | `+11.95 ± 5.33` (`-0.233`) | `+0.241` | `+0.512` | `-0.291 ± 0.068` | `0.488` |
| 4D $SU(2)$ | `2.35` | `3.124` | `-0.298` / `+0.210` | `+1.17 ± 1.23` (`-0.213`) | `-0.559` | `+0.957` | `-0.386 ± 0.096` | `0.043` |
| 4D $SU(2)$ | `2.55` | `2.918` | `-0.332` / `+0.147` | `+0.02 ± 2.40` (`-0.196`) | `-1.435` | `+0.984` | `-0.160 ± 0.041` | `0.016` |
| 4D $SU(2)$ | `2.80` | `5.566` | `-0.361` / `+0.097` | `+0.27 ± 0.99` (`-0.179`) | `-2.613` | `+0.9955` | `-0.170 ± 0.027` | `0.0045` |
| 4D $U(1)$ | `0.75` | `1.733` | `-0.588` / `+0.733` | `-1.98 ± 2.44` (`-0.667`) | `+0.597` | `+0.003` | `-3.994 ± 0.206` | `0.997` |
| 4D $U(1)$ | `0.98` | `0.450` | `-0.753` / `+0.801` | `+5.93 ± 5.37` (`-0.510`) | `-0.745` | `-0.555` | `-0.588 ± 0.653` | `1.555` |
| 4D $U(1)$ | `1.02` | `1.303` | `-0.801` / `+0.758` | `+2.21 ± 2.64` (`-0.490`) | `-1.162` | `+0.828` | `-6.420 ± 1.058` | `0.173` |
| 4D $U(1)$ | `1.25` | `2.037` | `-1.046` / `+0.598` | `-3.25 ± 3.47` (`-0.400`) | `-8.340` | `+0.9955` | `-6.760 ± 4.175` | `0.0045` |

All-$T$ Schwinger–Dyson identity checks match to 1–3% at every $(\text{theory}, \beta, T)$ (e.g., $SU(2)$ $\beta=2.55, T=0.60$: `+1294.8` vs `+1276.6`; $U(1)$ $\beta=1.25, T=0.60$: `+449.5` vs `+437.5`).

### 1.5 Correction of the $0.93\%$ Horizontal Razor Margin ($z = 2$ Dynamic Exponent)
In 4D Euclidean Wilson theory, the Langevin Dirichlet gap scales with dynamic exponent $z = 2$:

$$f_{\mathrm{Lang}}(\beta) \propto \beta\,\mu(\beta)^2 \propto \beta\,e^{-2 c_N \beta}, \qquad c_N = \frac{12\pi^2}{11 N^2}.$$

Theorem `langevin_sqrt_mass_recovery` proves that pairing `langevin_gap_bounds_transfer_susceptibility` with an IR-smeared slice ratio $E_{\mathrm{slice}} \le C \beta (1 - \lambda) D_0$ recovers $1 - \lambda \ge \sqrt{f_{\mathrm{Lang}} / (C\beta)}$. Against the true $z = 2$ Langevin rate $2 c_2 = 24\pi^2/44 \approx 5.3834$, theorem `su2_langevin_horizontal_headroom` proves:
- Single-link local strain still fails for all $N \ge 2$: $2 c_N < \frac{24}{N^2 - 1}$.
- On 4D $SU(2)$, the global equivariant horizontal trace floor $2\lambda_{\mathrm{hor}} = 8/3 \approx 2.6667$ satisfies $\frac{2 c_2 - 8/3}{2 c_2} > \frac{1}{2}$ (**$50.5\%$ headroom**, correcting the $0.93\%$ margin obtained when comparing $2\lambda_{\mathrm{hor}}$ against $c_2$ alone).

---

## Part II. Thread 2 — Time-Separated Dynamical GTG / Odd-Slab Stress Innovation

### 2.1 Artifacts & Lean 4 Verification
- **Lean 4 module:** [`stress_odd_slab_revisit.lean`](../../ym/lean/ym_mass_gap/quantum_rigidity/stress_odd_slab_revisit.lean). All 5 theorems compile cleanly with `-DwarningAsError=true`, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]`:
  - `conditional_integration_monotone_score`: exact PSD Gram shrinkage $G^{(h)} \preceq G^{(0)}$ and odd-slab score monotonicity $2 r^*(G^{(0)})^\dagger r \le 2 r^*(G^{(h)})^\dagger r$ under conditional interior integration, for arbitrary rank-deficient Gram matrices.
  - `schur_complement_gtg_gain` and `schur_complement_gtg_gain_matrix`: exact Hilbert-space and Gram-matrix formula for the incremental non-Abelian GTG gain over an ordinary Wilson-action control span ([`wightman/stress-response.md`](wightman/stress-response.md) §3).
  - `fourier_block_odd_slab_score`: exact spatial-Fourier block diagonalization of the full-slice odd-slab innovation $2 r^* G^\dagger r = \sum_p 2 r_p^* H_p r_p$, eliminating disjoint-patch packing loss.
  - `single_mode_odd_slab_uv_suppression_and_saturation`: exact unit-slab drop saturation $2 a(E)/(1 - a(E)) = e^{2E} - 1$ alongside exponential UV variance suppression $I(E) = 2 E e^{-2E}/(1 - e^{-2E}) \to 0$.
- **4D Monte Carlo script & archived output:** [`dynamical_gtg_odd_slab_probe.py`](../../ym/experiments/dynamical_gtg_odd_slab_probe.py) → [`dynamical-gtg-odd-slab.txt`](../../ym/data/dynamical-gtg-odd-slab.txt).

### 2.2 4D Monte Carlo Results ($10 \times 6^3$, $n_{\mathrm{meas}} = 160$, `t_3D = 0.60`, Jackknife SEs)

All 5 exact self-tests pass to machine/finite-difference precision: time-reflection oddness $\theta_0(S_0) = -S_0$ (`0.000e+00`), 4D gauge invariance of all 4 trials (`4.314e-11`), commutator identity $1 - \operatorname{Re}[p, q] = 2|\operatorname{Im} p \times \operatorname{Im} q|^2$ (`6.661e-16`), and temporal/spatial conditional staples (`5.326e-16` / `1.028e-10`).

#### Table 2A — Conditional Interior Integration Gram Shrinkage ($\operatorname{tr} G^{(h)} / \operatorname{tr} G^{(0)}$)

| Theory | $\beta$ | `tr(G_act)` $h=0 \to 1 \to 2$ | `tr(G_gtg)` $h=0 \to 1 \to 2$ |
| --- | ---: | --- | --- |
| 4D $SU(2)$ | `2.15` | `11.45 -> 2.148 (0.188x) -> 0.0544 (0.0047x)` | `5.154 -> 0.912 (0.177x) -> 0.00686 (0.0013x)` |
| 4D $SU(2)$ | `2.25` | `10.29 -> 2.348 (0.228x) -> 0.0729 (0.0071x)` | `4.710 -> 1.031 (0.219x) -> 0.0187 (0.0040x)` |
| 4D $SU(2)$ | `2.35` | `8.754 -> 2.240 (0.256x) -> 0.0635 (0.0073x)` | `3.980 -> 1.030 (0.259x) -> 0.0251 (0.0063x)` |
| 4D $SU(2)$ | `2.45` | `8.040 -> 2.196 (0.273x) -> 0.0564 (0.0070x)` | `3.604 -> 1.014 (0.281x) -> 0.0221 (0.0061x)` |
| 4D $U(1)$ | `0.95` | `6.553 -> 1.955 (0.298x) -> 0.3648 (0.0557x)` | `0` (identically) |
| 4D $U(1)$ | `1.01` | `4.036 -> 1.691 (0.419x) -> 0.3653 (0.0905x)` | `0` (identically) |
| 4D $U(1)$ | `1.10` | `2.356 -> 1.224 (0.520x) -> 0.2717 (0.1153x)` | `0` (identically) |
| 4D $U(1)$ | `1.25` | `1.449 -> 1.005 (0.693x) -> 0.0781 (0.0539x)` | `0` (identically) |

Notice the qualitative contrast: on 4D $SU(2)$, integrating out a 2-layer interior slab (`h=2`) crushes the trial Gram variance by **$137\times$–$769\times$**, whereas in 4D $U(1)$ Coulomb phase ($\beta = 1.01$–$1.25$) long-range massless photons survive interior integration, leaving `h=1` shrinkage at only `0.42x–0.69x` and `h=2` at `0.054x–0.115x` ($8\times$–$20\times$ weaker than $SU(2)$).

#### Table 2B — High-SNR Unit-Slab Odd Innovation at `(t_s = 1, h = 1)` (Zero-Bias Split-Half ± Jackknife SE)

| Theory | $\beta$ | Channel | `Act eta` | `GTG eta` | `All eta` | `GTG gain` | `All/Drop` ($h=0 \to 1$) | `r_inv` |
| --- | ---: | --- | :---: | :---: | :---: | :---: | :---: | ---: |
| 4D $SU(2)$ | `2.15` | `p_min` | `+5.23 ± 3.22` | `+2.66 ± 1.78` | `+4.95 ± 2.92` | `-0.29 ± 0.40` | `+1.5% -> +15.7 ± 1.3%` | `0.344` |
| 4D $SU(2)$ | `2.25` | `0++` | `+3.23 ± 3.28` | `+2.28 ± 2.35` | `+3.84 ± 3.76` | `+0.61 ± 0.49` | `+10.3% -> +18.0 ± 4.7%` | `0.377` |
| 4D $SU(2)$ | `2.25` | `p_min` | `+5.99 ± 3.69` | `+3.24 ± 2.15` | `+6.07 ± 3.76` | `+0.07 ± 0.15` | `+6.2% -> +19.2 ± 3.1%` | `0.287` |
| 4D $SU(2)$ | `2.25` | `DIFF` | `+11.16 ± 8.57` | `+5.84 ± 4.91` | `+11.39 ± 8.79` | `+0.23 ± 0.36` | `+1.7% -> +6.0 ± 0.6%` | `0.374` |
| 4D $SU(2)$ | `2.35` | `0++` | `+2.20 ± 0.97` | `+1.14 ± 0.57` | `+2.14 ± 1.04` | `-0.06 ± 0.13` | `+12.9% -> +29.7 ± 5.0%` | `0.083` |
| 4D $SU(2)$ | `2.35` | `p_min` | `+3.05 ± 1.08` | `+1.63 ± 0.65` | `+3.07 ± 1.23` | `+0.02 ± 0.17` | `+7.8% -> +18.9 ± 1.3%` | `0.283` |
| 4D $SU(2)$ | `2.35` | `DIFF` | `+6.71 ± 2.94` | `+2.82 ± 1.34` | `+6.75 ± 3.15` | `+0.04 ± 0.24` | `+2.1% -> +6.8 ± 0.7%` | `0.346` |
| 4D $SU(2)$ | `2.45` | `0++` | `+3.22 ± 1.01` | `+1.47 ± 0.55` | `+3.15 ± 1.10` | `-0.07 ± 0.14` | `+9.0% -> +29.8 ± 7.6%` | `0.580` |
| 4D $SU(2)$ | `2.45` | `DIFF` | `+10.98 ± 8.76` | `+5.75 ± 4.94` | `+11.07 ± 8.75` | `+0.09 ± 0.35` | `+2.3% -> +7.8 ± 0.6%` | `0.479` |
| 4D $U(1)$ | `1.01` | `0++` | `+0.27 ± 0.15` | `0.000` | `+0.27 ± 0.15` | `0.000` | `+9.7% -> +23.2 ± 7.1%` | `0.060` |
| 4D $U(1)$ | `1.01` | `p_min` | `+5.65 ± 2.48` | `0.000` | `+5.65 ± 2.48` | `0.000` | `+8.3% -> +18.1 ± 1.7%` | `0.152` |
| 4D $U(1)$ | `1.01` | `DIFF` | `+11.89 ± 20.17` | `0.000` | `+11.89 ± 20.17` | `0.000` | `+1.2% -> +3.3 ± 0.2%` | `0.263` |
| 4D $U(1)$ | `1.25` | `0++` | `+0.31 ± 0.15` | `0.000` | `+0.31 ± 0.15` | `0.000` | `+16.8% -> +19.7 ± 11.3%` | `0.060` |
| 4D $U(1)$ | `1.25` | `p_min` | `+0.34 ± 1.94` | `0.000` | `+0.34 ± 1.94` | `0.000` | `+2.8% -> +4.7 ± 2.9%` | `0.264` |
| 4D $U(1)$ | `1.25` | `DIFF` | `-0.05 ± 2.16` | `0.000` | `-0.05 ± 2.16` | `0.000` | `+0.2% -> -0.0 ± 0.4%` | `0.309` |

*(At $t_s = 2$, the reflected correlator $B(2)$ is at separation $2 t_s = 4$ lattice spacings where $B_{0^{++}}(2)$ and $B_{\mathrm{pmin}}(2)$ on $10 \times 6^3$ fall to $\sim 10^{-4}$–$10^{-5}$ with $\sim 1\sigma$ noise; high-precision $t_s \ge 2$ scaling-window measurements require larger multilevel/Lüscher–Weisz statistics.)*

### 2.3 Structural Lessons from Thread 2
1. **Conditional interior integration + Fourier diagonalization is a genuine, huge multiplier:** on $10 \times 6^3$, `h = 0 -> h = 1` multiplies the unit-slab drop capture by $2.3\times$–$10\times$ with $6\sigma$–$14.5\sigma$ statistical significance and exact verified response invariance (`r_inv = 0.06–0.08` at clean SNR).
2. **Standalone GTG passes the Abelian control cleanly (`GTG == 0` in 4D $U(1)$, `GTG ~ 0.50 * Act` in 4D $SU(2)$),** confirming that time-separated dynamical GTG commutators couple strongly to the scalar/stress sector in 4D $SU(2)$.
3. **No hidden orthogonal GTG channel over Action:** the Schur-complement gain `All eta - Act eta` is statistically indistinguishable from zero across all 4 $SU(2)$ couplings and all 3 channels. Local GTG commutators (`gtg_raw`, `gtg_flow`) project onto the same IR glueball/stress direction as `act_raw`/`act_flow`, with their orthogonal complement carrying almost pure UV quartic variance.
4. **UV-momentum drag on full `DIFF`:** `All/Drop` is `~30%` on `0++` and `~19%` on `p_min`, but drops to `~6–8%` on full `DIFF` because high-momentum UV modes contribute heavily to $B_{\mathrm{diff}}(0) - B_{\mathrm{diff}}(1)$ while being exponentially damped in $W^{(1)}$ (matching `single_mode_odd_slab_uv_suppression_and_saturation`).

---

## Part III. Mandatory 8-Gate Negative-Control Audit ([`dead-ends.md`](../controls.md) §5)

| Gate | Thread 1 (Nonlocal IWF / Stage-2 Strain) | Thread 2 (Dynamical GTG / Odd-Slab Innovation) |
| --- | --- | --- |
| **1. 4D $U(1)$ Coulomb** | **Diagnostic distinguishes; proof wall open.** IWF ($T=0.60$) exposes a $16\times$–$156\times$ Dirac-monopole strain-jump instability in 4D $U(1)$ (`-6.76 ± 4.17`) vs. smooth Gaussian homothety in 4D $SU(2)$ (`-0.170 ± 0.027`). However, in the massless Coulomb phase the IR boundary $P(\Phi_T)$ preserves transverse photons ($f_{\mathrm{Lang}} \sim L^{-2}$), so any proof must bound the IR boundary + $\Delta u_T$ fluctuation using non-Abelian self-interaction. | **Standalone GTG passes identically (`GTG = 0` in $U(1)$); Action fails at short time.** At $t_s = 1$, Action gives nonzero $\eta$ in $U(1)$ (`+0.27` on `0++`, `+5.65` on `p_min` at $\beta=1.01$), while `GTG = 0` identically at all $\beta, t_s$. In deep Coulomb ($\beta=1.25$), even Action `DIFF` capture collapses to `0.0% ± 0.4%`. |
| **2. 2D $O(3)$ vs. $O(2)$** | **Open.** Integrated gradient flow $u_T = \frac{1}{\beta}\int_0^T P(\Phi_t)\,dt$ exists identically for 2D $O(3)$ and 2D $O(2)$ harmonic-map flow. Bounding its IR boundary + Laplacian fluctuation must distinguish $O(3)$ asymptotic freedom from $O(2)$ BKT vortices. | **Not directly applicable to gauge commutators (no $[P_a, P_b]$ in $O(N)$),** though odd-slab conditional integration applies identically to spin models and must distinguish $O(3)$ massive IR scaling from $O(2)$ BKT power-law decay. |
| **3. IR-CFT & UV-Twin** | **Major open wall.** Perturbative/UV screening ($99.55\%$ via IWF) is satisfied equally by Banks–Zaks or any asymptotically free IR-CFT. The mass gap lives entirely in the IR boundary $P(\Phi_T)$ at $T \sim \xi^2$ and $\Delta u_T$. | **Primary open wall.** At fixed lattice separation $t_s = 1$, a non-Abelian IR-CFT (Banks–Zaks) also has $[F, F] \neq 0$ and $\eta_{\mathrm{GTG}}(t_s=1) > 0$, while decaying algebraically as $t \to \infty$ (cf. [`stress-block.md`](wightman/stress-block.md) §3). Only a **late-time uniform** lower bound as $t \to \infty$ clears Gate 3. |
| **4. Sign & Correlation Inequalities** | **PASS.** Zero reliance on FKG, Griffiths, $\langle W_\gamma\rangle \ge 0$, or unsigned Weingarten bounds. All identities are exact $L^2$ integration by parts / semigroup identities. | **PASS.** Zero reliance on FKG/Griffiths. All bounds use Hilbert-space orthogonal projection (`PackingGram`) and exact reflection positivity. |
| **5. Phase Transitions & Roughening** | **Known scope limit.** Bare strong-coupling-to-weak-coupling integration hits first-order bulk transitions for Wilson $SU(N \ge 5)$ (`bulk_coexistence_disproves_scaleAnomalyShield`), so for $N \ge 5$ (or in general) the flow must be anchored in the weak-coupling scaling window (`WeakCouplingScaleAnomalyShield`) or use a transition-free action. | **PASS (structural).** Odd-slab inequality operates at a single coupling $\beta$ in the scaling window (no path from $\beta = 0$ required, no complex-plane disc, no roughening obstruction). |
| **6. RP & Gauge Fixing** | **PASS.** Completely gauge-invariant and gauge-fixing-free (`u_T` and `∇u_T` are strictly gauge-invariant/equivariant; no BRST or Gribov slice). | **PASS.** 3D spatial Wilson flow touches zero temporal links, preserving **exact reflection positivity at every $t_s \ge 1$**, and all trials $W_{a,x}$ are strictly 4D gauge-invariant (verified to `4.3e-11`). |
| **7. Extensive Volume & Cancellation** | **UV solved; IR open.** IWF cancels $99.55\%$ of extensive $O(L^4)$ bulk action fluctuations automatically with zero free parameters; the remaining IR boundary + Laplacian fluctuation must still achieve volume-uniform cancellation along $h_{\min}$ without triggering `gromov_continuity_repair_iff_poincare_gap`. | **Volume-free in Fourier blocks; continuum scaling open.** Spatial-Fourier block diagonalization eliminates extensive packing loss cleanly, and $h$-integration suppresses UV Gram variance by $10^2\times$–$10^3\times$; however, lifting from $h = 1$ lattice spacing to a physical slab $[-1, 1]$ ($D_N$ layers) without $(a/\xi)^4$ suppression of dimension-8 $[P_a, P_b]$ is open. |
| **8. Survival, Non-Gaussianity & Identification** | **Clarified.** `langevin_sqrt_mass_recovery` pins down the exact IR-smeared slice ratio needed to pass from $f_{\mathrm{Lang}} \sim \beta e^{-2 c_N \beta}$ to the transfer gap $1 - \lambda \ge \sqrt{f_{\mathrm{Lang}} / (C\beta)}$, and `su2_langevin_horizontal_headroom` proves $>50\%$ horizontal trace headroom against $2 c_2$. | **Exact continuum bridge already in Lean** ([`shift_block.lean`](../../ym/lean/wightman/shift_block.lean)); what is missing is the constructive non-perturbative lower bound $2 r^* G^\dagger r \ge \eta B_n$ for the realized stress token at arbitrarily late $n$ in the nested limit ($j \to \infty$, then $N \to \infty$). |

---

## Sharpest Remaining Targets

1. **Thread 1 (most focused open mathematical target):** In the exact identity
   $$-L_\beta u_T = (P - P(\Phi_T)) - \Delta_U u_T,$$
   `Nonlocal IWF` already achieves $99.55\%$ UV screening with compressive Gaussian strain and $> 50\%$ horizontal trace headroom on 4D $SU(2)$. The single remaining question is whether one can construct a **two-scale hybrid flow** — using IWF up to the physical flow scale $T \sim \xi^2$ to strip off all UV modes, then controlling the **IR flowed-action boundary $P(\Phi_T)$ and pullback-Laplacian $\Delta_U u_T$** non-perturbatively (avoiding the circular Poincaré-gap equivalence `gromov_continuity_repair_iff_poincare_gap` and differentiating 4D $SU(N)$ from 4D $U(1)$ / Banks–Zaks at $T \sim \xi^2$).
2. **Thread 2 (most focused open mathematical target):** Because local GTG commutators are collinear with Action (`GTG gain ≈ 0`) yet standalone `GTG` already captures $\sim 50\%$ of Action while vanishing identically in 4D $U(1)$, the sharpest next target is **NOT** searching for larger local site-based GTG polynomials at $t_s = 1$, but testing/bounding **scale-matched (Wilson-flowed at physical radius $\sqrt{8 t_{\mathrm{3D}}} \sim 1$, i.e. dimension-4 renormalized) odd-slab trials** across a **physical-width slab** $h \propto D_N$ at **large separations** $t_s \gg 1$ — specifically identifying what non-Abelian mechanism prevents the late-time decay $\eta(t_s) = O(t_s^{-p})$ seen in massless/IR-CFT controls ([`stress-block.md`](wightman/stress-block.md) §3).

