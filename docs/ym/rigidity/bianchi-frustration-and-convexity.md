# Closed-Surface Non-Abelian Bianchi Frustration and the Vacuum-Convexity Deficit Ceiling

This companion note develops **Attack 1** (exact closed-surface non-Abelian Bianchi frustration across all $SU(N)$, $N \ge 2$) and **Attack 2** (exact Kogut–Susskind Hamiltonian vacuum-convexity laboratory, singlet quadratic-bending dichotomy, moving-frame convexity jump, two-well tunneling-neck blowup, and continuum bridge) within the [4D $SU(N)$ quantum rigidity and flexibility framework](../quantum-rigidity.md).

All new structural theorems are formally verified in Lean 4 in [bianchi_frustration.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/bianchi_frustration.lean) (Module 16, **13 audited roots**) and [vacuum_convexity_ceiling.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_convexity_ceiling.lean) (Module 17, **10 audited roots**), bringing the suite to **218 audited theorem roots across 17 modules** (`./verify.sh quantum-rigidity`, standard axioms only, accepted by all four independent kernels). All exact symbolic derivations and continuous-angle/spin-network numerical experiments are reproducible via [bianchi_frustration_probe.py](../../../ym/experiments/bianchi_frustration_probe.py) ([bianchi-frustration.txt](../../../ym/data/bianchi-frustration.txt)) and [vacuum_convexity_lab.py](../../../ym/experiments/vacuum_convexity_lab.py) ([vacuum-convexity-lab.txt](../../../ym/data/vacuum-convexity-lab.txt)).

---

## 1. The Structural Question: Why Vacuum Arbitrage Hits a Collective Ceiling

In [su-n-geometry.md](su-n-geometry.md) (Module 3, [vacuum_rearrangement_su_n.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_rearrangement_su_n.lean)), we solved the exact two-plaquette variational problem on an **open tree** of two plaquettes sharing one edge (7 links) and discovered why the non-Abelian vacuum is so extraordinarily good at absorbing curvature locally:
- At fixed single-plaquette holonomy traces, reorganizing **pure relative color orientations** captures
  $$r_{\mathrm{tree}}^{\mathbb{C}}(SU(2)) = \frac{39}{40} = 97.50\%, \qquad r_{\mathrm{tree}}^{\mathbb{C}}(SU(3)) = \frac{43197}{43600} \approx 99.08\%, \qquad r_{\mathrm{tree}}^{\mathbb{C}}(SU(4)) = \frac{61061}{61364} \approx 99.51\%,$$
  approaching **$100\%$** as $N \to \infty$, while Abelian $U(1)$ has $0\%$ orientation fiber.

That local result immediately raises two sharp questions directly within our own framework:
1. **Attack 1 (Bianchi Frustration):** On an open tree, neighboring plaquettes can rotate their relative color frames freely without closing any 2-sphere. What happens to the vacuum's $97.5\%\text{–}100\%$ orientation arbitrage the moment you close **a single non-Abelian Bianchi surface** ($U_1 U_2 U_3 = I_N$)?
2. **Attack 2 (Vacuum-Convexity Deficit Ceiling):** In the Bakry–Émery–Bochner identity
   $$\Delta = \frac{\mathcal{B}}{M_1} + \frac{C_A}{4}\kappa - \kappa V_{\mathrm{conv}}, \qquad V_{\mathrm{conv}} := \frac{2\,\mathbb{E}[\nabla^2 \ell(\nabla f, \nabla f)]}{M_1} = -\frac{\mathcal{V}}{\kappa M_1},$$
   the vacuum's global average Hessian trace is strictly confining ($\mathbb{E}[\Delta\ell] = -2\,\mathbb{E}[|\nabla\ell|^2] < 0$), yet as $\kappa \to \infty$ every finite-mass continuum mode ($\Delta < \frac{C_A}{4}\kappa$) is **forced into the anti-confining / convex ($\nabla^2\ell > 0$) cone** ($V_{\mathrm{conv}} > 0$). How does this sign inversion operate across $U(1)$, single-well $SU(2)$, closed Bianchi $SU(2)$, and two-well $\cos^2\theta$ controls, and how does a uniform ceiling on $V_{\mathrm{conv}}$ certify `Final.AtMass`?

---

## 2. Attack 1: Exact Closed-Surface Non-Abelian Bianchi Frustration

### 2.1 Minimal Closed 3-Face $SU(N)$ Bianchi Sphere

Take three links $e_1, e_2, e_3 \in SU(N)$ connecting two vertices, forming three minimal 2-link faces:
$$U_1 = e_1 e_2^\dagger, \qquad U_2 = e_2 e_3^\dagger, \qquad U_3 = e_3 e_1^\dagger.$$
Every pair of faces shares an edge, and the three face holonomies obey the exact **non-Abelian Bianchi identity**
$$U_1 U_2 U_3 = I_N.$$
Let $w_a := \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_a)$ and $y_a := \frac{1}{N}\operatorname{Im}\operatorname{Tr}(U_a)$ ($a = 1,2,3$). Under the 3-link Kogut–Susskind Haar Laplacian $T_3 = -\frac{1}{2}\sum_{k=1}^3 \Delta_{e_k}$, the cross-plaquette vacuum-energy saving functional at order $b^2$ closes **identically** on the 4-dimensional symmetric subspace
$$\mathcal{V}_{\mathrm{Bianchi}} = \operatorname{span}(S_1,\; O_8,\; P_r,\; P_i),$$
where:
- $S_1 = w_1 + w_2 + w_3$ (sum of single-face real traces),
- $O_8 = \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_1 U_2^\dagger + U_2 U_3^\dagger + U_3 U_1^\dagger)$ (the **figure-eight relative color-orientation loop**),
- $P_r = w_1 w_2 + w_2 w_3 + w_3 w_1$ (real single-face trace pairs),
- $P_i = y_1 y_2 + y_2 y_3 + y_3 y_1$ (imaginary single-face trace pairs).

### 2.2 Exact $SU(2)$ Quaternion Collapse ($39/40 \to 0\%$)

**Theorem 2.1 (`su2_bianchi_figure8_collapse`, `su2_bianchi_total_collapse`).**
*For ANY three unit quaternions $U_1, U_2, U_3 \in SU(2)$ satisfying $U_1 U_2 U_3 = 1$,*
$$w(U_1 U_2^{-1}) = 2\,w(U_1)w(U_2) - w(U_3), \qquad O_8 = 2 P_r - S_1.$$
*Consequently, on the closed 3-face $SU(2)$ Bianchi sphere:*
1. *The 4D subspace collapses to $\operatorname{span}(S_1, P_r)$ with positive-definite energy matrix $M_{SU(2)} = \begin{pmatrix} 9/8 & 9/32 \\ 9/32 & 9/16 \end{pmatrix}$;*
2. *The unconstrained cross-plaquette saving is strictly positive, $B_{\mathrm{free}}(SU(2)) = \frac{1}{63} > 0$, uniquely attained at $u^* = (\frac{8}{63}, -\frac{4}{63})$;*
3. *The single-face-orthogonal orientation subspace $\{u : u \perp_G S_1,\; u \perp_G P_r\}$ collapses to $\{0\}$, giving **$B_{\mathrm{orient}}(SU(2)) = 0$ and $r_{\mathrm{Bianchi}}(SU(2)) = 0\%$**—a total collapse from the open tree's $39/40 = 97.5\%$!*

### 2.3 Exact $SU(N)$ Bianchi Variational Law ($N \ge 4$) and Two-Thirds Large-$N$ Destruction

For all $N \ge 4$ (including our 4D benchmark $SU(4)$), all four basis functions $(S_1, O_8, P_r, P_i)$ are linearly independent, and the exact Haar Gram matrix `gramBianchi N`, 3-link Laplacian `lapBianchi N`, and symmetric energy matrix `energyBianchi N = gramBianchi N * lapBianchi N` have explicit 4-pivot $L D L^\top$ factorizations (`gramBianchi_pos_def`, `energyBianchi_symm`, `energyBianchi_quad_ldl`, `energyBianchi_pos_def`).

**Theorem 2.2 (Bianchi Source Leakage — `sourceBianchi_leakage`).**
*Unlike the open 2-plaquette tree—where the second-order source $j_{\mathrm{tree}}(N)$ is strictly $G$-orthogonal to all single-face traces—non-Abelian Bianchi closure leaks the cross-plaquette variance source directly onto the single-face trace sum $S_1$:*
$$\langle j_{\mathrm{Bianchi}}(N), S_1 \rangle_G = \frac{3}{4 N^3 (N^2 - 1)} > 0, \qquad \langle j_{\mathrm{Bianchi}}(N), P_r \rangle_G = \langle j_{\mathrm{Bianchi}}(N), P_i \rangle_G = 0.$$

**Theorem 2.3 (Exact Bianchi Ratios, Universal Frustration Ceiling, and $2/3$ Large-$N$ Destruction — `bianchi_exact_optima`, `bianchi_ratio_formulas`, `bianchi_frustration_ceiling`, `bianchi_ratio_tendsto_one_third`).**
*For every $N \ge 4$, the exact constrained cross-plaquette savings and fixed-trace orientation ratios are:*
$$r_{\mathrm{Bianchi}}^{\mathbb{C}}(N) = \frac{(4N^2 - 9)(2N^2 - 1)}{8(N^2 - 2)(3N^2 - 5)}, \qquad r_{\mathrm{Bianchi}}^{\mathbb{R}}(N) = \frac{(4N^2 - 9)(2N^2 - 1)(4N^4 - N^2 - 4)}{4(3N^2 - 5)(8N^6 - 27N^4 + 26N^2 - 9)},$$
*with exact $SU(4)$ fractions*
$$r_{\mathrm{Bianchi}}^{\mathbb{C}}(4) = \frac{1705}{4816} \approx 35.40\%, \qquad r_{\mathrm{Bianchi}}^{\mathbb{R}}(4) = \frac{427955}{1129309} \approx 37.90\%.$$
*Moreover, for **every** $N \ge 4$,*
$$\frac{1}{3} < r_{\mathrm{Bianchi}}^{\mathbb{C}}(N) < r_{\mathrm{Bianchi}}^{\mathbb{R}}(N) < \frac{2}{5} < \frac{39}{40} \le r_{\mathrm{tree}}^{\mathbb{C}}(N) < 1,$$
*and in the planar large-$N$ limit,*
$$\lim_{N \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{C}}(N) = \lim_{N \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{R}}(N) = \frac{1}{3} \qquad \text{vs.} \qquad \lim_{N \to \infty} r_{\mathrm{tree}}^{\mathbb{C}}(N) = 1.$$
*Closing a single non-Abelian Bianchi surface permanently destroys **at least $60\%$**, and **exactly $2/3 = 66.67\%$** at $N = \infty$, of the vacuum's pure color-orientation arbitrage.*

### 2.4 Exact Physical QCD $SU(3)$ Baryon-Shifted Ratio

On physical QCD $SU(3)$, the determinant constraint $\det(U) = 1$ makes cubic Haar integrals $\mathbb{E}[U^{\otimes 3}] \neq 0$ nonzero! Cross-checking our symbolic computation against 250k-sample Haar Monte Carlo immediately revealed a clean rank-1 shift in $G_{\mathrm{Bianchi}}(3)$:

**Theorem 2.4 (`su3_baryon_eigenvector_and_pos_def`, `su3_bianchi_exact_ratios`).**
*On $SU(3)$, the exact Haar Gram matrix is $G_{SU(3)} = G_{\mathrm{Bianchi}}(3) + \frac{1}{324}\,v_b v_b^\top$, where the baryon mode $v_b = (0, -6, 1, 1)^\top$ is an **exact left eigenvector** of $T_{\mathrm{Bianchi}}(3)$ with eigenvalue $4$ ($v_b^\top T_{\mathrm{Bianchi}}(3) = 4 v_b^\top$). Hence $M_{SU(3)} = G_{SU(3)} T_{\mathrm{Bianchi}}(3)$ remains symmetric positive definite (exact $L D L^\top$ pivots $\frac{4}{9}, \frac{4}{3}, \frac{44}{729}, \frac{17}{297}$), and the exact physical $SU(3)$ Bianchi ratios are:*
$$r_{\mathrm{Bianchi}}^{\mathbb{C}}(SU(3)) = \frac{1377}{3614} \approx 38.10\%, \qquad r_{\mathrm{Bianchi}}^{\mathbb{R}}(SU(3)) = \frac{46767}{88126} \approx 53.07\%,$$
*destroying **$60.97\%$** of the open tree's $43197/43600 \approx 99.08\%$ orientation arbitrage.*

### 2.5 Master Comparison Table: Open 2-Plaquette Tree vs. Closed 3-Face Bianchi Sphere

| Group | Open 2-Plaquette Tree $r_{\mathrm{tree}}^{\mathbb{C}}$ | Closed 3-Face $r_{\mathrm{Bianchi}}^{\mathbb{R}}$ | Closed 3-Face $r_{\mathrm{Bianchi}}^{\mathbb{C}}$ | Orientation Arbitrage Destroyed |
|---|---:|---:|---:|---:|
| $U(1)$ | $0.00\%$ | $0.00\%$ | $0.00\%$ | *(no orientation fiber)* |
| $SU(2)$ | $39/40 = 97.50\%$ | **$0.00\%$** | **$0.00\%$** | **$-97.50\%$ ($100\%$ of fiber)** |
| $SU(3)$ | $43197/43600 = 99.08\%$ | $46767/88126 = 53.07\%$ | **$1377/3614 = 38.10\%$** | **$-60.97\%$** |
| $SU(4)$ | $61061/61364 = 99.51\%$ | $427955/1129309 = 37.90\%$ | **$1705/4816 = 35.40\%$** | **$-64.10\%$** |
| $SU(5)$ | $99.69\%$ | $36.18\%$ | $34.62\%$ | $-65.07\%$ |
| $SU(10)$ | $99.92\%$ | $34.02\%$ | $33.64\%$ | $-66.28\%$ |
| $SU(\infty)$ | $100.00\%$ | **$33.33\%$ ($1/3$)** | **$33.33\%$ ($1/3$)** | **$-66.67\%$ (exact $2/3$)** |

---

## 3. Attack 2: Vacuum-Convexity Deficit Ceiling, Singlet Bending & Hamiltonian Lab

### 3.1 Exact Global Concavity vs. Sign-Inversion Forcing

On any finite lattice of compact Lie-group links (`Core (LieAxis Link d) A`), write $\ell = \log \psi$ for the vacuum log-wavefunction ($d\rho = \psi^2\,dU$). Integration by parts (`lieFrame_global_concavity`, `lieFrame_global_concavity_strict`) gives the **global concavity law**:
$$\mathbb{E}[\Delta \ell] = -2\,\mathbb{E}[|\nabla \ell|^2] \le 0 \qquad (< 0 \text{ for every nonconstant vacuum}).$$
Yet the Bakry–Émery–Bochner balance rewrites the Rayleigh energy ratio $\Delta = \frac{\mathbb{E}[(Hf)^2]}{\kappa M_1}$ (`bochner_convexity_deficit_identity`, `bochner_convexity_ceiling_iff`) in terms of the **harvested vacuum convexity** $V_{\mathrm{conv}} := \frac{2\,\mathbb{E}[\nabla^2\ell(\nabla f, \nabla f)]}{M_1} = -\frac{\mathcal{V}}{\kappa M_1}$:
$$\Delta \ge \delta \quad \Longleftrightarrow \quad V_{\mathrm{conv}} \le \frac{C_A}{4} + \frac{\mathcal{B}}{\kappa M_1} - \frac{\delta}{\kappa}.$$

**Theorem 3.1 (Sign-Inversion Forcing Theorem — `sub_ricci_forces_positive_convexity`).**
*For every non-Abelian excitation ($\mathcal{B} \ge 0$, $C_A > 0$) whose energy lies below the link Ricci scale $\Delta < \frac{C_A}{4}\kappa$ (which holds for **every** finite-mass continuum mode once $\kappa_n > 4\Delta/C_A$), the harvested vacuum convexity is unconditionally strictly positive:*
$$0 < \frac{C_A}{4} - \frac{\Delta}{\kappa} \le \frac{C_A}{4} + \frac{\mathcal{B}}{\kappa M_1} - \frac{\Delta}{\kappa} = V_{\mathrm{conv}}.$$
*Consequently, **no globally log-concave ($\nabla^2\ell \le 0$) vacuum can ever host a finite-mass continuum excitation in 4D $SU(N)$ Yang–Mills.** Standard Bakry–Émery log-concavity (`∇²ℓ ≤ -m I`) is the wrong sign for continuum Yang–Mills; the true mass-gap inequality is an **upper ceiling on how much positive (anti-confining) convexity** the vacuum can supply in the directions of $\nabla f$.*

### 3.2 Exact Kogut–Susskind Hamiltonian Laboratory (`vacuum_convexity_lab.py`)

We built an exact 286-mode ($\deg_{\max} = 10$) continuous-angle polynomial Kogut–Susskind diagonalizer in [vacuum_convexity_lab.py](../../../ym/experiments/vacuum_convexity_lab.py) ([vacuum-convexity-lab.txt](../../../ym/data/vacuum-convexity-lab.txt)), independently cross-checked against exact squared-$6j$ spin-network eigenvalues (`0.00e+00` error on `K7`, `8.88e-16` on `K3`), using the coordinate-free carré-du-champ Hessian formula
$$\nabla^2\ell(\nabla f, \nabla f) = \Gamma(f, \Gamma(f, \ell)) - \tfrac{1}{2}\Gamma(\ell, \Gamma(f, f)).$$

| System ($b = 8.0$, exact $\deg_{\max}=10$) | $\Delta$ | $\mathcal{B}/M_1$ | $R/M_1$ | $V_{\mathrm{conv}}$ | $\mathbb{E}[\Delta\ell]$ | `r_fib(f1)` | `|df_gam|^2` |
|---|---:|---:|---:|---:|---:|---:|---:|
| $SU(2)$ Open 7-Link Tree | $6.1240$ | $4.0085$ | $0.50$ | $-1.6155$ | $-6.6404$ | $23.22\%$ | $21.53\%$ |
| $SU(2)$ Open 2-Face (`K3` kinetic) | $3.6378$ | $1.7950$ | $0.50$ | $-1.3428$ | $-5.7928$ | **$62.45\%$** *(rising)* | **$57.04\%$** |
| **$SU(2)$ Bianchi 3-Face 1-Well (`K3`)** | **$6.1523$** | **$3.0276$** | **$0.50$** | **$-2.6248$** | **$-7.9576$** | **$17.39\%$** *(falling)* | **$15.92\%$** |
| $SU(2)$ Bianchi 3-Face 2-Well ($\cos^2\theta$) | $0.0221$ | $8.8952$ | $0.50$ | **$+9.3730$** | $-9.6968$ | $0.19\%$ | $9.82\%$ |
| $U(1)$ Bianchi 3-Face 1-Well (flat) | $6.3900$ | **$0.0109$** | $0.00$ | $-6.3791$ | $-1.5560$ | $0.00\%$ | $0.00\%$ |

This laboratory uncovers **three sharp structural phenomena**, each now proved analytically in [vacuum_convexity_ceiling.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_convexity_ceiling.lean):

1. **Bianchi suppression of orientation-fiber excitations:** Holding the kinetic operator `K3` fixed and simply closing the 3rd Bianchi face at $b = 8$ slashes the first excited state's orientation-fiber variance fraction `r_fib(f1)` from **$62.45\%$ (and rising with $b$)** down to **$17.39\%$ (and falling with $b$)**, slashes its relative-angle gradient fraction `|df_gam|^2` from **$57.04\%$ to $15.92\%$**, nearly doubles the confining vacuum curvature ($-V_{\mathrm{conv}}$: $1.3428 \to 2.6248$), and lifts the spectral gap by **$+69\%$** ($3.6378 \to 6.1523$).
2. **Abelian linear vs. non-Abelian singlet quadratic-bending dichotomy (`abelian_linear_vs_nonabelian_singlet_bending`):** At $b = 8$, $U(1)$ has $\mathcal{B}/M_1 = 0.0109 \to 0$ (**278× smaller** than $SU(2)$'s $3.0276 \approx \frac{1}{2}\Delta$!). The analytic reason is gauge invariance: on $U(1)$, $\sin\theta \approx \theta$ is a gauge-invariant **linear** mode with zero Hessian bending ($\mathcal{B} = 0$, $100\%$ Gaussian curvature); on $SU(N)$, adjoint invariance forbids linear vector modes and forces the lowest excitation to be a **quadratic gauge singlet** $f(x) = |x|^2 - \frac{d}{2\omega}$, which pays an irreducible Hessian bending equal to **exactly $\frac{1}{2}\Delta = 2\omega$** in every dimension $d \ge 1$.
3. **Two-well tunneling-neck blowup (`twowell_neck_convexity_blowup`):** On the 2-well $\cos^2\theta$ control (Astra's counterexample), the spectral gap collapses ($\Delta = 0.0221$ at $b = 8$) **not** via orientation arbitrage (`r_fib(f1)` drops to $0.19\%$), but by harvesting massive anti-confining convexity $V_{\mathrm{conv}} = +9.3730$ from the tunneling neck separating the two degenerate wells. Analytically, on the canonical neck profile $\psi_\gamma(x) = \cosh(\gamma x)$, $\ell_\gamma''(0) = \gamma^2 \to +\infty$ while $\psi_\gamma(0)/\psi_\gamma(1) \le 2 e^{-\gamma} \to 0$, cleanly separating 2-well barrier collapse from single-well fundamental Wilson dynamics (`suN_fundamental_unique_center_well`).

### 3.3 Moving-Frame Convexity Jump & Continuum Bridge into `Final.AtMass`

Two additional theorems in [vacuum_convexity_ceiling.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_convexity_ceiling.lean) close the loop between local geometry and the continuum mass-gap target:

- **Theorem 3.2 (Moving-Frame Convexity Jump — `moving_frame_convexity_jump`):** Combining `YMMassGap.Turning.LinkBudget` ([turning/link.lean](../../../ym/lean/ym_mass_gap/turning/link.lean)) with $V_{\mathrm{conv}}$ shows that whenever an excitation attempts to parallel-transport smoothly across fluctuating $SU(2)$ links ($d \le \frac{1}{100(1+A)}$), its required harvested vacuum convexity **jumps strictly above $\frac{3}{2} - \frac{\Delta}{\kappa}$** (**3×** the bare $SU(2)$ Ricci floor $\frac{1}{2}$), and to **$\ge 3 - \frac{\Delta}{\kappa}$** (**6×**) at exact parallel transport ($d = 0$).
- **Theorem 3.3 (Vacuum-Convexity Ceiling Continuum Bridge — `convexity_ceiling_implies_survives_and_reciprocal`, `convexity_ceiling_to_final_atMass`):** On any continuum theory `Q : ContinuumTarget.Theory Ref` and total general-$C_A$ probe family `F`, if every nonzero centered probe satisfies the uniform vacuum-convexity ceiling
  $$V_{\mathrm{conv}}(n, t) = -\frac{V_n(t)}{\kappa_n M_n(t)} \le \frac{C_A}{4} + \frac{B_n(t)}{\kappa_n M_n(t)} - \frac{\delta}{\kappa_n}$$
  frequently as $t \to \infty$ and $n \to \infty$, then `E.Survives δ` holds, the reciprocal flexibility integral obeys $\int_T^u \Phi(t)\,dt \le \frac{1}{\delta} - \frac{1}{M(T)}$, and **`YMMassGap.Final.AtMass Q m` holds with $m \ge \delta > 0$**.

---

## 4. Honest Boundaries

We draw two crisp lines between what is unconditionally proved here and what remains open:
1. **Finite small-graph UV regime vs. large-volume continuum IR regime:** In Section 3.2, every finite small-graph single-well model has $V_{\mathrm{conv}} < 0$ at large $b$ (at fixed $\kappa = 1$) because on a tiny fixed graph every excitation is a UV harmonic oscillator with $\Delta(b) \sim \sqrt{b} \gg \frac{C_A}{4}$. On a large 3D/4D lattice approaching the continuum limit ($\kappa_n \to \infty$ at fixed physical mass $\Delta$), the inequality reverses ($\Delta_{\mathrm{lat}} < \frac{C_A}{4}$) and Theorem 3.1 unconditionally forces $V_{\mathrm{conv}} > 0$.
2. **From one closed Bianchi sphere to an arbitrary 3D/4D lattice:** Module 16 proves exact closed-surface Bianchi frustration (slashing orientation arbitrage from $97.5\%\text{–}100\%$ down to $0\%$ for $SU(2)$, $38.1\%$ for $SU(3)$, $35.4\%$ for $SU(4)$, and $1/3$ at $N = \infty$) on a single minimal closed 3-face sphere at order $b^2$, and Module 17 proves the exact convexity-ceiling bridge to `Final.AtMass`. Proving a volume-uniform, weak-coupling ($\beta \to \infty$) vacuum-convexity ceiling across a full 3D/4D lattice of interlocking Bianchi cubes—and wiring it to a constructed 4D continuum Yang–Mills `Theory`—remains the central open dynamical challenge.
