# Unified Quantum Rigidity & Flexibility Framework: Weighted Korn–Bochner, UV-Screened Quantum Transport, and Corridor Screening

**Module 20** · [Lean formalization](../../../ym/lean/ym_mass_gap/quantum_rigidity/unified_flow_rigidity.lean) · [Numerical probe](../../../ym/experiments/unified_flow_rigidity_probe.py) · [Archived data](../../../ym/data/unified-flow-rigidity.txt) · [Master index](../quantum-rigidity.md) · [Coupling-flow compensation](../compensation.md) · [Corridor response](../../../ym/lean/ym_mass_gap/strip_response/endpoint.lean)

---

## 1. The One-Step-Further Unification

Across the repository, three seemingly separate mechanisms were actually measuring the **same** infinitesimal vacuum deformation $v$ through three different lenses:

1. **Front 1 (Bochner vacuum balance, [vacuum.md](../vacuum.md) & [vacuum-convexity-ceiling](bianchi-frustration-and-convexity.md))**: strain of the **heat flow** $v_{\mathrm{heat}} = -2\nabla\ell$ (`1 part in g² ξ` conditioning).
2. **Front 2 (Coupling-flow surviving fraction, [compensation.md](../compensation.md) §1–8 & [coupling-flow-and-characteristics](coupling-flow-and-characteristics.md))**: strain of the **coupling flow** $v_{\mathrm{coup}}$ solving $\operatorname{div}_\nu v_{\mathrm{coup}} = -S$ (`1 part in ½ log ξ` conditioning, with §8's bare variational bound falling short by $L^2$).
3. **Front 3 (Finite-box thermal corridor, [boxes.md](../boxes.md) & [strip_response](../../../ym/lean/ym_mass_gap/strip_response/endpoint.lean))**: corridor plaquette response $P_L'(b) = 486 L^4(\langle p\rangle_L - \langle p\rangle_{3L})$ inside $P_L \in [\frac{1}{2000}, \frac{3}{2000}]$, which scales directly as $P_L'(b) \approx P_L(b)\,(mL)\,(-\frac{d\log m}{db})$ — governed by the exact same coupling-flow strain rate $2c(b) = -\frac{d\log m}{db}$!

This note establishes **four exact mathematical pillars** (all formally verified in Lean 4 in [unified_flow_rigidity.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/unified_flow_rigidity.lean) and numerically verified in [unified_flow_rigidity_probe.py](../../../ym/experiments/unified_flow_rigidity_probe.py)) that push this unified framework a concrete step further:

1. The **Exact Weighted Korn–Bochner–Rigidity Identity** for **every** vector field $v$ (gradient or non-gradient!) on any compact metric Lie-group lattice $G^{\mathrm{Links}}$;
2. The **Approximate-Flow Residual Decomposition** & **4D Wilson-Flow Strain Experiment** directly answering the open numerical test flagged in [compensation.md](../compensation.md) §6;
3. The **Exact Finite-Step Quantum Transport–Rigidity Master Inequality**, which explains *why* [compensation.md](../compensation.md) §8 lost $L^2$ (untracked UV plaquettes) and proves that a scale-$R = \alpha L$ UV-tracking flow **closes the exact $L^2$ volume shortfall**;
4. The **Flow-Screened Corridor Slope Identity** wired directly into `StripResponse.Reached` and `Final.AtMass`, together with the sharp `SU(N)` asymptotic scaling vs. `U(1)` critical-point dichotomy.

---

## 2. Exact Weighted Korn–Bochner–Rigidity Identity

On a compact metric Lie-group lattice $M = G^{\mathrm{Links}}$ with orthonormal left-invariant frame $\{X_i\}$ (`LieFrame L C`, adjoint Casimir $c_A$ via `HasAdjointCasimir L cA`, so $\operatorname{Ric}_M = \frac{c_A}{4}\mathsf{g}$) and vacuum measure $d\nu = e^{2\ell}\,d\mathrm{vol}$, decompose the Levi-Civita covariant derivative $(\nabla v)_{ij} = X_i v_j + \frac{1}{2}\sum_c f_{icj} v_c$ of **any** smooth flow vector field $v$ into:

- **Symmetric metric strain** (the Gromov stretching tensor $\frac{1}{2}\mathcal{L}_v\mathsf{g}$, from which all Lie structure constants drop out by total antisymmetry):
  $$\mathcal{S}(v)_{ij} = \frac{1}{2}\bigl(X_i v_j + X_j v_i\bigr),$$
- **Covariant Levi-Civita Lie vorticity** (carrying 100% of the non-Abelian group curvature / torsion):
  $$\mathcal{A}_{\mathrm{cov}}(v)_{ij} = \frac{1}{2}\bigl(X_i v_j - X_j v_i\bigr) + \frac{1}{2}\mathbf{1}_{i_1 = j_1}\sum_c f_{i_2 c j_2} v_{(i_1, c)}.$$

### Theorem 1–3 (`covVorticity_grad_eq_zero`, `covVorticity_const_norm_sq`, `weighted_korn_bochner_rigidity`)
For **every** vector field $v$ on $G^{\mathrm{Links}}$:
$$\boxed{\;\mathbb{E}\bigl[\|\mathcal{S}(v)\|_{\mathrm{HS}}^2\bigr] \;+\; \frac{c_A}{4}\mathbb{E}\bigl[|v|^2\bigr] \;+\; \mathbb{E}\bigl[(-2\nabla^2\ell)(v, v)\bigr] \;=\; \mathbb{E}\bigl[(\operatorname{div}_\nu v)^2\bigr] \;+\; \mathbb{E}\bigl[\|\mathcal{A}_{\mathrm{cov}}(v)\|_{\mathrm{HS}}^2\bigr].\;}$$

Three immediate structural consequences (Theorems 4–5 in Lean):
- **Gradient flows (`v = ∇u`)**: frame commutator $[X_i, X_j] u$ and Levi-Civita torsion cancel identically ($\mathcal{A}_{\mathrm{cov}}(\nabla u) \equiv 0$), recovering the exact weighted Bochner / Witten–Bochner identity for Lüscher's trivializing flow, the heat flow, and the eigenmode gradient (`korn_bochner_of_grad`).
- **Rigid Killing flows (`X_i v_j = 0`)**: $\mathcal{S}(v) \equiv 0$, while covariant vorticity pays the exact non-Abelian Ricci floor $\|\mathcal{A}_{\mathrm{cov}}(v)\|_{\mathrm{HS}}^2 = \frac{c_A}{4}|v|^2$ (`0` on Abelian $U(1)$).
- **Gromov's underdetermined divergence-free freedom (`div_ν w = 0`)**: adding a divergence-free field $w$ leaves the excitation's strain identity unchanged while obeying
  $$\mathbb{E}\bigl[\|\mathcal{S}(w)\|_{\mathrm{HS}}^2\bigr] + \frac{c_A}{4}\mathbb{E}\bigl[|w|^2\bigr] + \mathbb{E}\bigl[(-2\nabla^2\ell)(w, w)\bigr] = \mathbb{E}\bigl[\|\mathcal{A}_{\mathrm{cov}}(w)\|_{\mathrm{HS}}^2\bigr].$$
  Thus Gromov's flow freedom trades symmetric strain plus non-Abelian Ricci stiffness directly against covariant vorticity (`korn_bochner_div_free_tradeoff`). On any log-concave measure ($-2\nabla^2\ell \ge 0$) with $c_A > 0$, no nonzero irrotational divergence-free flow exists.

### Machine-Precision Verification (`unified-flow-rigidity.txt`, Part 1)
Tested by Gauss–Legendre quadrature on anisotropic $SU(2) = S^3$ ($c_A = 8$ in unit-sphere frame, $\operatorname{Ric} = 2\mathsf{g}$) with a genuinely non-gradient flow field $v$ and anisotropic density $2\ell(q) = 1.3 q_0 + 0.45 q_1 q_2 - 0.35 q_3^2$:
- $\mathbb{E}[\|\mathcal{S}(v)\|_{\mathrm{HS}}^2] = +0.465080968015$, $\frac{c_A}{4}\mathbb{E}[|v|^2] = +1.328059353450$, $\mathbb{E}[(-2\nabla^2\ell)(v, v)] = +0.256476971881$ ($\text{LHS} = +2.049617293346$);
- $\mathbb{E}[(\operatorname{div}_\nu v)^2] = +0.274871483831$, $\mathbb{E}[\|\mathcal{A}_{\mathrm{cov}}(v)\|_{\mathrm{HS}}^2] = +1.774745809514$ ($\text{RHS} = +2.049617293345$);
- **Relative identity error: $1.612 \times 10^{-13}$** (IBP check $2.13 \times 10^{-16}$, gradient vorticity $1.49 \times 10^{-11}$, Killing check $0$).

---

## 3. Exact Finite-Step Quantum Transport–Rigidity & Closing the $L^2$ Shortfall

For **any** two Hamiltonians $W_0 = -\Delta + V_0$ and $W_1 = -\Delta + V_1$ (gaps $f_0 > 0, f_1 \ge 0$) and **any** diffeomorphism $\Phi : M \to M$ with unitary lift $U_\Phi$, pull back the ground state $\tilde{\Omega}_0 = U_\Phi^* \Omega_1$ and excited state $U_\Phi^* (h_1 \Omega_1) = (h_1 \circ \Phi)\,\tilde{\Omega}_0$, with local energy defect $\tilde{\mathcal{E}} = \frac{W_0 \tilde{\Omega}_0}{\tilde{\Omega}_0} - E_0(W_0)$ and vacuum tracking error $\delta\widetilde{E}_0 = \int \tilde{\mathcal{E}}\,d\nu_1 \ge 0$.

### Theorem 8–9 (`finite_step_transport_rigidity`, `uv_screened_variational_slope_bound`, `uv_flow_closes_L_sq_shortfall`)
Combining the exact ground-state pullback identity with Bessel's overlap inequality $|\langle\Omega_0, U_\Phi^*\psi_1\rangle|^2 \le \delta\widetilde{E}_0 / f_0$ yields the **exact finite-step master inequality**:
$$\boxed{\;f(W_0) \;\le\; \int \bigl((\Phi^{-1})^*\mathsf{g}^{-1}\bigr)(dh_1, dh_1)\,d\nu_1 \;+\; 2\,\delta\widetilde{E}_0(\Phi) \;+\; \operatorname{Cov}_{\nu_1}\!\bigl(h_1^2,\, \tilde{\mathcal{E}}_\Phi\bigr).\;}$$

Optimizing over step size $d > 0$ for any UV-tracking trial flow with strain rate $\sigma$ and residual IR susceptibility $\chi_{\mathrm{IR}} > 0$ gives:
$$\text{slope} \;\le\; 2\sigma f \;+\; 2\sqrt{f\,\chi_{\mathrm{IR}}}.$$

- **Bare limit ($\Phi = \mathrm{id}$, $\sigma = 0$, $\chi_{\mathrm{IR}} = \bar{\chi} L^3$, $f = c/L$)**: recovers [compensation.md](../compensation.md) §8's $2 L \sqrt{c\bar{\chi}}$ — losing $L^2$ solely because all $L^3$ untracked UV plaquettes sit inside $\delta\widetilde{E}_0(\mathrm{id})$.
- **Scale-$R = \alpha L$ UV-tracking flow ($\chi_{\mathrm{IR}} \le c_0 (L/R)^3 f$)**: crushes $\delta\widetilde{E}_0$ from $O(L^3)$ down to $O((L/R)^3 f)$, yielding the **volume-uniform linear bound**
  $$\text{slope} \;\le\; \bigl(2\sigma + 2\sqrt{c_0 / \alpha^3}\bigr)\,f,$$
  **completely closing the $L^2$ shortfall** (verified numerically in Part 2 across $L = 6, 10, 14, 20, 28$: bare ratio scales as $L^{+2.008}$ vs. UV-flow ratio $L^{+0.016}$, flat at `4.17 → 4.28`).

---

## 4. Answering `compensation.md` §6's Open Experiment: 4D Wilson-Flow Strain & Screening

Theorem 6 (`approximate_flow_strain_residual`) decomposes the exact gap response for **any** approximate local trial flow $u$ with continuity residual $R = S + \operatorname{div}_\nu u$:
$$\mathbb{E}\bigl[(|\nabla h|^2 - f h^2)\,S\bigr] \;=\; -\operatorname{strainForm}(u, h) \;+\; \mathbb{E}\bigl[(|\nabla h|^2 - f h^2)\,R\bigr].$$
For the 1-step Wilson / leading Lüscher flow $v_{\mathrm{WF}} = c_1^* \nabla P$ with optimal amplitude $c_1^* = \mathbb{E}[|\nabla P|^2] / \mathbb{E}[(L_\beta P)^2]$, Theorem 7 (`wilson_flow_optimal_screening_residual`) proves that the unscreened action variance fraction is exactly $1 - R_{\mathrm{scr}}^2$, where the **spectral screening cosine-squared** is
$$R_{\mathrm{scr}}^2 \;=\; \frac{\bigl(\mathbb{E}[|\nabla P|^2]\bigr)^2}{\operatorname{Var}(P)\,\mathbb{E}[(L_\beta P)^2]} \;\in\; [0, 1].$$

Running this exact 4D Monte Carlo test on $4^4$ lattices ([unified-flow-rigidity.txt](../../../ym/data/unified-flow-rigidity.txt), Part 3) yields **two sharp physical findings**:

| Theory ($4^4$) | $\beta$ | $\langle p \rangle$ | SD error | $R_{\mathrm{scr}}^2$ (UV screened) | $\sigma_{\mathrm{WF}}$ (1-step strain) | Regime |
|---|---:|---:|---:|---:|---:|---|
| 4D $U(1)$ | $0.60$ | $0.2947$ | $1.9\times 10^{-3}$ | $0.6710$ | $-0.3251$ | Confined, compressive |
| 4D $U(1)$ | **$0.98$** | $0.6145$ | $1.1\times 10^{-3}$ | **$0.1330$** | $-0.3415$ | **Critical collapse ($\beta_c \approx 1.01$)** |
| 4D $U(1)$ | **$1.02$** | $0.6532$ | $2.5\times 10^{-3}$ | **$0.1364$** | $-0.3426$ | **Critical collapse ($\beta_c \approx 1.01$)** |
| 4D $U(1)$ | $1.50$ | $0.8132$ | $2.6\times 10^{-3}$ | $0.7678$ | $-0.2742$ | Coulomb, compressive |
| 4D $SU(2)$ | $1.00$ | $0.2435$ | $3.2\times 10^{-3}$ | $0.7909$ | $-0.1113$ | Strong coupling, compressive |
| 4D $SU(2)$ | **$2.15$** | $0.5542$ | $4.5\times 10^{-4}$ | **$0.3794$** | $-0.1369$ | **Smooth crossover ($2.85\times$ above $U(1)$)** |
| 4D $SU(2)$ | $2.60$ | $0.6708$ | $2.6\times 10^{-3}$ | $0.5705$ | $-0.1225$ | Scaling window, compressive |
| 4D $SU(2)$ | $3.50$ | $0.7682$ | $9.5\times 10^{-4}$ | $0.7878$ | $-0.0952$ | Weak coupling, compressive |

1. **Direct answer to `compensation.md` §6**: 1-step Wilson flow is **purely compressive ($\sigma_{\mathrm{WF}} < 0$) at every coupling** in both $U(1)$ and $SU(2)$ — it *never* stretches or softens the gap! 100% of gap softening lives in the **unscreened residual** $R = P_c - c_1^* L_\beta P_c$ (higher-order / nonlocal dilation terms of Lüscher's flow).
2. **Sharp $U(1)$ vs. $SU(2)$ critical-screening signature**: at the 4D $U(1)$ deconfinement transition ($\beta_c \approx 1.01$), $R_{\mathrm{scr}}^2$ collapses to **13%** (87% of action variance escapes into the unscreened IR residual), whereas across the 4D $SU(2)$ crossover ($\beta \approx 2.15$) $R_{\mathrm{scr}}^2$ dips smoothly only to **38%** before rebounding to **79%**.

---

## 5. Flow-Screened Corridor Response → `StripResponse.Reached` (`Front 2 ↔ Front 3`)

Theorems 10–12 (`flow_screened_corridor_energy_invariant`, `unified_flow_screened_corridor_reached`, `suN_strain_vs_u1_critical_corridor`) formally connect Front 2's coupling-flow screening directly into Front 3's finite-box calibration endpoint (`StripResponse.Reached g A`):
- Adding any local flow field with $\mathbb{E}[\operatorname{div}_\nu v] = 0$ and subtracting any shared per-plaquette UV constant $c_k(\beta)$ leaves the corridor slope $\langle S_{3L}\rangle_{3L} - 81\langle S_L\rangle_L$ strictly invariant, canceling all bulk UV energy before taking the volume difference.
- Controlling only the flow-screened residual to $O(\log L)$ inside the already-gapped corridor $P_L \in [\frac{1}{2000}, \frac{3}{2000}]$ drives calibrated couplings unconditionally to $b_k \to \infty$ (`Tendsto C.b atTop atTop`), guarantees a gap at every coupling, and certifies `Final.AtMass Q m` with $\log(125/98)/\tau \le m$ for every matched continuum theory `Q`.
- Under the corridor scaling law $P_L'(b) \sim P_L(b)(mL)(-\frac{d\log m}{db})$, 4D $SU(N)$ asymptotic scaling gives a constant corridor slope $\rho_k = C_N$ (divergent $\sum 1/\rho_k$, `Reached`), whereas a 4D $U(1)$ critical transition $m \sim (b_c - b)^\nu$ gives $\rho_k = C_U 3^{k/\nu}$ (convergent $\sum 1/\rho_k$, finite-coupling stall).

---

## 6. What Remains Open (Exact Next Target)

This unification reduces the entire non-Abelian infrared bottleneck to **one single concrete estimate**: constructing a non-Abelian scale-$R = \alpha L$ (or multi-step Wilson/Lüscher) flow inside the already-gapped corridor $P_L \in [\frac{1}{2000}, \frac{3}{2000}]$ whose unscreened IR residual $R$ — or equivalently its non-compressive higher-order strain — remains bounded uniformly in $L$ (preventing the $R_{\mathrm{scr}}^2 \to 0$ collapse that destroys 4D $U(1)$ at $\beta_c \approx 1.01$).
