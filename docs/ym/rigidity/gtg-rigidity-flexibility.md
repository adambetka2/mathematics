# Extending Quantum Rigidity & Flexibility to Gauge Tensor Geometry (GTG)

**Module 21** · [Lean formalization](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_rigidity_flexibility.lean) · [Numerical probe](../../../ym/experiments/gtg_rigidity_flexibility_probe.py) · [Archived data](../../../ym/data/gtg-rigidity-flexibility.txt) · [GTG core](gauge-tensor-geometry.md) · [Unified flow–rigidity](unified-flow-rigidity.md) · [Master index](../quantum-rigidity.md)

---

## 1. Why GTG Needed Dynamical Quantum Rigidity & Flexibility

Modules 18–19 built **Gauge Tensor Geometry (GTG)** kinematically — local gauge-frame invariant cyclic Bianchi tensors $\hat{C}_{k,d}$, multi-leg irreducible excess $(k - 2)\log N$, interlocking Bianchi frustration $1/(2m+1)$, and blocked-cube commutators $C(R)$. Two sharp stress tests in the repository ([blocked-color.md](../blocked-color.md) and [glued-cubes.md](../glued-cubes.md)) pinpointed the exact limits of a purely static/bare GTG description:

1. **Weak-coupling linear flexibility ([glued-cubes.md](../glued-cubes.md))**: near flat links, the linearized Bianchi identity $\sum_{p \subset \partial C} n_p = 0$ kills only 3 out of 12 bent-pair directions per cube at quadratic order $O(s^2)$.
2. **Bare straight-link UV decoherence ([blocked-color.md](../blocked-color.md))**: unsmeared straight blocked cubes of side $R$ climb to $C_R \to 1 - 1/k^2$ purely from UV perimeter noise while every centered observable on those 12 straight edges carries exponentially vanishing low-energy weight $\|P_E b\| \le C e^{E - ch}\sqrt{J}\|b\|$.

Extending **Quantum Rigidity & Flexibility** (Module 20) directly into GTG resolves **both** issues structurally and yields **three new exact laws** (all verified in Lean 4 and numerically on 4D lattices).

---

## 2. Pillar 1 — Nonlinear Quartic GTG Bianchi Rigidity Wall

At any closed $k$-leg Bianchi configuration $U_1 U_2 \cdots U_k = I_N$ with transported leg deformations $Z_r = \operatorname{Ad}_{U_1 \cdots U_r}(Y_r) \in \mathfrak{g}$, the product along straight link geodesics $U_r(s) = U_r e^{s Y_r}$ obeys
$$U_1(s) \cdots U_k(s) = \exp\!\left(s \sum_{r=1}^k Z_r + \frac{s^2}{2}\,\Omega_{\mathrm{Bianchi}}(Z) + O(s^3)\right), \qquad \Omega_{\mathrm{Bianchi}}(Z) := \sum_{1 \le r < m \le k} [Z_r, Z_m].$$

On the **linearized Bianchi-flexible subspace** $\sum_{r=1}^k Z_r = 0$ (where the quadratic $O(s^2)$ Bianchi defect vanishes identically!), the exact Bianchi defect $\mathcal{D}_k(U(s)) := 1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_1(s) \cdots U_k(s))$ hits a **nonlinear fourth-order rigidity wall**:
$$\boxed{\;\mathcal{D}_k(U(s)) = \frac{s^4}{8 N}\,\bigl\|\Omega_{\mathrm{Bianchi}}(Z)\bigr\|_{\mathrm{HS}}^2 + O(s^5) \qquad \left(\sum_{r=1}^k Z_r = 0\right).\;}$$

### Exact Dichotomy (Theorems 1–5 in Lean)
- **Abelian $U(1)$ (`bianchiObstruction_u1_zero`)**: $\Omega_{\mathrm{Bianchi}}(Z) \equiv 0$ for every $k$ — **linear flexibility equals exact nonlinear flexibility to all orders**.
- **Open 2-leg pairs (`bianchiObstruction_two_leg_zero`, $k = 2$)**: $Z_0 + Z_1 = 0 \implies \Omega_{\mathrm{Bianchi}}(Z) = [Z_0, -Z_0] = 0$ identically even on $SU(N)$ — matching GTG's zero multi-leg excess $(k - 2)\log N = 0$ at $k = 2$!
- **Closed 3-face Bianchi spheres (`bianchiObstruction_three_leg_eq_bracket`, `bianchi_quartic_rigidity_wall_suN`, $k = 3$)**: for $Z_0 + Z_1 + Z_2 = 0$, $\Omega_{\mathrm{Bianchi}}(Z) = [Z_0, Z_1]$ identically, giving a **strictly positive quartic rigidity wall** $\frac{1}{8N}\|[Z_0, Z_1]\|_{\mathrm{HS}}^2 > 0$ for every $SU(N)$ ($N \ge 2$)!
- **Closed 4-leg loops (`bianchiObstruction_four_leg_eq`, $k = 4$)**: $\Omega_{\mathrm{Bianchi}}(Z) = [Z_0, Z_1] + [Z_0 + Z_1, Z_2]$.

Verified numerically in [gtg-rigidity-flexibility.txt](../../../ym/data/gtg-rigidity-flexibility.txt) Part 1 to **$3.3 \times 10^{-11}$–$4.9 \times 10^{-11}$** relative error across $SU(2)$, $SU(3)$, and $SU(4)$, with exact `0` on $U(1)$ and on all $k = 2$ pairs.

---

## 3. Pillar 2 — Exact Wilson-Measure Korn–Bochner–GTG Unit Budget

Specializing Module 20's Weighted Korn–Bochner–Rigidity identity (`korn_bochner_of_grad`) to **any** 4D lattice Wilson / Gibbs measure $d\nu_\beta \propto e^{\beta P}\,d\mathrm{Haar}$ ($2\nabla\ell = \beta\nabla P$) locks GTG's plaquette Hessian (`H_curl + H_comm`), the non-Abelian group Ricci curvature $\frac{c_A}{4}$, and 1-step Wilson-flow compression $-\beta\,\sigma_{\mathrm{WF}}$ into an exact unit-sum conservation law at **every coupling $\beta$ and every volume $L$** (Theorems 6–7, `wilson_korn_bochner_strain_law`, `wilson_flow_normalized_budget_sum_one`):
$$\boxed{\;\frac{\mathbb{E}\bigl[\|\operatorname{Hess}_{\mathrm{sym}} P\|_{\mathrm{HS}}^2\bigr]}{\mathbb{E}\bigl[(L_\beta P)^2\bigr]} \;+\; \frac{c_A}{4}\,c_1^* \;+\; \bigl(-\beta\,\sigma_{\mathrm{WF}}\bigr) \;=\; 1,\qquad \frac{c_A}{4}\,c_1^* + \bigl(-\beta\,\sigma_{\mathrm{WF}}\bigr) \le 1.\;}$$

Verified to **`1.11e-16`** on exact $U(1)$ (`Ricci frac = 0`) and **`6.27e-13`–`2.55e-12`** on exact $SU(2) = S^3$ (`Ricci frac = 56.5% → 46.3% → 30.1%` as $\beta = 0.5 \to 1.5 \to 3.0$).

---

## 4. Pillar 3 — Wilson-Flowed & Cooled GTG (Escaping `blocked-color.md` and `continuum_obstruction`)

Bare straight blocked cubes suffer UV perimeter decoherence ([blocked-color.md](../blocked-color.md)), while bare local commutators require divergent $Z_n$ ([continuum-obstruction](signed-response-and-su4.md)). Evaluating GTG tensors on **continuously Wilson-flowed** links $\dot{U}_e(t) = -\nabla_e S(U(t))$ (or Euclidean-cooled states $e^{-\tau H} b$) removes both obstructions at once:

- **Euclidean cooling low-band amplification (`cooled_gtg_low_band_amplification`, Theorem 8)**: any nonzero low-band GTG weight $\eta^2 > 0$ on $[0, E]$ is amplified against UV modes $\ge E_{\mathrm{UV}} > E$ as $\frac{\eta^2}{\eta^2 + (1-\eta^2)e^{-2\tau(E_{\mathrm{UV}}-E)}} \to 1$.
- **UV-finite Wilson-flowed GTG asymptotic-freedom growth (`wilson_flowed_gtg_asymptotic_freedom_growth`, Theorem 9)**: under 4D 1-loop asymptotic freedom, $t^4 C_{\mathrm{WF}}(t) \propto g^4(t)$ grows strictly with flow scale $t$ at **exactly twice** the logarithmic rate of Lüscher's $t^2 E_{\mathrm{WF}}(t) \propto g^2(t)$, hitting a strictly positive renormalization-invariant threshold at Lüscher's physical scale $t_0$ while vanishing identically on $U(1)$.
- **Cooled GTG reciprocal flexibility bridge (`gtg_cooled_reciprocal_rigidity_to_mass_gap`, Theorem 10)**: connects the cooled GTG detector's accumulated relative flexibility $\Phi_{\mathrm{GTG}}(t) = \operatorname{Var}_t(H)/M_{\mathrm{GTG}}(t)^2$ directly into `Final.AtMass`.

### 4D Continuous Wilson-Flowed GTG Monte Carlo Discovery ($6^4$ lattices, [gtg-rigidity-flexibility.txt](../../../ym/data/gtg-rigidity-flexibility.txt) Part 3)

Integrating Lüscher's exact RK3 continuous Wilson flow across $t \in [0, 0.80]$ on $6^4$ lattices reveals a dramatic non-perturbative signature completely opposite to bare Haar decoherence ($R_{\mathrm{GTG}} \to 3/4 = 0.75$):

| Theory ($6^4$) | Flow time $t$ | $D_{\mathrm{WF}}(t)$ | $t^2 E_{\mathrm{WF}}(t)$ | $t^4 C_{\mathrm{WF}}(t)$ | $\mathcal{R}_{\mathrm{GTG}}(t) = C_{\mathrm{WF}}/D_{\mathrm{WF}}^2$ |
|---|---:|---:|---:|---:|---:|
| 4D $U(1)$ ($\beta = 1.20$) | $0.00 \to 0.80$ | $0.2617 \to 0.0103$ | $0 \to 0.0396$ | **`0.000000`** | **`0.0000` (identically $0$)** |
| 4D $SU(2)$ ($\beta = 2.25$) | $0.00$ | $0.4150$ | $0.000000$ | $0.000000$ | `2.4188` |
| 4D $SU(2)$ ($\beta = 2.25$) | $0.40$ | $0.0458$ | $0.043999$ | $0.000288$ | **`5.3582` (crosses Gaussian `16/3 = 5.333`)** |
| 4D $SU(2)$ ($\beta = 2.25$) | $0.80$ | $0.0201$ | $0.077109$ | **`0.001145`** | **`6.9334` (+30% non-Gaussian IR enhancement!)** |
| 4D $SU(2)$ ($\beta = 2.40$) | $0.00 \to 0.80$ | $0.3719 \to 0.0084$ | $0 \to 0.0323$ | $0 \to 0.000197$ | **`2.6531 → 5.4015 → 6.8062`** |

As the Wilson flow cools away uncorrelated UV link noise, the dimensionless GTG commutator ratio $\mathcal{R}_{\mathrm{GTG}}(t)$ in 4D $SU(2)$ **climbs smoothly right past the independent-Gaussian benchmark $\frac{16}{3} = 5.3333$ up to $6.93$**, signaling coherent non-Gaussian IR non-Abelian curvature concentration — with zero perimeter decoherence and zero multiplicative renormalization!
