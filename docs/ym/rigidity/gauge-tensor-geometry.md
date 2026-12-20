# Gauge Tensor Geometry (GTG), Exact $K$-Interlocking Bianchi Frustration, and Multi-Scale Blocking

This companion note develops the minimal core of **Gauge Tensor Geometry (GTG)**—the non-Abelian, non-arithmetic gauge analogue of Strassen's asymptotic tensor-spectrum geometry—within the [4D $SU(N)$ quantum rigidity and flexibility framework](../quantum-rigidity.md).

All 14 core structural theorems are formally verified in Lean 4 in [gauge_tensor_geometry.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/gauge_tensor_geometry.lean) (Module 18, **14 audited roots**, bringing the full suite to **232 audited theorem roots across 18 modules**, verified by all four independent kernels via `./verify.sh quantum-rigidity`). All symbolic, Hamiltonian, and 3D/4D Wilson lattice Monte Carlo probes are archived in [gauge_tensor_geometry_probe.py](../../../ym/experiments/gauge_tensor_geometry_probe.py) ([gauge-tensor-geometry.txt](../../../ym/data/gauge-tensor-geometry.txt)) and [gtg_multiscale_blocking_probe.py](../../../ym/experiments/gtg_multiscale_blocking_probe.py) ([gtg-multiscale-blocking.txt](../../../ym/data/gtg-multiscale-blocking.txt)).

---

## 1. Core Idea: Multi-Leg Geometric Price on Non-Abelian Gauge Networks

In Strassen's asymptotic spectrum of tensors (and its recent arithmetic extensions), pairwise matrix-rank tests miss multi-way geometric obstructions: one assigns a multiplicative, local-transformation-invariant **geometric price** to how a tensor shares constraints across three or more legs.

In lattice Yang–Mills theory, we already saw the exact same phenomenon in [bianchi-frustration-and-convexity.md](bianchi-frustration-and-convexity.md): **pairwise** (open 2-plaquette tree) analysis allows the vacuum to cancel `97.5%–100%` of the cross-plaquette cost by rotating color frames, whereas **3-way closed Bianchi closure** ($U_1 U_2 U_3 = I_N$) immediately imposes a `61%–100%` geometric tax. **Gauge Tensor Geometry (GTG)** makes that observation algebraically exact across arbitrary closed surfaces and interlocking multiplicities.

---

## 2. Exact Strassen Geometry of the $k$-Face Cyclic Bianchi Tensor $\hat{C}_{k,d}$

Expanding the closed $k$-face Bianchi constraint $\delta_G(U_1 U_2 \cdots U_k)$ in the Peter–Weyl character basis gives:
$$\delta_G(U_1 U_2 \cdots U_k) \;=\; \sum_{\lambda \in \widehat{G}} d_\lambda\, \operatorname{Tr}\!\big(D^\lambda(U_1) D^\lambda(U_2) \cdots D^\lambda(U_k)\big).$$
Inside each irreducible representation $\lambda$ of dimension $d = d_\lambda$, the normalized $k$-leg coefficient tensor
$$\hat{C}_{k,d} \;=\; d^{-k/2} \sum_{a_1, \dots, a_k = 1}^{d} E_{a_1 a_2} \otimes E_{a_2 a_3} \otimes \cdots \otimes E_{a_k a_1}$$
is **literally Strassen's cyclic matrix-multiplication tensor** (at $k = 3$, Strassen's canonical $\langle d, d, d \rangle$).

**Theorem 2.1 (Core Laws of Gauge Tensor Geometry — `cycProd_gauge_invariant`, `trace_cycProd_le_prod_frob`, `bianchiTensor_injective_norm_exact`, `bianchiTensor_kronecker_multiplicative`, `bianchiTensor_multileg_excess_and_gluing`).**
*For every representation dimension $d \ge 1$ and closed surface length $k \ge 2$:*
1. **Local gauge-frame invariance:** Rotating the face matrices by arbitrary invertible vertex gauge frames $A_i \mapsto g_i A_i g_{(i+1)\bmod k}^{-1}$ leaves $\operatorname{Tr}(A_0 \cdots A_{k-1})$ and `bianchiTensorEval A` identically invariant.
2. **Exact injective tensor norm & full geometric price:** For all unit-Frobenius $A_j$ ($\|A_j\|_F = 1$),
   $$\frac{\|\operatorname{Tr}(A_0 \cdots A_{k-1})\|}{d^{k/2}} \;\le\; d^{-k/2},$$
   with exact attainment at $A_j = E_{00}$, giving exact full geometric price $-\log(\|\hat{C}_{k,d}\|_{\mathrm{inj}}^2) = k \log d$.
3. **Exact Kronecker-power multiplicativity (zero asymptotic collapse):** Replacing $d \mapsto d^m$ ($m \ge 1$) obeys $\|\hat{C}_{k, d^m}\|_{\mathrm{inj}} = (\|\hat{C}_{k,d}\|_{\mathrm{inj}})^m$, so the regularized Strassen asymptotic geometric price equals $k \log d$ for every $m \ge 1$.
4. **Irreducible multi-leg Bianchi excess over pairwise cuts:** Any single-face bipartite cut sees Schmidt value $d^{-1}$ (cut price $2 \log d$), leaving the exact **irreducible multi-leg excess**
   $$\Delta E_{\mathrm{multi}}(k, d) \;:=\; k \log d - 2 \log d \;=\; (k - 2)\log d,$$
   which is **identically `0`** for Abelian $U(1)$ ($d = 1$) AND **identically `0`** for open 2-face pairs ($k = 2$), yet **strictly positive** for every closed non-Abelian surface ($d = N \ge 2, k \ge 3$), reaching **$4 \log N$** on a 3D cube ($k = 6$).
5. **Exact face-gluing additivity & internal-face suppression:** Gluing a $k_1$-face and $k_2$-face Bianchi surface along a shared Haar face locks their representations ($\delta_{\lambda\mu}$), adds their irreducible excesses exactly:
   $$\Delta E_{\mathrm{multi}}(k_1, d) + \Delta E_{\mathrm{multi}}(k_2, d) \;=\; \Delta E_{\mathrm{multi}}(k_1 + k_2 - 2, d),$$
   and multiplies the glued amplitude by the strict contraction factor $1/d \le 1/2$ (versus `1` for $U(1)$).

---

## 3. Exact $K$-Link Interlocking Bianchi Frustration ($\frac{1}{2m + 1} \to 0$)

To measure directly how **interlocking** Bianchi spheres compound orientation frustration, take $K \ge 3$ links $e_1, \dots, e_K \in SU(N)$ connecting two vertices. They form $F = \binom{K}{2}$ faces $U_{ab} = e_a e_b^\dagger$ and $\binom{K}{3}$ interlocking 3-face Bianchi spheres $U_{ab} U_{bc} U_{ca} = I_N$, so that **every single face is shared by $m = K - 2$ interlocking Bianchi spheres**:
- $m = 0$: open 2-plaquette tree (no closed spheres),
- $m = 1$ ($K = 3$): 1 closed Bianchi sphere ([bianchi_frustration.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/bianchi_frustration.lean)),
- **$m = 2$ ($K = 4$): every face shared by 2 spheres (exact local incidence of 3D lattice cubes)**,
- **$m = 4$ ($K = 6$): every face shared by 4 spheres (exact local incidence of 4D lattice 3-cubes)**.

For $K \ge 4$, four-cycle Haar overlaps $\mathbb{E}[w_{12} w_{23} w_{34} w_{41}] = \mathbb{E}[y_{12} y_{23} y_{34} y_{41}] = +\frac{1}{8N^6}$ and $\mathbb{E}[w_{12} w_{23} y_{34} y_{41}] = -\frac{1}{8N^6}$ enter `gramInterlock K N`, yet cancel **identically** out of both `energyInterlock_symm` and all four $L D L^\top$ pivots of `gramInterlock` and `energyInterlock`!

**Theorem 3.1 (Exact $K$-Interlocking Bianchi Law — `energyInterlock_symm`, `gramInterlock_pos_def`, `energyInterlock_quad_ldl`, `energyInterlock_pos_def`, `sourceInterlock_leakage`, `interlock_exact_optima`, `interlock_ratio_formulas`, `interlock_strict_antitone_and_limits`).**
*For every $K \ge 3$ ($m = K - 2 \ge 1$) and every $N \ge 4$, the exact constrained orientation-rearrangement ratios on $\operatorname{span}(S_1, O_8, P_r, P_i)$ are:*
$$r_{\mathrm{Bianchi}}^{\mathbb{C}}(K, N) \;=\; \frac{N^2(4N^2 - 9)(2N^2 - 1)}{2(N^2 - 2)\big((8N^4 - 22N^2 + 9)K - (12N^4 - 46N^2 + 27)\big)},$$
$$r_{\mathrm{Bianchi}}^{\mathbb{R}}(K, N) \;=\; \frac{N^2(4N^2 - 9)(2N^2 - 1)(4N^4 - N^2 - 4)}{(8N^6 - 27N^4 + 26N^2 - 9)\big((8N^4 - 22N^2 + 9)K - (12N^4 - 46N^2 + 27)\big)}.$$
*Moreover:*
1. Both ratios are **strictly decreasing** in $K$ for every fixed $N \ge 4$;
2. **Exact planar large-$N$ law:** for every fixed $m = K - 2 \ge 1$,
   $$\lim_{N \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{C}}(m, N) \;=\; \lim_{N \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{R}}(m, N) \;=\; \frac{1}{2m + 1};$$
3. **Dense interlocking annihilation:** for every fixed $N \ge 4$, $\lim_{K \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{C}}(K, N) = \lim_{K \to \infty} r_{\mathrm{Bianchi}}^{\mathbb{R}}(K, N) = 0$.

| Interlocking Multiplicity $m = K - 2$ | Exact $SU(4)$ $r_{\mathrm{Bianchi}}^{\mathbb{C}}$ | $SU(4)$ `%` | $SU(10)$ `%` | $SU(\infty)$ Exact | Arbitrage Destroyed ($N = \infty$) |
|---|---:|---:|---:|---:|---:|
| $m = 0$ (open tree) | `61061 / 61364` | `99.51%` | `99.92%` | **`1`** (`100%`) | `0.00%` |
| $m = 1$ ($K = 3$, 1 sphere) | `1705 / 4816` | `35.40%` | `33.64%` | **`1/3`** (`33.33%`) | `66.67%` |
| **$m = 2$ ($K = 4$, 3D incidence)** | **`6820 / 31199`** | **`21.86%`** | `20.27%` | **`1/5`** (`20.00%`) | **`80.00%`** |
| **$m = 4$ ($K = 6$, 4D incidence)** | **`6820 / 55069`** | **`12.38%`** | `11.30%` | **`1/9`** (`11.11%`) | **`88.89%`** |
| $m = 8$ ($K = 10$) | — | `6.63%` | `5.99%` | **`1/17`** (`5.88%`) | `94.12%` |
| $m \to \infty$ (dense interlocking) | `→ 0` | `→ 0%` | `→ 0%` | **`0`** | **`100%`** |

---

## 4. Multi-Scale Blocking on Real 3D & 4D Wilson Lattices (`gtg_multiscale_blocking_probe.py`)

For any blocking scale $R \ge 1$, the 6 corner-transported $R \times R$ face holonomies of an $R \times R \times R$ cube satisfy the exact non-Abelian Stokes/Bianchi identity (`cube_bianchi_identity`):
$$F_{z0}\, F_{y1}\, F_{x0}\, F_{z1}\, F_{y0}\, F_{x1} \;=\; I_N.$$
We simulated thermalized 3D ($6^3$, $R = 1, 2, 3$) and 4D ($4^4$, $R = 1, 2$) Wilson lattices across $U(1), SU(2), SU(3), SU(4)$ ([gtg-multiscale-blocking.txt](../../../ym/data/gtg-multiscale-blocking.txt)), measuring the blocked face defect $D(R)$, the blocked 6-face non-Abelian color noncommutation $C(R) = \frac{1}{15}\sum_{a<b}\mathbb{E}[1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr}(F_a F_b F_a^\dagger F_b^\dagger)]$, and the renormalization-invariant ratio $\mathcal{R}_{\mathrm{GTG}}(R) = C(R) / D(R)^2$ (exact isotropic Gaussian benchmark $\frac{4N^2}{N^2-1}$, Haar IR ceiling $1 - \frac{1}{N^2}$, Abelian $U(1) \equiv 0$):

| Lattice & Group | $\beta$ | Scale $R$ | Max Bianchi Error | $D(R)$ | $C(R)$ | $\mathcal{R}_{\mathrm{GTG}} = C/D^2$ | Haar IR Ceiling $1 - 1/N^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4D $U(1)$ | `2.0` | `1 → 2` | `3.55e-15` | `0.135 → 0.316` | **`0.0000 → 0.0000`** | **`0.000 → 0.000`** | `0.0000` |
| 4D $SU(2)$ | `5.0` | `1 → 2` | `1.33e-14` | `0.155 → 0.377` | `0.0959 → 0.3823` (`4.0×`) | `4.006 → 2.688` | `0.7500` |
| 4D $SU(3)$ | `11.0` | `1 → 2` | `1.30e-14` | `0.193 → 0.444` | `0.1274 → 0.4715` (`3.7×`) | `3.429 → 2.391` | `0.8889` |
| **4D $SU(4)$** | **`20.0`** | **`1 → 2`** | **`1.07e-14`** | **`0.196 → 0.447`** | **`0.1269 → 0.4776` (`3.8×`)** | **`3.317 → 2.395`** | **`0.9375`** |
| 4D $SU(4)$ | `11.0` | `1 → 2` | `1.08e-14` | `0.388 → 0.758` | `0.3907 → 0.8464` | `2.597 → 1.471` | `0.9375` |
| 3D $SU(2)$ | `4.0` | `1 → 2 → 3` | `1.84e-14` | `0.273 → 0.672 → 0.889` | `0.241 → 0.671 → 0.7517` | `3.241 → 1.485 → 0.951` | `0.7500` |
| 3D $SU(3)$ | `9.0` | `1 → 2 → 3` | `1.43e-14` | `0.334 → 0.766 → 0.950` | `0.315 → 0.823 → 0.8861` | `2.828 → 1.402 → 0.982` | `0.8889` |
| **3D $SU(4)$** | **`16.0`** | **`1 → 2 → 3`** | **`1.49e-14`** | `0.352 → 0.774 → 0.944` | **`0.339 → 0.860 → 0.9350`** | `2.735 → 1.436 → 1.049` | **`0.9375`** |

Two sharp empirical observations emerge:
1. **No abelianization under blocking:** At weak coupling (4D $SU(4)$, $\beta = 20$, matching 1-loop equipartition `15/80 = 0.1875`), blocking $R = 1 \to 2$ amplifies the 6-face non-Abelian commutator $C(R)$ by **`3.76×`** (matching 4D $SU(3)$ at equal 't Hooft coupling $\lambda = N^2/\beta \approx 0.8$ to three digits!), and in 3D $R = 1 \to 2 \to 3$ drives $C(R)$ straight to the exact Haar non-Abelian ceiling $1 - 1/N^2$ (`0.7517` vs `0.7500`, `0.8861` vs `0.8889`, `0.9350` vs `0.9375`), while $U(1)$ stays identically `0`.
2. **Honest Falsification Guardrail (Part 3 of `gauge-tensor-geometry.txt`):** Computing the 3-leg injective norm on the **outer spin-label** tensor $C_{j_1, j_2, j_3}$ of the exact Kogut–Susskind eigenstates gives *higher* excess for massless $U(1)$ (`Ex3 = 0.492`) than for $SU(2)$ (`Ex3 = 0.112`), because Abelian charge conservation $n_1 + n_2 + n_3 = 0$ already generates ordinary massless Gaussian momentum entanglement. Thus **GTG must operate on the internal non-Abelian color-matrix tensor $\hat{C}_{k, d_\lambda}$ and interlocking color-orientation noncommutation—never on outer charge-label entanglement.**

---

## 5. Honest Boundaries

- **What is unconditionally proved in Lean 4:** The exact Strassen cyclic Bianchi tensor laws ($\|\hat{C}_{k,d}\|_{\mathrm{inj}} = d^{-k/2}$, local gauge-frame invariance, Kronecker multiplicativity, irreducible multi-leg excess $(k-2)\log d$, face-gluing additivity), the exact multi-scale 3D cube non-Abelian Bianchi identity `cube_bianchi_identity`, and the complete $K$-interlocking Bianchi frustration theorem ($r_{\mathrm{Bianchi}}(m, N) \to \frac{1}{2m+1} \to 0$ as $m \to \infty$ for all $N \ge 4$).
- **What remains open:** Turning the empirical weak-coupling amplification of blocked non-Abelian color noncommutation $C(R, \beta)$ and interlocking Bianchi frustration into a rigorous, volume-uniform analytical proof of the vacuum-convexity deficit ceiling $V_{\mathrm{conv}} \le \frac{C_A}{4} + \frac{\mathcal{B}}{\kappa M_1} - \frac{\delta}{\kappa}$ as $\beta \to \infty$ (Piece 1).
