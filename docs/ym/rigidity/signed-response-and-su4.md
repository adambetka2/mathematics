# 4D $SU(4)$ Local Quantum Rigidity, Signed Four-Slice Response, and the Continuum Renormalization Obstruction

> **Continuation of Astra's program ([entropy.md](../entropy.md))** within the 4D $SU(N)$ quantum rigidity and flexibility framework ([Master Treatise](../quantum-rigidity.md)). Every theorem below is formally verified in Lean 4 across three new modules—[su4_local_rigidity.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/su4_local_rigidity.lean), [signed_response.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/signed_response.lean), and [continuum_obstruction.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/continuum_obstruction.lean)—adding **39 audited theorem roots** (**129 total** in `./verify.sh quantum-rigidity`, all accepted by all four independent kernels with standard axioms only) while keeping Astra's [ym-entropy](../../../ym/lean/ym_mass_gap/entropy.lean) target (**17 roots**) untouched and green. Deterministic numerical checks are recorded in [astra_continuation_verify.py](../../../ym/experiments/astra_continuation_verify.py) and [astra-continuation.txt](../../../ym/data/astra-continuation.txt).

---

## 1. Overview: What Astra Proved, What Remained on Paper, and What Is New

In [Color prediction, transport and thermal energy](../entropy.md) (`ym-entropy`, 17 Lean roots), Astra established local non-Abelian quantum rigidity directly in the four-dimensional $SU(2)$ Wilson Haar–Gibbs measure without assuming a mass gap or using any continuum construction:

- **Prediction–noncommutation tradeoff (Eq. 1)**: $\mathbb{E}|v|^2 \le 2 D_\beta\,\mathbb{E}|p \times v|^2 + (2 D_\beta + 2)\,\mathbb{E}|v - a|^2$, with $D_\beta = 1 + 3(1 + 6\beta)(2 + 4e)$.
- **Gauge-invariant commutator floor (Eq. 2)**: $12\,\mathbb{E}[W] \le D_\beta^2\,\mathbb{E}[W(1 - \frac{1}{2}\operatorname{Tr}(PQP^{-1}Q^{-1}))]$.
- **Spatial low-energy form**: $6\,\mathbb{E}[H^2] \le D_\beta^2\,\mathbb{E}[M_s F^2 + 2(H - F)^2]$.

Four major parts of Astra's analysis remained on paper or specific to $SU(2)$:
1. Extending local Wilson-measure quantum rigidity beyond $SU(2)$ to **4D $SU(4)$ ("4SU")** (and formalizing Astra's §7 infinite-time transfer low-energy band floor);
2. Formalizing the **§5 signed four-slice response identity (Eq. 3)** and establishing its exact bridge to continuous-time vacuum geometry;
3. Formalizing the **§6 two-well slow scalar mode counterexample** on $SU(2)^4$ and identifying the group-theoretic mechanism behind the response sign flip across $SU(2)$, $SU(3)$, and $SU(4)$;
4. Formalizing the **§8 bounded-covariance continuum renormalization obstruction** ($C(u) = o(u^{-2})$) and clarifying how multiplicative renormalization invariance resolves it for reciprocal rigidity ratios.

This note completes all four items in Lean 4 and isolates four structural results:

| Discovery | Mathematical Statement | Lean 4 Theorem |
|---|---|---|
| **Concrete 4D $SU(4)$ Local Quantum Rigidity** | Exact 15-element Pauli-tensor involutory family $E_\alpha = i(\sigma_a \otimes \sigma_b) \in SU(4)$ yields $240\,\mathbb{E}[W] \le (D_\beta^{(4)})^2\mathbb{E}[W M_4]$ and $120\,\mathbb{E}[H^2] \le (D_\beta^{(4)})^2\mathbb{E}[M_s^{(4)} F^2 + 2(H-F)^2]$ on the concrete 4D $SU(4)$ Wilson measure (`D_β^(4) = 1 + 15(1+6β)(2+4e)`). | `su4_prediction_rigidity`, `su4_weighted_loop_floor`, `su4_spatial_form` |
| **Discrete-to-Continuum Bochner Unification** | In the continuous-time limit $h \downarrow 0$ of $P_h = e^{-hH}$ on $Hf = Ef$, Astra's rescaled signed response satisfies $\frac{1}{2h}\mathbb{E}[r_h^2 S_X \cdot u(Y)] \to -V_{\mathrm{vac}}(f) = -\big(E\|Df\|^2 - \mathrm{Bend}(f) - \frac{C_A}{4}\kappa\|Df\|^2\big)$. | `signed_response_continuous_time_bochner_limit` |
| **Fundamental 1-Well vs. Adjoint $N$-Well Center Mechanism** | Astra's sign-flipping potential $s(1 - z^2)$ is the adjoint $PSU(2) = SU(2)/\mathbb{Z}_2$ action (2 degenerate center wells), whereas fundamental Wilson $s(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U)$ has a unique well at $I_N$ for every $SU(N)$ ($N \ge 2$). Verified numerically on $SU(2)$ and $SU(3)$ ($\lambda_1/\lambda_0 = 0.0352$ vs. $0.9915$). | `suN_fundamental_unique_center_well`, `suN_adjoint_degenerate_center_wells`, `two_well_slow_mode_rayleigh_bound` |
| **Bounded-Covariance Obstruction & Reciprocal-Ratio Resolution** | Reflection-positive bounded radial covariances with $C(u) = o(u^{-2})$ force $K_f \equiv K_f(0)$ (and $K_f \equiv 0$ under clustering); contrapositively, nontrivial continuum fields force divergent field renormalization, while `rescaleSpectrum` ($\mu \mapsto Z\mu$) leaves $M(t)$, $\operatorname{Var}_t(H)$, $\Phi(t)$, $c_{\inf}(y_t)$, and $\int_T^u \Phi$ identically invariant. | `bounded_covariance_renormalization_obstruction`, `nontrivial_continuum_forces_divergent_covariance`, `renormalization_invariance_of_reciprocal_ratios` |

---

## 2. Concrete 4D $SU(4)$ Local Quantum Rigidity (`su4_local_rigidity.lean`)

### 2.1 Why the 15 Pauli-Tensor Matrices Solve $SU(4)$ Directly

For $SU(2)$, Astra used the 3 imaginary unit quaternions $i, j, k \in SU(2)$ because each satisfies $e_\alpha^\dagger = -e_\alpha$, $e_\alpha^2 = -I_2$, and $\exp(s e_\alpha) = \cos s\,I_2 + \sin s\,e_\alpha \in SU(2)$. A naive Gell-Mann basis of $\mathfrak{su}(N)$ does **not** have $T_\alpha^2 = -I_N$ (so $\exp(s T_\alpha)$ is not linear in $(\cos s, \sin s)$).

In **$SU(4)$** (and every $SU(2^k)$), however, the **$15$ non-identity Pauli-tensor matrices**

$$E_\alpha := i\,(\sigma_a \otimes \sigma_b), \qquad (a, b) \in \{0, 1, 2, 3\}^2 \setminus \{(0, 0)\}, \quad \alpha \in \{0, \dots, 14\},$$

satisfy **every** geometric property of the quaternions simultaneously:

1. **Skew-Hermitian, traceless, and involutory**: $E_\alpha^\dagger = -E_\alpha$, $\operatorname{Tr}(E_\alpha) = 0$, $E_\alpha^2 = -I_4$ (`su4InvMat_skewHerm`, `su4InvMat_trace`, `su4InvMat_sq`).
2. **Inside $SU(4)$ with exact trigonometric geodesics**: $\det(E_\alpha) = 1$, and for every $s \in \mathbb{R}$,
   $$R_\alpha(s) := \cos s \cdot I_4 + \sin s \cdot E_\alpha \in SU(4), \qquad \det R_\alpha(s) = (\cos^2 s + \sin^2 s)^2 = 1$$
   (`su4RotPathMat_unitary`, `su4RotPathMat_det`, `su4Inv`, `su4RotPath`).
3. **Exact Master Schur Completeness (`pauli4_schur_trace`)**: Writing $P_{ab} := \sigma_a \otimes \sigma_b$, the 16 Hermitian matrices satisfy $\sum_{a,b} (P_{ab})_{ij} (P_{ab})_{sr} = 4\,\delta_{ir}\delta_{js}$, yielding for **arbitrary** $X, Y \in M_4(\mathbb{C})$:
   $$\sum_{a,b=0}^3 \operatorname{Tr}(P_{ab} X P_{ab} Y) = 4\,\operatorname{Tr}(X)\,\operatorname{Tr}(Y).$$

### 2.2 Exact $SU(4)$ Parseval & Commutator Identities

Let $\|A\|_{\mathrm{HS}}^2 := \operatorname{Tr}(A^\dagger A)$, $V_{\mathrm{tl}} := V - \frac{\operatorname{Tr} V}{4} I_4$, and

$$M_4(P, Q) := 1 - \frac{1}{4}\operatorname{Re}\operatorname{Tr}(P Q P^{-1} Q^{-1}).$$

From `pauli4_schur_trace`, three exact identities follow without approximation:

1. **Traceless Parseval identity (`su4_traceless_sum`)**: For every unitary $Q \in U(4)$,
   $$\|Q_{\mathrm{tl}}\|_{\mathrm{HS}}^2 + \sum_{\alpha=1}^{15} \|(E_\alpha Q)_{\mathrm{tl}}\|_{\mathrm{HS}}^2 = 60.$$
2. **Commutator Parseval identity (`su4_comm_sum`)**: For every unitary $P \in U(4)$ and every $V \in M_4(\mathbb{C})$,
   $$\|[P, V]\|_{\mathrm{HS}}^2 + \sum_{\alpha=1}^{15} \|[E_\alpha P, V]\|_{\mathrm{HS}}^2 = 32\,\|V_{\mathrm{tl}}\|_{\mathrm{HS}}^2.$$
3. **Commutator–Hilbert–Schmidt identity (`su4_commutator_eq_hs`, `su4CommObs_range`)**: For all $P, Q \in SU(4)$,
   $$M_4(P, Q) = \frac{1}{8}\|[P, Q]\|_{\mathrm{HS}}^2 \in [0, 2].$$

### 2.3 Concrete 4D $SU(4)$ Wilson Measure and Main Theorems

On the concrete 4-torus $(\mathbb{Z}/L\mathbb{Z})^3 \times (\mathbb{Z}/T\mathbb{Z})$ ($L, T \ge 2$), we construct `SU4` as a compact, second-countable, Borel topological group with normalized Haar probability measure `haarSU4`, product Haar measure `configHaar4SU4 L T`, and 4D Wilson Gibbs expectation `wilsonExpect4SU4 L T β` with action

$$S_W^{(4)}(\beta, U) = \beta \sum_{x} \sum_{\mu < \nu} \frac{1}{4}\operatorname{Re}\operatorname{Tr}\big(U_p(x, \mu, \nu)\big).$$

Because every link $e$ in 4D participates in 6 plaquettes and every unitary $U \in SU(4)$ satisfies $|\frac{1}{4}\operatorname{Re}\operatorname{Tr}(U)| \le 1$, the single-link staple pairing satisfies $\frac{1}{4}\operatorname{Re}\operatorname{Tr}(U_e H_e^\dagger) \le 6$ (`linkPlaqSum4SU4_le_six`). Rotating $U_e \mapsto R_\alpha(s) U_e$ changes the action linearly in $(\cos s, \sin s)$ (`wilsonAction4SU4_singleLinkMul`), so choosing the favorable sign $s \in \{+t, -t\}$ with $6\beta(1 - \cos t) \le 1$ incurs at most $1$ unit of action (`su4_favorable`)—the **exact same $6\beta$ dependence** as $SU(2)$! Averaging over all 15 directions gives the exact loss factor

$$D_\beta^{(4)} := 1 + 15(1 + 6\beta)(2 + 4e)$$

and proves the complete 4D $SU(4)$ local quantum rigidity suite:

- **Theorem 1 (`su4_prediction_rigidity`)**: For any continuous color field $V : \mathrm{Config}_4^{(4)} \to M_4(\mathbb{C})$ and any continuous predictor $A$ blind to link $(x, 0)$,
  $$\mathbb{E}\|V_{\mathrm{tl}}\|_{\mathrm{HS}}^2 \le \frac{D_\beta^{(4)}}{8}\,\mathbb{E}\|[P, V]\|_{\mathrm{HS}}^2 + \left(\frac{D_\beta^{(4)}}{2} + 2\right)\mathbb{E}\|(V - A)_{\mathrm{tl}}\|_{\mathrm{HS}}^2.$$
- **Theorem 2 (`su4_weighted_loop_floor`)**: For any two loops $P, Q$ with separate leading links $e, f$ and any nonnegative continuous weight $W$ blind to $e, f$,
  $$240\,\mathbb{E}[W] \le \big(D_\beta^{(4)}\big)^2\,\mathbb{E}\big[W\,M_4(P, Q)\big]$$
  (exact factor $240 = \frac{32 \times 60}{8}$, compared with $12 = \frac{2 \times 6}{1}$ for $SU(2)$).
- **Theorem 3 (`su4_spatial_form`)**: For spatial faces $P = U_{01}(x)$, $Q = U_{21}(x)$ and any continuous observables $F, H$ with $H$ blind to $(x, 0)$ and $(x, 2)$,
  $$120\,\mathbb{E}[H^2] \le \big(D_\beta^{(4)}\big)^2\,\mathbb{E}\big[M_s^{(4)}(x)\,F^2 + 2(H - F)^2\big].$$
- **Theorem 4 (`low_energy_band_commutator_floor`, `low_energy_band_noncommutation_lower_bound`, Astra §7)**: Under infinite-time stationary transfer $\mathbb{E}[(H - F)^2] = 2\langle f, (I - T)f \rangle$, every state $f$ obeys
  $$\langle f, M_s f \rangle + 4\langle f, (I - T) f \rangle \ge \frac{c_N}{\big(D_\beta^{(N)}\big)^2}\|f\|^2, \qquad (c_2 = 6,\; c_4 = 120).$$
  On any low-energy spectral band $\langle f, (I - T)f \rangle \le \varepsilon \|f\|^2$ with $\varepsilon < \frac{c_N}{4(D_\beta^{(N)})^2}$, every nonzero excitation satisfies $\langle f, M_s f \rangle \ge \big(\frac{c_N}{(D_\beta^{(N)})^2} - 4\varepsilon\big)\|f\|^2 > 0$, excluding soft modes supported on locally commuting plaquettes.

---

## 3. Signed Four-Slice Response & Continuous-Time Bochner Unification (`signed_response.lean`)

### 3.1 General-Index Signed Response Identity (Astra §5, Eq. 3)

On an arbitrary finite-dimensional derivation index $\iota$ (covering $SU(2)$, $SU(3)$, $SU(4)$, all $SU(N)$, and arbitrary finite spatial lattices), let $g = P f$, $r(X, Y) = f(Y) - g(X)$, $u = D \log a$, and $S_X = u(X) + D_X B(X, Y)$. From shift-invariance of $B$ ($Dg = P Df + \mathbb{E}[r\,u(Y) \mid X]$) and joint-density integration by parts ($\mathbb{E}_2[-2 r Dg_a u_a(Y)] = -\mathbb{E}_2[r^2 S_{X,a} u_a(Y)]$), we formalize:

1. **Signed two-slice identity (`SignedTwoSlice.signed_two_slice_response_identity`)**:
   $$\|Dg\|^2 = \langle Dg, P Df \rangle + \frac{1}{2}\,\mathbb{E}_2\big[r^2\,S_X \cdot u(Y)\big].$$
2. **Four-slice local representation (`SignedTwoSlice.signed_four_slice_local_representation`)**: Under conditional independence of past $Z$ and future $W$ given $(X, Y)$ with $\mathbb{E}[A_X \mid X, Y] = S_X$ and $\mathbb{E}[A_Y^+ \mid X, Y] = u(Y)$,
   $$\|Dg\|^2 = \langle Dg, P Df \rangle + \frac{1}{2}\,\mathbb{E}_4\big[r(X, Y)^2\,A_X(Z, X, Y) \cdot A_Y^+(Y, W)\big].$$
3. **Exact link-by-link $f(Y)^2$ cancellation (`SignedTwoSlice.signed_fY_sq_exact_cancellation`)**: Since $\mathbb{E}[S_{X,a} \mid Y] = 0$, the $f(Y)^2$ term cancels identically per index $a \in \iota$, leaving only $\mathbb{E}_2[(g(X)^2 - 2 f(Y) g(X)) S_{X,a} u_a(Y)]$.
4. **Eigenvalue decomposition & falsifiable gap threshold (`eigenvalue_signed_response_formula`, `nonpositive_response_implies_color_gap`, `falsifiable_response_threshold`)**: For any eigenfunction $Dg = \lambda Df$ with $\lambda > 0$ and $\|Df\|^2 > 0$,
   $$\lambda = \frac{\langle Df, P Df \rangle}{\|Df\|^2} + \frac{\mathbb{E}_2[r^2\,S_X \cdot u(Y)]}{2\lambda\,\|Df\|^2}.$$
   - If the signed response is **nonpositive** ($\le 0$), then **$\lambda \le \lambda_{\mathrm{color}}$** immediately inherits the color-transport contraction gap.
   - Under the charged bound $\langle Df, P Df \rangle \le \frac{6t}{6t+4}\|Df\|^2$, any excitation must supply $\frac{\mathbb{E}_2[r^2 S_X \cdot u(Y)]}{2\lambda\|Df\|^2} \ge \lambda - \frac{6t}{6t+4}$.

### 3.2 Exact Gaussian Negative Response & Continuous-Time Bochner Limit

Why does the signed response appear with its exact sign, and how does it connect to our continuous-time Bakry–Émery–Bochner vacuum rearrangement balance?

- **Exact Gaussian Negative-Response Theorem (`gaussian_chain_exact_negative_response`)**: On the reversible Gaussian chain $\pi(x, y) \propto \exp\!\big(-\frac{\alpha}{2}(x^2 + y^2) - \frac{t}{2}(x - y)^2\big)$ ($\alpha > 0, t > 0$), for $f(x) = x$ with $\lambda = \frac{t}{\alpha + t}$ and $\sigma_r^2 = \frac{1}{\alpha + t}$, exact fourth-moment evaluation yields
  $$\frac{1}{2}\,\mathbb{E}\big[r^2\,S_X\,u(Y)\big] = -\frac{\alpha t}{(\alpha + t)^2} = -\lambda(1 - \lambda) < 0.$$
  Gaussian/harmonic confinement always produces a **strictly negative** signed response.

- **Exact Continuous-Time Bochner Unification (`signed_response_continuous_time_bochner_limit`)**: Let $P_h = e^{-h H}$ act on an eigenfunction $H f = E f$ with gradient energy $G := \|Df\|^2 > 0$ and short-time color-transport expansion $\langle Df, P_h Df \rangle = G - h\big(\mathrm{Bend}(f) + \frac{C_A}{4}\kappa G\big) + o(h)$. Then as $h \downarrow 0$:
  $$\frac{1}{2h}\,\mathbb{E}\big[r_h^2\,S_X \cdot u(Y)\big] = \frac{\|D(P_h f)\|^2 - \langle D(P_h f), P_h Df \rangle}{h} \xrightarrow{h \downarrow 0} -\Big(E G - \mathrm{Bend}(f) - \frac{C_A}{4}\kappa G\Big) = -V_{\mathrm{vac}}(f).$$

This establishes an **exact dictionary** between Astra's discrete-time signed four-slice response and our continuous-time vacuum rearrangement potential (`general_vacuum.lean`):

| Regime | Discrete Signed Response $\frac{1}{2}\mathbb{E}[r^2 S_X \cdot u(Y)]$ | Continuous-Time Vacuum Potential $V_{\mathrm{vac}}(f)$ | Physical Mechanism |
|---|---|---|---|
| **Confining / single-well** | $\le 0$ (strictly negative for Gaussian & single-well Wilson) | $\ge 0$ | Vacuum does not cancel curvature/transport cost; $E \ge \frac{C_A}{4}\kappa + \mathrm{Bend}/\|Df\|^2$ |
| **Vacuum rearrangement / tunneling** | $> 0$ (buys back color-transport loss) | $< 0$ (diverges as $-\frac{C_A}{8}\kappa_n M_n$ in continuum YM!) | Vacuum cancels part or all of transport/Ricci cost; mass gap depends on the *residual* after cancellation |

---

## 4. The Two-Well Slow Scalar Mode Counterexample and the $SU(N)$ Center-Well Mechanism

### 4.1 Full Lean 4 Proof of Astra's §6 $SU(2)$ Counterexample

In §6 of [entropy.md](../entropy.md), Astra constructed the two-well kernel on $SU(2)^4$,

$$K_t(x, y) = \exp\!\left[-t\left(D(x, y) + 1 - \frac{z(x)^2 + z(y)^2}{2}\right)\right], \qquad D(x, y) = \frac{1}{2}\sum_{j=0}^3 |x_j - y_j|^2, \quad z(x) = (x_0 x_1 x_2 x_3)_0,$$

to show that keeping the temporal link-force bound intact does **not** prevent a slow gauge-invariant scalar excitation if the spatial potential has two degenerate wells. Every analytic step of Astra's variational argument is now formally verified in [signed_response.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/signed_response.lean):

1. **Four-link chord telescoping (`su2_four_link_holonomy_chord_bound`, `su2_four_link_chord_telescoping`)**:
   $$|z(x) - z(y)|^2 \le |P(x) - P(y)|^2 \le 8\,D(x, y).$$
2. **Opposite-sign barrier (`two_well_opposite_sign_barrier`)**: Whenever $z(x)\,z(y) \le 0$,
   $$z(x)^2 + z(y)^2 \le 8\,D(x, y), \qquad D(x, y) + 1 - \frac{z(x)^2 + z(y)^2}{2} \ge \frac{1}{4}.$$
3. **Identity-cap exponent bound (`two_well_identity_cap_exponent`)**: When every link of $x$ and $y$ lies within chord distance $1/16$ of $1 \in SU(2)$,
   $$D(x, y) \le \frac{1}{32}, \qquad 1 - z(x)^2 \le \frac{1}{16}, \qquad D(x, y) + 1 - \frac{z(x)^2 + z(y)^2}{2} \le \frac{3}{32}.$$
4. **Exponentially slow scalar mode (`two_well_slow_mode_rayleigh_bound`)**: Combining $\lambda_0 \ge m\,e^{-3t/32}$ ($m > 0$ the Haar mass of the $1/16$-cap) with the cross-sign Rayleigh loss $\lambda_0 - \lambda_{\mathrm{scalar}} \le 2 e^{-t/4}$ yields
   $$\frac{\lambda_{\mathrm{scalar}}}{\lambda_0} \ge 1 - 2 m^{-1} e^{-5 t / 32}.$$

### 4.2 Why the Sign Flipped: Fundamental Wilson (1-Well) vs. Adjoint $PSU(N)$ ($N$-Well)

Inspecting Astra's two potentials reveals their exact group-theoretic meaning across **every $SU(N)$ ($N \ge 2$)**:

- **Fundamental Wilson potential**: $V_{\mathrm{fund}}(U) = s\big(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U\big)$. On the center $\mathbb{Z}_N = \{\omega_N^k I_N : 0 \le k < N\}$, $1 - \operatorname{Re}(\omega_N^k) = 1 - \cos(2\pi k/N)$ vanishes **uniquely** at $k = 0$ ($I_N$) and is strictly positive on all $N - 1$ nontrivial center elements (`suN_fundamental_unique_center_well`).
- **Adjoint $PSU(N) = SU(N)/\mathbb{Z}_N$ potential**: $V_{\mathrm{adj}}(U) = s\big(1 - \frac{1}{N^2}|\operatorname{Tr} U|^2\big)$. For $SU(2)$, this is literally Astra's $s(1 - z^2)$! On the center $\mathbb{Z}_N$, $1 - |\omega_N^k|^2 \equiv 0$ vanishes identically on **all $N$ center elements** (`suN_adjoint_degenerate_center_wells`), creating $N$ degenerate center wells whose instanton tunneling produces a slow scalar mode with **positive** signed response!

Deterministic character-quadrature tests in [astra_continuation_verify.py](../../../ym/experiments/astra_continuation_verify.py) ([astra-continuation.txt](../../../ym/data/astra-continuation.txt)) confirm this mechanism across $SU(2)$, $SU(3)$, and $SU(4)$:

| Group | Potential | $(t, s)$ | Transfer Ratio $\lambda_1/\lambda_0$ | Transport / $\|Dg\|^2$ | Signed Response / $\|Dg\|^2$ |
|---|---|---|---:|---:|---:|
| $SU(2)$ ($\mathbb{Z}_2$) | Fund Wilson 1-well ($1 - z$) | $(6, 2)$ | $0.153993$ | $+1.59018$ | $-0.59018$ |
| $SU(2)$ ($\mathbb{Z}_2$) | Fund Wilson 1-well ($1 - z$) | $(10, 4)$ | $0.109295$ | $+2.44297$ | $-1.44297$ |
| $SU(2)$ ($\mathbb{Z}_2$) | Fund Wilson 1-well ($1 - z$) | $(12, 12)$ | $0.031866$ | $+4.81087$ | $-3.81087$ |
| $SU(2)$ ($\mathbb{Z}_2$) | Adj $PSU(2)$ 2-well ($1 - z^2$) | $(6, 2)$ | $0.535076$ | $+0.49174$ | $+0.50826$ |
| $SU(2)$ ($\mathbb{Z}_2$) | Adj $PSU(2)$ 2-well ($1 - z^2$) | $(10, 4)$ | $0.938828$ | $+0.20118$ | $+0.79882$ |
| $SU(2)$ ($\mathbb{Z}_2$) | Adj $PSU(2)$ 2-well ($1 - z^2$) | $(12, 12)$ | $0.998766$ | $+0.03627$ | $+0.96373$ |
| $SU(3)$ ($\mathbb{Z}_3$) | Fund Wilson 1-well ($1 - \operatorname{Re} w$) | $(12, 10)$ | $0.052110$ | (bare $0.210901$) | Single-well gapped |
| $SU(3)$ ($\mathbb{Z}_3$) | Fund Wilson 1-well ($1 - \operatorname{Re} w$) | $(16, 16)$ | $0.035156$ | (bare $0.325567$) | Single-well gapped |
| $SU(3)$ ($\mathbb{Z}_3$) | Adj $PSU(3)$ 3-well ($1 - |w|^2$) | $(12, 10)$ | $0.803151$ | (bare $0.210901$) | 3-well tunneling |
| $SU(3)$ ($\mathbb{Z}_3$) | Adj $PSU(3)$ 3-well ($1 - |w|^2$) | $(16, 16)$ | $0.991460$ | (bare $0.325567$) | 3-well tunneling |

*(For $SU(4)$ on $\mathbb{Z}_4 = \{1, i, -1, -i\}$, fundamental $1 - \operatorname{Re}(w) = (0, 1, 2, 1)$ has a unique minimum at $I_4$, while adjoint $1 - |w|^2 = (0, 0, 0, 0)$ has $4$ degenerate center wells.)*

> **Critical physical caution (preserving Astra's honesty).** On a **single** spatial face, fundamental Wilson has a unique well and strictly negative signed response. In the **4D infinite-volume** Wilson theory as $\beta \to \infty$, however, we already proved (`GeneralSplit.vacuum_negative`, `joint_thermal_vacuum_rigidity`) that the continuous-time vacuum potential $V_{\mathrm{vac},n}$ **must** turn strictly negative ($< -\frac{C_A}{8}\kappa_n M_n$) to cancel the divergent link Ricci curvature—meaning the 4D multi-plaquette signed response **must** turn positive at weak coupling via collective orientation rearrangement! The true dynamical question is therefore **not** whether the signed response stays negative in 4D, but how much $O(1)$ residual cost survives after collective vacuum cancellation in physical units.

---

## 5. Bounded-Covariance Continuum Renormalization Obstruction & Resolution (`continuum_obstruction.lean`)

### 5.1 Full Lean 4 Formalization of Astra's §8 Obstruction

In §8 of [entropy.md](../entropy.md), Astra proved on paper that keeping the local commutator density $b^2 \bar M$ of order $1$ under refinement cannot produce a nontrivial Euclidean scalar field once rotation invariance and clustering hold. We now have the complete chain verified in Lean 4:

1. **Reflection-positivity midpoint convexity ⇒ convexity (`convexOn_Ici_of_continuous_midpoint`)**: Any function $K$ continuous on $[0, \infty)$ obeying $2 K((s+t)/2) \le K(s) + K(t)$ (from reflection positivity of two narrow time smearings) is convex on $[0, \infty)$ (proved via dyadic induction).
2. **Zero-slope convex rigidity (`convex_bounded_above_antitoneOn`, `convex_bounded_zero_right_deriv_const`, `convex_bounded_zero_right_deriv_clustering_zero`)**: Any convex, bounded-above function $K$ on $[0, \infty)$ is antitone; if in addition $(K(t) - K(0))/t \to 0$ as $t \downarrow 0$, then $K(t) = K(0)$ for all $t \ge 0$, and clustering ($K(t) \to 0$ as $t \to \infty$) forces $K(t) = 0$ identically!
3. **Sharp $o(u^{-2})$ 4D spherical correlator estimate (`sphericalKernel_pointwise_diff`, `sphericalCorrelator_diff_o_t_of_o_inv_sq`)**: For any bounded Lipschitz radial test weight $H$ supported on $[0, R]$ and any radial covariance $C$ bounded away from $0$ with $u^2 C(u) \to 0$ as $u \downarrow 0$, define
   $$K_{H, C}(t) := 4\pi \int_t^R u\sqrt{u^2 - t^2}\,H\!\left(\sqrt{u^2 - t^2}\right) C(u)\,du \qquad (0 \le t \le R).$$
   Using the exact pointwise cancellation $u\big|\sqrt{u^2 - t^2} H(\sqrt{u^2 - t^2}) - u H(u)\big| \le (M_H + L_H R)\,t^2$ and $\int_t^\delta u^{-2}\,du = t^{-1} - \delta^{-1} \le t^{-1}$, we prove $(K_{H,C}(t) - K_{H,C}(0))/t \to 0$ as $t \downarrow 0$.
4. **Main Obstruction & Contrapositive (`bounded_covariance_renormalization_obstruction`, `nontrivial_continuum_forces_divergent_covariance`)**: Combining (1)–(3), any reflection-positive, bounded, clustering, rotation-invariant 4D radial correlator with $K_{H,C}(0) \ne 0$ **cannot** have $u^2 C(u) \to 0$ as $u \downarrow 0$—in particular it cannot have a bounded covariance density! Thus keeping $b^2 \bar M$ bounded loses the connected scalar signal; extracting a nontrivial continuum scalar field requires centering first and applying divergent multiplicative field renormalization $Z_a \to \infty$.

### 5.2 Resolution via Multiplicative Renormalization Invariance of Reciprocal Rigidity Ratios

In Astra's §8 remark: *"A comparison of ratios at separated times cancels a common field normalization, but proving that the ratios describe a nonzero continuum field still requires independent control of their scale."* Our theorem `renormalization_invariance_of_reciprocal_ratios` formalizes the exact half of this mechanism for the reciprocal rigidity framework:

For **any** spectral detector $S : \mathrm{Bending.Spectrum}$ and **any** positive multiplicative field renormalization $Z > 0$, define the rescaled detector $S_Z$ (`rescaleSpectrum S hZ`) by $\mu_Z := Z \cdot \mu$. Then for every $t, T, u \in \mathbb{R}$:

$$D_Z(t) = Z\,D(t), \qquad N_Z(t) = Z\,N(t), \qquad D_{2,Z}(t) = Z\,D_2(t),$$

whereas **every dimensionless and reciprocal rigidity observable is identically invariant**:

$$M_Z(t) = M(t), \qquad \operatorname{Var}_{t, Z}(H) = \operatorname{Var}_t(H), \qquad \Phi_Z(t) = \Phi(t), \qquad c_{\inf, Z}(y_t) = c_{\inf}(y_t), \qquad \int_T^u \Phi_Z(s)\,ds = \int_T^u \Phi(s)\,ds.$$

Consequently, once a centered separated-time correlation function exists and is nonzero in the continuum limit (an independent constructive step, highlighted honestly in §9 of the [Master Treatise](../quantum-rigidity.md)), **its multiplicative field renormalization $Z_a$ drops out identically from the reciprocal mass-gap integral $\Gamma = \big(1/M(T) + \int_T^\infty \Phi(t)\,dt\big)^{-1}$**.

---

## 6. Verification Summary

| Check | Result |
|---|---|
| `./verify.sh quantum-rigidity` (expanded 9-module suite) | **PASSED** — **129 theorem roots** (39 new + 90 existing), 129-to-129 statement audit bijection, **51,041 declarations** accepted by all 4 independent kernels (`Lean paranoid`, `con-leche`, `con-ron`, `Lean default`), standard axioms `{propext, Classical.choice, Quot.sound}` only, 0 warnings, 0 escape tokens |
| `./verify.sh ym-entropy` (Astra's original 4D $SU(2)$ suite) | **PASSED** — **17 theorem roots**, **48,719 declarations** accepted by all 4 independent kernels, untouched and green |
| `uv run python -B ym/experiments/astra_continuation_verify.py` | **PASSED** — output archived in [astra-continuation.txt](../../../ym/data/astra-continuation.txt) ($SU(4)$ algebra error $\le 1.14 \times 10^{-13}$, Gaussian response error $\le 1.49 \times 10^{-16}$, $SU(2)$ signed response error $\le 5.2 \times 10^{-12}$, $SU(3)$ converged to 6 digits) |
