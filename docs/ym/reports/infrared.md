# Infrared structure of the pure 3+1-dimensional Yang–Mills vacuum

[Lean entry point](../../../ym/lean/ym_mass_gap/infrared.lean) · [Statement audit](../../../ym/lean/ym_mass_gap/infrared/statement_audit.lean) · [Axiom audit](../../../ym/lean/ym_mass_gap/infrared/audit.lean) · [Vacuum flexibility](../vacuum.md) · [Regulated vacuum](../response/vacuum.md)

We evaluate two pre-2020 proposals for the temporal-gauge vacuum wavefunctional $\Psi_0[A] = e^{-S[A]}$ of pure $3+1$-dimensional Yang–Mills theory, compare them on a fixed compact regulator and on explicit discriminating probes, and test whether either controls the signed vacuum Hessian term $\mathcal V = -2\kappa^2 \int \operatorname{Hess}\ell(\nabla f, \nabla f)\,d\rho$ required by `YMMassGap.Final.from_flexibility`.

## Conventions and limit order

- **Positive trace vs. anti-Hermitian matrices** ([`conventions.lean`](../../../ym/lean/ym_mass_gap/infrared/conventions.lean)): With Hermitian generators $t^a = \sigma_a/2$ ($\operatorname{Tr}(t^a t^b) = \frac12\delta^{ab}$) and Cornwall's anti-Hermitian generators $T^a = -it^a = \frac{1}{2i}\sigma_a$ (`arXiv:hep-th/0702054`, eqs. (4)–(5)), $A_i^{\mathrm{aH}} = -i A_i^{\mathrm{H}}$ and $G_{ij}^{\mathrm{aH}} = \partial_i A_j^{\mathrm{aH}} - \partial_j A_i^{\mathrm{aH}} + [A_i^{\mathrm{aH}}, A_j^{\mathrm{aH}}] = -i F_{ij}^{\mathrm{H}}$ where $F_{ij}^{\mathrm{H}} = \partial_i A_j^{\mathrm{H}} - \partial_j A_i^{\mathrm{H}} - i[A_i^{\mathrm{H}}, A_j^{\mathrm{H}}]$. Thus
  $$-\operatorname{Tr}\big[(G_{ij}^{\mathrm{aH}})^2\big] = +\operatorname{Tr}\big[(F_{ij}^{\mathrm{H}})^2\big] = \frac12\sum_a (F_{ij}^a)^2 \ge 0,$$
  and for any unitary $U \in SU(N)$, $J_i := U^\dagger(\partial_i U + A_i^{\mathrm{aH}} U)$ is gauge-invariant under $U \mapsto VU$, $A_i^{\mathrm{aH}} \mapsto V A_i^{\mathrm{aH}} V^\dagger + V\partial_i V^\dagger$ (`gnls_current_gauge_invariant`), anti-Hermitian, and satisfies $-\operatorname{Tr}(J_i^2) = \sum_{p,q}|J_{i,pq}|^2 \ge 0$ (`gnls_integrand_antiHerm_nonneg`).
- **Physical length convention and limit order**: Fix physical length unit $L$ (torus $\mathbb T^3_L$ or $\mathbb R^3$), spatial lattice spacing $a > 0$, momentum $k \in \frac{2\pi}{L}\mathbb Z^3 \setminus \{0\}$, and amplitude $\varepsilon > 0$ (or scaling parameter $\lambda > 0$).
  1. *Transverse $k \to 0$ probe*: remove the volume cutoff $L \to \infty$ (so $k \to 0$ is accessible and finite-volume Polyakov-loop wrapping terms vanish), take amplitude $\varepsilon \to 0$ to isolate the quadratic kernel $\omega(k) = \lim_{\varepsilon \to 0} W[A_{\varepsilon,k}]/\varepsilon^2$, then send $k \to 0^+$. (Fixed-cutoff lattice strong coupling keeps $a > 0$ fixed; the continuum test sends $a \to 0$ before $k \to 0$.)
  2. *Noncommuting scaling probe*: fix a smooth compactly supported noncommuting profile $A \in C_c^\infty(\mathbb R^3, \mathfrak{su}(2)^3)$ with nontrivial holonomy, ensure $L > \operatorname{diam}(\operatorname{supp} A)/\lambda$, and send $\lambda \to 0^+$ along $A_\lambda(x) = \lambda A(\lambda x)$.

---

## Regulated vacuum equations and charged-sector inversion

On a finite cubic spatial lattice with compact simple gauge group $G$ (adjoint Casimir $C_A$), product bi-invariant metric, and Hamiltonian $H = -\kappa\Delta + U_B$ ($\kappa > 0$), a smooth positive gauge-invariant ground state $\psi = e^\ell$ satisfies
$$-\kappa(\Delta\ell + |\nabla\ell|^2) + U_B = E_0,\qquad \kappa L(X\ell) = X U_B,\qquad (-\kappa L)(X^2\ell) = -X^2 U_B + 2\kappa|\nabla(X\ell)|^2$$
for every left-invariant (Killing) derivative $X$, where $L = \Delta + 2\nabla\ell \cdot \nabla$ (`killing_first_response`, `killing_second_response`).

1. **Unconditional charged-sector inversion** ([`regulated_vacuum.lean`](../../../ym/lean/ym_mass_gap/infrared/regulated_vacuum.lean)): Because $\ell$ is gauge-invariant, the single-link response vector $X_e \ell = (X_{e,a}\ell)_{a=1}^{d_G}$ transforms in the **adjoint representation** at the target vertex $v$ of link $e$. By Gauss's law at the 6-valent site (`SelfRotor.gauge`), $-\kappa L$ is unconditionally coercive on that charged sector with gap $\ge \kappa C_A / 6$ (`charged_site_coercivity`), with **zero assumption on the singlet gap**. Consequently:
   $$\|X_e \ell\|_{L^2(\rho)} \le \frac{6}{\kappa C_A}\|X_e U_B\|_{L^2(\rho)},\qquad \|\nabla(X_e\ell)\|_{L^2(\rho)} \le \frac{\sqrt{6}}{\kappa\sqrt{C_A}}\|X_e U_B\|_{L^2(\rho)}$$
   (`charged_response_bounds`), with Duhamel exponential tail $\le e^{-(\kappa/3)R}\|X_e\ell\|$ for $SU(2)$ (`charged_duhamel_tail`).
2. **Exact link-by-link second-variation virial bound**: Integrating $(-\kappa L)(\Delta_e\ell) = -\Delta_e U_B + 2\kappa\sum_a |\nabla(X_{e,a}\ell)|^2$ against $d\rho$ and splitting $X_\beta X_\alpha\ell$ orthogonally into symmetric Hessian plus commutator (`hessian_commutator_split`) yields, for the 3D cubic $SU(2)$ Wilson potential $U_B = \kappa b\sum_p(1 - P_p)$ at **every** $b \ge 0$ and **every** volume $N$:
   $$\sum_{a=1}^3 \int \|\operatorname{Hess}\ell(X_{e,a}, \cdot)\|^2\,d\rho + \frac12\int |\nabla_e\ell|^2\,d\rho = \frac{3}{8} b \sum_{p \ni e} \langle P_p\rangle_\rho \le \frac32 b,\qquad \int |\nabla_e\ell|^2\,d\rho \le \frac92 b$$
   (`virial_wilson_su2_bound`). This is volume-independent and matches the sharp weak-coupling scaling $O(b) = O(g_0^{-4})$.
3. **Singlet circularity and charged-vs-singlet separation**: Any bounded right inverse $R$ of $H - E_0$ on the centered singlet subspace with $\|R\| \le \delta^{-1}$ is **logically equivalent** to the Rayleigh spectral gap $\delta\|x\|^2 \le \langle x, (H-E_0)x\rangle$ (`singlet_inverse_iff_rayleigh_gap`). Conversely, `charged_gap_not_singlet_gap` exhibits an explicit two-sector Hilbert semigroup where every charged state decays at rate $e^{-Mt}$ ($M > 0$ arbitrary) while the centered singlet sector fails `HasContinuousGap` for every $\Delta > 0$. A postulated gluon mass (or the charged Casimir gap) gives **no** physical singlet threshold.

---

## Proposal 1: Greensite (1979) / Greensite–Olejník eq. (1)

- **Physics claim** (`arXiv:1310.6706`, eq. (1)): In temporal gauge, on long-wavelength configurations, $W[A] = -2\log|\Psi_0[A]/\Psi_0[0]|$ has leading term $\mu\int \operatorname{Tr}(F_{ij} F_{ij})\,d^3x$ with one physical $\mu$ independent of the test field.
- **Precision assumptions separated from the paper**:
  - *Admissible family*: either (i) small-amplitude, low-momentum probes ($\varepsilon \to 0$ before $k \to 0$, after $L \to \infty$), or (ii) gauge-covariantly scaled smooth profiles $A_\lambda(x) = \lambda A(\lambda x)$ as $\lambda \to 0^+$ (where amplitude and momentum vanish together so $F[A_\lambda] = \lambda^2 F[A](\lambda x)$ and higher local gauge-invariant operators scale as $O(\lambda^3)$).
  - *Short-range kernel regularity*: continuity and $C^2$ regularity at $k = 0$ (no $1/|k|^2$ pole) of the 2-, 3-, and 4-point kernels of $W[A]$.
- **Proved results** ([`greensite.lean`](../../../ym/lean/ym_mass_gap/infrared/greensite.lean)):
  1. *Free Abelian control refuted* (`greensite_refuted_free_abelian`): For free Maxwell ($\omega_{\mathrm{free}}(k) = |k|/g^2$), $\omega_{\mathrm{free}}(k)/k^2 \to +\infty$ and $W_{\mathrm{free}}[A_\lambda] = c_0 \lambda^0$ is incompatible with $\mu\lambda I_B + o(\lambda)$.
  2. *Fixed-amplitude long-wavelength refuted* (`greensite_fixed_amplitude_fails`): On constant noncommuting $SU(2)$ links $U_1(\alpha), U_2(\alpha)$, the exact plaquette weight is $1 - P_{12}(\alpha) = 2\sin^4(\alpha/2) < \alpha^4/8$ for all $\alpha > 0$, failing eq. (1) even at leading strong coupling $O(b)$.
  3. *Conditional continuum derivation via short-range Ward rigidity* (`short_range_transverse_vanishes_at_zero`, `short_range_c2_forces_magnetic_kernel`, `nonabelian_ward_single_mu`): Any gauge-invariant transverse isotropic 2-point kernel continuous at $k = 0$ satisfies $\omega(k) \to 0$ (no $O(|k|^0)$ mass term); $C^2$ regularity at $k = 0$ forces $K_{ij}(k) = \mu(|k|^2\delta_{ij} - k_i k_j) + o(|k|^2)$; and infinitesimal non-Abelian gauge invariance uniquely locks the Abelian quadratic, cubic, and non-Abelian quartic coefficients to ONE universal $\mu$.
  4. *Exact $SU(2)$ lattice strong-coupling derivation* (`su2_plaq_grad_inner`, `su2_strong_coupling_b2_coeff`, `su2_strong_coupling_b2_dispersion`): At $O(b)$ and $O(b^2)$ on the 3D cubic lattice, both non-Abelian constant fields ($\alpha \to 0$) and Abelian plane waves ($k \to 0$) yield the **exact same** coefficient $\mu_{\mathrm{lat}}(b) = \frac23 b + \frac{73}{702} b^2 + O(b^3)$, with negative $O(k^4)$ dispersion shift $-\frac{16}{351}(1-\cos k)b^2$.
- **Verdict on Proposal 1**: **Derived** at fixed lattice spacing in strong coupling ($O(b), O(b^2)$) on small-amplitude / $A_\lambda$-scaled probes, and **conditionally derived** in the continuum from short-range ($C^2$ at $k = 0$) Ward rigidity; **refuted** for free Abelian fields, fixed-amplitude ($O(1)$) non-Abelian long-wavelength fields, and as a $C^2$ proxy for $\mathcal V[f]$; **open** in the actual $3+1$D continuum Yang–Mills vacuum (proving existence, finite correlation length, and $0 < \mu_{\mathrm{phys}} < \infty$ as $a \to 0$ remains open).

---

## Proposal 2: Cornwall (2007) §IV.B, eqs. (41)–(43)

- **Physics claim** (`arXiv:hep-th/0702054`, eqs. (41)–(43)): Assuming a dynamically generated gluon mass $M$ entering $\Omega = \sqrt{M^2 - \nabla^2}$, gauge completion and a two-term infrared truncation produce in $2S$ an $O(M)$ gauged nonlinear sigma (GNLS) mass term plus an $O(1/M)$ Yang–Mills magnetic term, with a heuristic replacement $\sqrt{M^2 - \nabla^2} \to \frac{Z}{M}(M^2 - \nabla^2)$ fixing $m_3 = M$.
- **Proved results** ([`conventions.lean`](../../../ym/lean/ym_mass_gap/infrared/conventions.lean), [`cornwall.lean`](../../../ym/lean/ym_mass_gap/infrared/cornwall.lean)):
  1. *Strict inverse-mass expansion vs. $Z$-replacement*: Translating eqs. (41)–(42) to positive trace, the strict two-term expansion $2S_{\mathrm{strict}} = \frac{2M}{g^2}\mathcal J + \frac{1}{2Mg^2}\mathcal I_B$ forces $m_3 = \sqrt{2}\,M \ne M$ (`cornwall_strict_expansion_mass`) and leaves a positive $k^4/(4M^2)$ Abelian FSE residual (`cornwall_abelian_fse_defects`). The $Z$-replacement $2S_Z = \frac{2ZM}{g^2}\mathcal J + \frac{Z}{Mg^2}\mathcal I_B$ yields eqs. (43)–(44) ($m_3 = M$, `cornwall_Z_matching_eq43`, `cornwall_Z_implies_m3_eq_M`), but **cannot** simultaneously match the $O(k^0)$ and $O(k^2)$ Taylor coefficients of $\sqrt{M^2 + k^2}$ (nor of $M^2 + k^2$ in the FSE) for any $Z \in \mathbb R$ (`cornwall_Z_cannot_match_taylor`).
  2. *Three treatments of the auxiliary unitary field $U$*:
     - **Gauge-fixing $U = I$**: Breaks gauge invariance on pure-gauge configurations $A_i = \partial_i\phi$ (`cornwall_fixed_U_breaks_gauge_invariance`).
     - **Choosing a stationary point $U = U_*(A)$**: In the Abelian sector produces the nonlocal transverse kernel $M_{\mathrm{eff}}(\delta_{ij} - k_i k_j/|k|^2)$, discontinuous at $k = 0$ (`cornwall_abelian_kernel_discontinuous`). In the non-Abelian sector, the second variation at Landau gauge ($\partial_i A_i = 0$) is the Faddeev–Popov form $-\operatorname{Tr}[(\partial_i\omega)(D_i\omega)]$ (`cornwall_gnls_second_variation_fp`); at constant noncommuting $A = (\alpha e_1, \alpha e_2, 0)$ on $\mathbb T^3_L$, the smooth $L$-periodic mode $\omega(x) = \cos(kx_1)e_2 - \sin(kx_1)e_3$ ($k = 2\pi/L$) has pointwise constant negative density $k(k - \alpha) < 0$ for all $\alpha > 2\pi/L$ (`cornwall_gribov_instability`), so $U = I$ is a **saddle point** in the infinite-volume limit.
     - **Integrating over $U$**: Preserves exact gauge invariance (`gnls_haar_integral_gauge_invariant`), but on a plaquette the $O(\gamma^1)$, $O(\gamma^2)$, and $O(\gamma^3)$ Haar moments are independent of the link variables while the $O(\gamma^4)$ moment is $\frac{1}{64}\operatorname{normTrace}(U_p)$ (`su2_haar_plaquette_screening`), screening the $O(M)$ mass term into a magnetic $F^2$ term at small $\gamma$. Under 4D asymptotic freedom, the bare 3D lattice sigma coupling $\gamma_{\mathrm{lat}}(a) = 2ZMa/g_0^2(a) = 2ZM\beta_0\, a\log(1/(a\Lambda)) \to 0$ as $a \to 0^+$ (`cornwall_lattice_sigma_coupling_vanishes`), driving a literal lattice $U$-integral into the disordered screening regime.
  3. *Dynamical $M$*: $M$ is postulated in $\Omega = \sqrt{M^2 - \nabla^2}$ (not derived from the pure Yang–Mills vacuum equation, which has no bare mass term), and by `charged_gap_not_singlet_gap` gives no physical singlet mass threshold.
- **Verdict on Proposal 2**: **Refuted** as an exact consequence of the pure Yang–Mills vacuum equation (violated at strong coupling where $\omega(0) = 0$; $Z$-replacement is algebraically inconsistent with simultaneous $O(k^0)$ and $O(k^2)$ Taylor matching; stationary-point elimination hits Gribov saddle instability for $\alpha > 2\pi/L$; literal 3D lattice integration over $U$ screens the mass term as $a \to 0$ because $\gamma_{\mathrm{lat}} \to 0$). As a phenomenological unscreened ansatz with externally supplied $M$, it is strictly incompatible with Proposal 1 in the common infrared regime and implies no singlet gap.

---

## Discriminating experiment

In [`discriminating.lean`](../../../ym/lean/ym_mass_gap/infrared/discriminating.lean):

1. **Equal-normalization transverse probes ($k \to 0$)**: A magnetic form gives $\omega_{\mathrm{Gr}}(k) = \mu |k|^2$ (`transverse_plane_wave_magnetic_sq`) while an unscreened mass term gives $\omega_{\mathrm{Corn}}(k) = M_{\mathrm{eff}} + \mu_C |k|^2$. Any common weight obeys $r_G(k) + r_C(k) \ge M_{\mathrm{eff}} - |\mu - \mu_C| k^2$, ruling out $r_G(k) + r_C(k) \to 0$ (`transverse_k_to_zero_incompatibility`). If $U$ is instead integrated out in the disordered phase, both kernels scale as $|k|^2$, but Cornwall's $O(M)$ term and eq. (43) fail.
2. **Smooth noncommuting scaling $A_\lambda(x) = \lambda A(\lambda x)$ in 3D**:
   - $F_{ij}[A_\lambda](x) = \lambda^2 F_{ij}[A](\lambda x)$ (`scaleField_curv`), $\mathcal I_B[A_\lambda] = \lambda \mathcal I_B[A] \to 0$ (`scaleField_magnetic_integral`), $\mathcal I_2[A_\lambda] = \lambda^{-1}\mathcal I_2[A] \to +\infty$ (`scaleField_l2_integral`).
   - The gauge-reduced infimum $\mathcal M[A] = \inf_{g \in \mathrm{AdmissibleGauge}\,A} \mathcal I_2[A^g]$ obeys the exact law $\mathcal M[A_\lambda] = \lambda^{-1}\mathcal M[A]$ (`scaleField_gauge_reduced_inf`).
   - **Survival under gauge reduction**: On the lattice, $1 - P(U_p) \le 4\sum_{k=0}^3(1 - P(U_k^g))$ (`lattice_plaquette_survives_gauge_reduction`). In the continuum, `noncommProfile` is an explicit $C_c^\infty(\mathbb R^3, \mathfrak{su}(2)^3)$ noncommuting connection (`noncommProfile_smooth_and_noncommuting`) whose closed-form holonomy on a 3D family of shifted rectangles equals $k \in SU(2)$, proving $\frac{1}{432} \le \mathcal M[\text{noncommProfile}]$ and $\frac{1}{432}\lambda^{-1} \le \mathcal M[\text{noncommProfile}_\lambda]$ (`continuum_noncommuting_survives_gauge_reduction`).
   - **Allowed remainder**: Any common weight must satisfy $r_G(\lambda) + r_C(\lambda) \ge \nu \mathcal M[A]\lambda^{-1} - |\mu - \mu_C|\mathcal I_B[A]\lambda$, forbidding $o(\lambda^{-1})$ remainders (`scaling_incompatibility_with_remainders`). This resolves only the common unscreened regime.

---

## Impact on `V = -2κ² ∫ Hess ℓ(∇f, ∇f) ψ² dx` and `Final.from_flexibility`

In [`hessian_obstruction.lean`](../../../ym/lean/ym_mass_gap/infrared/hessian_obstruction.lean) and [`flexibility_bridge.lean`](../../../ym/lean/ym_mass_gap/infrared/flexibility_bridge.lean):

- **Why paper asymptotics lose control of $\mathcal V$**:
  1. *Differentiating an asymptotic*: For every $\varepsilon, M > 0$, a $C^\infty$ ripple with $\|r\|_\infty \le \varepsilon$ and $\|r'\|_\infty \le \varepsilon$ has $-2r''$ exceeding both $+M$ and $-M$ (`asymptotic_loses_hessian_control`). Controlling $\mathcal V$ requires a uniform **$C^2$** remainder bound.
  2. *Gauge-direction sign test*: Non-Abelian $SU(2)$ gauge orbits have nonzero covariant acceleration (`su2_gauge_orbit_acceleration`), so at any non-critical point $\operatorname{Hess} W(v_{\mathrm{gauge}}, v_{\mathrm{gauge}})$ takes both signs (`nonabelian_gauge_orbit_hessian_both_signs`).
  3. *Noncommuting horizontal sign test*: At $A = (\alpha e_1, \alpha e_2, 0)$ along the strictly horizontal ($D_A^* B = 0$), zero-linearized-curvature ($D_i B_j - D_j B_i = 0$) direction $B = (e_2, e_1, 0)$, Greensite's own functional gives $W_{\mathrm{Gr}}(A + tB) = \mu(\alpha^2 - t^2)^2$ with strictly negative second variation $-4\mu\alpha^2 < 0$ (`greensite_noncommuting_negative_hessian`).
- **Failed route (`positive_model_forces_diverging_negative_remainder`)**: Any attempt to close `Final.from_flexibility` by splitting $V_n(t) = V_n^{\mathrm{model}}(t) + V_n^{\mathrm{rem}}(t)$ with a nonnegative-Hessian infrared model ($V_n^{\mathrm{model}}(t) \ge 0$) and an $o(\kappa_n)$ remainder is **unconditionally impossible** whenever $\kappa_n \to \infty$: at every fixed physical time $t > 0$ with $M(t) > 0$, the remainder must satisfy $V_n^{\mathrm{rem}}(t) < -\frac14 \kappa_n M(t) \to -\infty$ (and $\limsup V_n^{\mathrm{rem}}(t)/\kappa_n \le -M(t)/2$).
- **Usable bridge (`from_infrared_decomposition`)**: Keeps all ground-state hypotheses (`decomp`, `rem_bound`, `signed_test`) on the left and feeds directly into `YMMassGap.Final.from_flexibility` to yield `∃ m, AtMass Q m ∧ δ ≤ m`.
- **First missing estimate for the Yang–Mills team**: Using the exact integration-by-parts identity $\mathcal V[f] = 2\kappa^2\int \operatorname{Hess} f(\nabla f, \nabla\ell)\,d\rho + 2\kappa^2\int (Lf)\langle\nabla f, \nabla\ell\rangle\,d\rho$ (`vacuum_hessian_ibp_bound`) together with the unconditional virial bound $\|\operatorname{Hess}\ell(X_{e,\cdot}, \cdot)\|_{L^2(\rho)}^2 \le \frac32 b$ (`virial_wilson_su2_bound`), naive norm bounds lose the exact $O(\kappa_n)$ cancellation between $\mathcal B_n(t) + \frac{\kappa_n}{2}q_n(t, s_n)$ and the negative part of $\mathcal V_n(t)$. The first missing dynamical estimate is a **uniform signed lower bound on the combined cancellation** along the actual centered, time-filtered probe $f_{n,t} = e^{-t(H_n - E_{0,n})/2} x / \psi_n$:
  $$0 \le \mathcal B_n(t) + \mathcal V_n(t) + \left(\frac{\kappa_n}{2} - \delta\right) q_n(t, s_n)$$
  with one common $\delta > 0$ and schedule $s_n > 0$ across a total probe family, controlling the negative part of $-2\kappa_n^2\int \operatorname{Hess}\ell_n(\nabla f_{n,t}, \nabla f_{n,t})\,d\rho_n$ *against* the positive excess bending $\mathcal B_n(t)$ rather than bounding $\mathcal V_n(t)$ in isolation.

## Strongest theorems

- **Continuum noncommuting gauge-reduction survival** (`YMMassGap.Infrared.continuum_noncommuting_survives_gauge_reduction`, zero external dynamical assumptions — purely a theorem on $C_c^\infty(\mathbb R^3, \mathfrak{su}(2)^3)$ and `AdmissibleGauge noncommProfile`): the explicit smooth compactly supported noncommuting profile `noncommProfile` satisfies $\frac{1}{432} \le \mathcal I_2[\text{noncommProfile}^g]$ for every admissible $C^1$ gauge transformation $g$, hence $\frac{1}{432} \le \mathcal M[\text{noncommProfile}]$ and $\frac{1}{432}\lambda^{-1} \le \mathcal M[\text{noncommProfile}_\lambda]$ for all $\lambda > 0$. Combined with `YMMassGap.Infrared.scaling_incompatibility_with_remainders` (hypotheses: $\nu > 0$, $M > 0$, $I_B \ge 0$, and pointwise remainder bounds for both weights), any common weight on $A_\lambda$ must satisfy $r_G(\lambda) + r_C(\lambda) \ge \nu M\lambda^{-1} - |\mu - \mu_C| I_B \lambda$, excluding $o(\lambda^{-1})$ remainders in the common unscreened regime.
- **Refinement obstruction for positive-Hessian models** (`YMMassGap.Infrared.positive_model_forces_diverging_negative_remainder`, hypotheses: `F : Vacuum.Family Q.sector`, `Tendsto F.κ atTop atTop`, `x ∈ F.probes`, `Q.sector.center x ≠ 0`, `0 < t`, `V_n(t) = model n + rem n`, `0 ≤ model n`): forces `rem n / F.κ n < -M(t)/2 + ε` eventually for every $\varepsilon > 0$ and `rem n < -F.κ n · M(t) / 4` eventually.
- **Signed bridge to `Final.from_flexibility`** (`YMMassGap.Infrared.from_infrared_decomposition`, hypotheses: `hδ : 0 < δ`, `clock`, `decomp`, `rem_bound`, and `signed_test` on the same centered probes): yields `∃ m : ℝ, AtMass Q m ∧ δ ≤ m`.

## Verification record

Base commit verified before writing: `260d7c4f3ed2580ac0a69bee301e6f8541841cdd` (`main`), isolated branch `codex/neon-vacuum`. Pinned toolchain: `leanprover/lean4-nightly:nightly-2026-12-13`.

1. **Toolchain/bootstrap note**: An initial `./bootstrap.sh +ym_mass_gap.final` invocation hit the 10-minute shell wrapper timeout while compiling dependencies and left orphaned `lake`/`lean` processes causing transient `.ilean` permission collisions; after terminating those processes, `lake build +ym_mass_gap.final` completed cleanly (`7840` jobs, exit `0`).
2. `lake build +ym_mass_gap.infrared` — exit `0`, `7856` jobs, zero errors, zero warnings.
3. `./checks/run.sh ym_mass_gap.infrared ym/lean/ym_mass_gap/infrared here` — exit `0` (`6m35.2s` wall):
   - `statement_audit.lean` and `audit.lean` compiled cleanly with `--root=ym/lean -DwarningAsError=true`.
   - `Checked 61 theorem roots`; axioms strictly `[propext, Classical.choice, Quot.sound]`.
   - Exported and replayed with `lake check --from-export ... --paranoid`: accepted by **Lean paranoid kernel**, **con-leche** (`50363` declarations `--verified`), **con-ron** (`50363` declarations `--verified`), and **Lean default kernel**.
4. `./verify.sh ym-final` — exit `0` (`7m37.5s` wall):
   - `Build completed successfully (7840 jobs)`.
   - `Checked 57 theorem roots`; axioms strictly `[propext, Classical.choice, Quot.sound]`.
   - Accepted by **Lean paranoid kernel**, **con-leche** (`53042` declarations `--verified`), **con-ron** (`53042` declarations `--verified`), and **Lean default kernel**.
5. **Hygiene**: `rg -n "sorry|admit|axiom |native_decide" ym/lean/ym_mass_gap/infrared.lean ym/lean/ym_mass_gap/infrared/` returned zero matches; `git diff --name-only 260d7c4f3ed2580ac0a69bee301e6f8541841cdd` is empty (no existing files modified).

