# ProofAtlas Feedback-Loop Machinery → 4D Yang–Mills Mass Gap (`docs/ym/feedback-loop-machinery.md`)

Synthesis of new mathematical frameworks and Lean 4 theorems developed across the 4-track ProofAtlas open-conjecture campaign (Dec 20, 2026) and transferred back to the **4D Yang–Mills mass gap** program, audited against the mandatory [8-point negative-control gate](../controls.md).

---

## 1. Track 1 → 4D Yang–Mills: Post-Squaring Log-Convexity Purity Bootstrap & Quantum Dressed Strain

**Sources:**
- [results/partial/haldane-spin-2-chain/](../../results/partial/haldane-spin-2-chain/) (`Res_haldane_spin2`, 29 Lean 4 theorems, 4-kernel `--paranoid` verified: `41,426` declarations)
- [results/partial/haldane-full-conjecture/](../../results/partial/haldane-full-conjecture/) (`Res_haldane_full`, 55 audited Lean 4 theorems across 7 modules, 4,844 LOC, 4-kernel `--paranoid` verified: `28,375` declarations — 4-Corner Cross-Axis Master Inequality, 100× `(4t)³ × t` & 8×-smaller-volume `(2t)³ × t` 4D YM upgrades, Operator-Valued Schur-Complement Thermal RG + Temple `M`-state split certifying Spin-2 Large-$D$ down to $D \ge 7.8$ at $L_0 = 12$ and 80.4% of exact isotropic Spin-2 $L = 8$ gap, Zero-Penalty $S$-Leg Spin-1 Ladder, $S^2$ vs $S^1$ Liouville shield + Haldane AF scaling, exact Spin-1 & Spin-2 TB & XXZ no-go barriers)
- [ym/lean/ym_mass_gap/scale_anomaly/post_squaring_torus_bridge.lean](../../ym/lean/ym_mass_gap/scale_anomaly/post_squaring_torus_bridge.lean) (wired into [ym/main/routes.lean](../../ym/main/routes.lean), `-DwarningAsError=true`, standard axioms only)

### 1.1 Immediate Drop-In Upgrade to `Gromov.Quantum.Thermal.Tori` — 100× 4-Corner Box & Exact Sharp `log 2` Ceiling (Zero Extra Axioms)
Genuine 4D compact simple Wilson lattice gauge theory (`WilsonFamily g`) already instantiates `Gromov.Quantum.Thermal.Tori (boxes C p N)` via `exists_tori` in [ym/lean/wightman/pressure_descent.lean](../../ym/lean/wightman/pressure_descent.lean). Combining four zero-extra-axiom sharpenings — (i) Hölder log-convexity of transfer traces, (ii) **"Power-First, Grow-Second" post-squaring reversal**, (iii) **the 4-Corner Cross-Axis Master Inequality** (`tori_4corner_grow_first`, slashing the leading 3D $\phi_2$ spatial growth factor from $3^3 = 27$ down to the exact extensive scaling limit $2^3 = 8$!), and (iv) **exact nonlinear purity-defect inversion** — pushes the 4D Yang–Mills all-volume bootstrap threshold from `1/1000` (`thermal.lean`) to **`1/10` (`100×`) on `(4t)³ × t`** and all the way to the **exact information-theoretic sharp ceiling $\Psi_{\mathrm{crit}} = \log 2 \approx 0.693147$**:

| Criterion | Certified threshold $\Psi_{\max}$ | Gain vs `thermal.lean` | Gain vs `thermal_sharp.lean` | Certified $r^t$ at $\Psi \le 10^{-3}$ | Certified gap at $\Psi \le 10^{-3}$ |
| --- | :---: | :---: | :---: | :---: | :---: |
| `thermal.lean` (`Tori.criterion`) | `1/1000 = 0.00100` | `1.0×` | — | `98/125 = 0.784` | `0.24335 / τ` |
| `thermal_sharp.lean` (`criterion_ultra_wide` / `criterion_sharp`) | `9/2500 = 0.00360` | `3.6×` | `1.0×` | `32/125 = 0.256` | `1.3626 / τ` |
| `tori_post_squaring_criterion_32` / `tori_sharpened_gap_at_old_threshold` (`(3t)³ × t`, Lean) | **`1/35 = 0.02857`** | **`28.57×`** | **`7.94×`** | **`34/1000 = 0.034`** | **`3.3814 / τ` (`13.9×` / `2.48×`)** |
| **`tori_asymmetric_2t_box_criterion` (`(2t)³ × t`, `s = 4/3` rational 4-Corner, Lean)** | **`1/1000` (`0.00130` exact)** | **`8×` smaller 4D vol (`3.375×` vs `(3t)³`)** | — | **`3125/3192` on `(2t)³`** | **Uniform all-$n \ge 2t$ gap on `8×` smaller 4D box!** |
| **`tori_4corner_criterion_42` (`(4t)³ × t`, 4-Corner Cross-Axis, Lean)** | **`1/10 = 0.10000`** | **`100.0×`** | **`27.8×`** | — | **100× fixed-box gain (`8 φ₂ + 150 φ₃ + 117/2 φ₄`)** |
| **`tori_universal_log2_threshold` / `tori_threshold_arbitrarily_close_to_log2` (`(2st)³ × t`, Lean)** | **Every $\Psi < \log 2 \approx 0.69315$** | **Up to `693×`** | **Up to `192×`** | — | **Sharp ceiling (`tori_log2_sharpness`)** |

**Exact sharpness (`tori_log2_sharpness`) & universal Casimir positivity (`tori_casimir_energy_superadditivity`):**
- At $\Psi = \log 2$, the 2-fold degenerate gapless torus $Z \equiv \log 2$ ($r_0 = 1$, zero mass gap!) satisfies `Tori Z` and $2 Z(a,b,d,t) - Z(a,b,d,2t) = \log 2$ identically at every volume and temperature, proving **$\Psi_{\mathrm{crit}} = \log 2$ is unimprovable**.
- `tori_casimir_energy_superadditivity` proves $E_0(2L, b, d) - 2 E_0(L, b, d) \ge 0$ universally for every 4D reflection-positive lattice gauge torus (`Tori Z`).
- **Impact on the 4D YM crossover wall:** Replaces the stringent $10^{-3}$ finite-box purity requirement with the exact information-theoretic ceiling $\Psi < \log 2$ (requiring only that the finite-volume thermal partition function be distinguishable from a 2-fold degenerate vacuum on $(2st)^3 \times t$), with zero new physical assumptions.

### 1.2 Quantum Operator-Valued Dressed Strain, Quantum IWF & Discrete Doob Strain
- `quantum_dressed_strain_identity`, `quantum_continuity_iff_vacuum_annihilation`, `quantum_strain_gauge_freedom`, and `quantum_iwf_eigenbasis_telescoping` lift our Euclidean coupling-flow strain ([compensation/strain.lean](../../ym/lean/ym_mass_gap/compensation/strain.lean)) and diffusive/integrated Wilson flow ([diffusive_iwf_bridge.lean](../../ym/lean/ym_mass_gap/scale_anomaly/diffusive_iwf_bridge.lean)) to complex Hilbert spaces and transfer-matrix Hamiltonians.
- `discrete_doob_dirichlet_eq` & `discrete_doob_strain_identity` turn any positive-ground-state stoquastic transfer operator into a frustration-free Markov Dirichlet form whose gap derivative is pure ground-state log-strain.
- **8-Point Negative-Control Gate Check:** Passes Gate 1 (4D $U(1)$ Coulomb photons keep thermal excess $O(1) \gg 1/35$), Gates 2–3 (gapless $S = 1/2, 3/2$ CFT floor $\Pi \to 1/6$ strictly fails the bootstrap), Gate 4 (zero Griffiths/FKG monotonicity; exact OS reflection positivity + Hölder convexity only).

---

## 2. Track 4 → 4D Yang–Mills: Hyperbolic-Foliation Liouville Moment-Lift & Compact-$SU(2)$ Curvature Shield

**Sources:**
- [results/partial/lieb-thirring-radial-sharp/](../../results/partial/lieb-thirring-radial-sharp/) (`Res_radial_lt`, 5 modules, 25 audited roots, 4-kernel `--paranoid` verified: `47,902` declarations — Theorems 1–4 sharp radial & $SO(d_1)$ lifting, plus Theorems 5–8 in [nonradial_frontiers.lean](../../results/partial/lieb-thirring-radial-sharp/lean/radial_lt/nonradial_frontiers.lean): universal $d$-D anisotropy rigidity beating Read–Schulz `2/√3` & attaining exact `1.000000` outside $\alpha \in (0.1494, 0.5625)$, $d$-D Brenier transport quadratic collapse & $\mathrm{SL}_d(\mathbb{R})$ obstruction, 3D radial Langer $+M^2/4$ & Schwarzian floor, and 3D Witten hypercube identity)
- [ym/lean/ym_mass_gap/scale_anomaly/sphere_liouville_shield.lean](../../ym/lean/ym_mass_gap/scale_anomaly/sphere_liouville_shield.lean) (wired into [ym/main/routes.lean](../../ym/main/routes.lean))

### 2.1 Why Subcritical Spectral Bounds Matter for Indefinite-Hessian YM Saddles
In the Bakry–Émery / Helffer–Sjöstrand / diffusive-Langevin representation ([diffusive_iwf_bridge.lean](../../ym/lean/ym_mass_gap/scale_anomaly/diffusive_iwf_bridge.lean), [diffusive_curvature_screening.lean](../../ym/lean/ym_mass_gap/scale_anomaly/diffusive_curvature_screening.lean)), gradient norms under the Langevin semigroup evolve via the 1-form Witten Laplacian
$$H_1 = -\Delta_1 + \operatorname{Ric}(G) + \beta\,\operatorname{Hess} S_W(U) = -\Delta_1 + \operatorname{Ric}(G) - V_{\mathrm{neg}}(U).$$
Pointwise lower bounds fail at $\beta = 1/12$ (`docs/controls.md` §3) and deterministic IWF pullbacks explode at unstable saddles (`R^2 = -1.55 × 10^6` in 4D $U(1)$ $\beta = 1.02$; `-1.73` in 4D $SU(2)$ $\beta = 2.15$). Controlling localized negative-Hessian saddle pockets without pointwise convexity requires **sharp subcritical Lieb–Thirring bounds** on $-\Delta_G + \kappa - V_{\mathrm{neg}}$ using kinetic energy to absorb negative pockets.

### 2.2 Direct Compact-Sphere ($SU(2) \cong S^3$ & $S^d$) Transfer & Exact Gate-1 Contrast
Translating our Track 4 **Hyperbolic-Foliation Liouville Moment-Lift** from $\mathbb{R}^d$ to compact spheres $S^d$ (in particular $SU(2) \cong S^3$!) via the conformal Langer map $\sin\theta = \operatorname{sech} t$, weight $w_a(t) = 1 + a\,\operatorname{sech}^2 t$ ($a = e^{-2s} > 0$), and amplitude $w_a^{-1/4}$ yields the exact effective Liouville potential (`sphere_liouville_pointwise_identity`, `x = sin^2 θ ∈ (0, 1]`):
$$Q_{S^d}(x; a, b) = \frac{4 + 16 b x + a\big(24 x + (32 b - 24) x^2\big) + a^2 (16 b - 4) x^3}{16(1 + a x)^3}, \qquad b = \kappa - \frac{(d - 1)^2}{4} + \frac{1}{4}.$$

1. **Exact Sharp Threshold (`sphere_liouville_shield_iff`):** $Q_{S^d}(x; a, b) > 0$ for ALL $x \in (0, 1]$ and ALL scales $a > 0$ **if and only if $b \ge \frac{1}{4}$** ($\kappa \ge \frac{(d - 1)^2}{4}$; for $SU(2) \cong S^3$, $\kappa \ge 1$). At the critical conformal Laplacian $b = \frac{1}{4}$ ($\kappa = 1$), the $a^2 x^3$ term **cancels identically**, leaving $4(1 + x) + 8 a x (3 - 2 x) > 0$ (`conformal_cancellation_at_quarter`).
2. **Exact Gate-1 Separation (`su2_witten_vs_u1_gate1_contrast`):**
   - **Non-Abelian $SU(2) \cong S^3$ 1-form Witten Laplacian** ($\kappa = \operatorname{Ric}(S^3) = 2 \Rightarrow b = \frac{5}{4} > \frac{1}{4}$):
     $$16(1 + a x)^3 Q_{S^3}(x; a, \tfrac{5}{4}) = 4 + 20 x + a(24 x + 16 x^2) + 16 a^2 x^3 > 0 \quad \forall x \in (0, 1],\; \forall a > 0!$$
   - **Abelian $U(1) \cong S^1$ / Zero-Curvature Control** ($\operatorname{Ric}(S^1) = 0 \Rightarrow b = 0 < \frac{1}{4}$):
     $$Q_S(1; a, 0) = \frac{1 - a^2}{4(1 + a)^3} < 0 \quad \forall a > 1!$$
     The positivity shield **strictly breaks** at every infrared scale $a > 1$, directly passing Gate 1 of [docs/controls.md](../controls.md)!
3. **2-Link Dimension Alignment ($d = 6$):** Every 2-link $SU(2)$ block $SU(2)^2 \cong S^3 \times S^3$ has real dimension $d = 6$ — the **exact sharp critical dimension** where our AM-GM Choquet bound (`cumDim_sq_le_pow`, `harmonic_choquet_bound_d_ge_6`) reaches factor $1.000000$ with zero $s$-wave loss, and lifts via `block_radial_so_d1_lifting_sharp` to arbitrary non-radial transverse coupling on $\mathbb{R}^6 \times \mathbb{R}^{d_2}$!

---

## 3. Track 2 → 4D Yang–Mills: Curvature-Free Left–Right Commutation & Charge-Conjugation Inversion-Defect Identity

**Sources:**
- [results/partial/vertex-transitive-expander-cutoff/](../../results/partial/vertex-transitive-expander-cutoff/) (`Res_expander_cutoff`, 62 audited Lean 4 theorems across 7 modules, 8,556 LOC, 4-kernel `--paranoid` verified: `44,109` declarations, 7 Python verification suites — adding `advanced.lean` supermodular L–R variance surface, universal martingale first-half dominance, Bihari ODE, Duhamel commutator, weighted Cartesian product tensorization, `shift_lipschitz_barrier` no-go, plus `parabolic.lean` universal Poisson time-Fisher $\le 1/t$, universal entropy concavity $H'' \le 0$, Local-KL Bihari bound, and heat-kernel Jensen-gap cancellation $2\tilde\delta_s = J_s^R - J_s^L$)
- [ym/lean/ym_mass_gap/scale_anomaly/lr_commutation_bridge.lean](../../ym/lean/ym_mass_gap/scale_anomaly/lr_commutation_bridge.lean) (wired into [ym/main/routes.lean](../../ym/main/routes.lean), `-DwarningAsError=true`, standard axioms only — now including `lr_surface_supermodular` and `lr_surface_first_half_dominance`)

### 3.1 Bypassing Negative Bakry–Émery Curvature via Commuting Left/Right Lie Derivations
On 4D $SU(N)^E$ Wilson lattice gauge theory, standard Bakry–Émery $\Gamma_2 \ge 0$ fails as soon as $\beta \ge 1/12$ (`docs/controls.md` §3) — mirroring the exact falsification discovered on negatively curved Cayley expanders (skew-weighted $PSL_2(\mathbb{F}_7)$ hits $\max A_t(s)/A_t(0) = 1.1230 > 1$). However, on **every** compact Lie group $G = SU(N)$, left- and right-invariant Lie derivations commute identically (`[X_{e,a}^L, X_{e,b}^R] = 0`) and $\Delta_L = \Delta_R$ on Haar-bi-invariant generators:
1. **Twisted Left–Right Bakry–Émery ($\kappa = 0$ regardless of curvature, `twisted_bakry_emery_pointwise`):**
   $\Gamma_L(P_s^R f) \le P_s^R(\Gamma_L(f))$ holds unconditionally with zero curvature hypothesis (empirically $\max B_t(s)/A_t(0) \equiv 1.000000 \le 1$ even where bare $\Gamma_2 < 0$).
2. **Exact Charge-Conjugation ($U \mapsto U^{-1}$) Even/Odd Parity Cancellation & Positive LHS Penalty (`exact_lr_varentropy_identity`, `inversion_defect_varentropy_bound`):**
   Decomposing into inversion-even $\bar f_s = \frac{1}{2}(g_s + h_s)$ and inversion-odd $\tilde\delta_s = \frac{1}{2}(g_s - h_s)$ kills the mixed term $\sum (L_R \mu)\bar f\tilde\delta \equiv 0$ identically by parity (mirroring even/odd slab stress cancellation in `stress_odd_slab_revisit.lean`), while placing a **strictly positive defect Dirichlet energy** $+4 \int_0^t 2\mathcal{E}_{p_{t-s}}^R(\tilde\delta_s)\,ds$ on the LHS to absorb the non-Abelian commutator $[\hat\ell_t(\rho), e^{s(M_\rho - I)}]$ via Young's inequality!
3. **Subadditive Bridge Surprisal (`vt_subadditive_l1_concentration`) & Local Poincaré Obstruction (`local_poincare_obstruction`):**
   Provides an entropic dual to conditional interior slab integration (`stress_odd_slab_revisit.lean` / `gtg/scales.lean`), while `local_poincare_obstruction` ($\gamma(\mu) \le 1/(2\operatorname{Var}_\mu(r))$) gives a crisp diagnostic warning against relying on non-equilibrium local Poincaré constants when radial variance grows diffusively ($\Theta(\log N)$).
4. **8-Point Negative-Control Gate Check:** Passes Gate 4 (zero Griffiths/FKG assumptions; pure algebra + convexity of $f_-(u) = (\max(0, -\log u))^2$), Gate 6 (exact gauge-invariant Haar bi-invariance, no gauge fixing), and exposes Gate-1/non-Abelian contrast cleanly (on Abelian $U(1)$, $\tilde\delta_s \equiv 0$ identically, isolating the non-Abelian commutator defect $[\hat f(\rho), e^{s L_\rho}]$ as the exact algebraic difference!).

## 4. Track 3 → 4D Yang–Mills: Skew-Symmetric & Joint Symmetric Cross-Scale Transport Rebalancing, Bellman & Riesz No-Go

**Sources:**
- [results/partial/plurality-is-stablest/](../../results/partial/plurality-is-stablest/) (`Res_plurality_stablest`, 29 audited theorem roots across 5 modules, 11,326 LOC, 4-kernel `--paranoid` verified: `52,209` declarations — **100% zero-quadrature pure-Lean-4 continuum proof for $q = 3, \rho \in (0, 9/20] = (0, 0.45]$** [`+12.5%` past Heilman Aug 2026 $\rho \le 0.40$], plus Lean-proved operator lifting + quadrature reaching **$\rho \in (0, 0.72]$** [`+80.0%`, skew-only] and **$\rho \in (0, 0.738]$** [`+84.5%`, joint symmetric + skew], plus Lean-proved Riesz–Baernstein perimeter no-go `riesz_relaxation_nogo_perimeter` $\pi^2/12 < 1 < \pi^2/9$)
- [ym/lean/ym_mass_gap/scale_anomaly/nonlocal_transport_rebalancing.lean](../../ym/lean/ym_mass_gap/scale_anomaly/nonlocal_transport_rebalancing.lean) (wired into [ym/main/routes.lean](../../ym/main/routes.lean), `-DwarningAsError=true`, standard axioms only)

### 4.1 Exact Structural Isomorphism with the 4D Yang–Mills Pointwise Curvature Wall
1. **Same Pointwise No-Go (`bellman_simplex_nogo`, `no_sharp_bellman_supermartingale`, `riesz_relaxation_nogo_perimeter`):** Pointwise $\rho$-concave / Bellman semigroup proofs fail unconditionally for EVERY $q \ge 3, \rho \in (0, 1)$ because the cone stability profile is an exact martingale while unequal measures beat the simplex — the exact Gaussian analogue of pointwise Bakry–Émery $\Gamma_2 \ge 0$ failing on 4D $SU(N)$ Wilson gauge theory past $\beta \ge 1/12$ (`docs/controls.md` §3, `docs/ym/compensation.md` §6). Moreover, independent circular symmetrization fails past $\rho \ge 0.97$ ($\pi^2/12 < 1 < \pi^2/9$), isolating why disjoint coupled geometry is essential at strong correlation.
2. **Same Nonlocal Cure (`nonlocal_curvature_rebalancing`, `indefinite_curvature_rebalanced_positive`, `symmetric_and_skew_gauge_to_quadratic_form`):** Adding any skew-symmetric two-point transport kernel $\alpha(x, y) = -\alpha(y, x)$ shifts a bare indefinite local curvature $V_0(x)$ to
   $$V_{\mathrm{eff}}(x) = V_0(x) + 2\int W(x, y)\,\alpha(x, y)\,d\mu(y)$$
   while **conserving exact total integrated curvature** ($\int V_{\mathrm{eff}}\,d\mu = \int V_0\,d\mu$) and transferring surplus UV bulk curvature into IR soft/saddle modes (`docs/ym/abandoned-threads-revisit.md` §1.4). Pairing skew transport with a nonnegative symmetric cross-coupling gauge $\theta(x, y) = \theta(y, x) \ge 0$ (`symmetric_and_skew_gauge_to_quadratic_form`) selectively crushes opposite-sign (IR–UV alternating) modes $g(x) g(y) < 0$ where skew transport vanishes, lifting the certified correlation threshold from $\rho = 0.585$ (zero gauge) $\to 0.720$ (skew-only) $\to$ **$\rho = 0.738$** (joint symmetric + skew; `0.745` Frank–Wolfe).
3. **Rank-1 Schur–Hilbert–Schmidt Spectral Certificate & Integral Doob Dirichlet Form (`schur_hilbert_schmidt_contraction`, `nonlocal_doob_dirichlet_nonpos`):**
   Isolating the single slowest IR mode $v$ explicitly ($\mu_v < 1$) and controlling the infinite-dimensional orthogonal complement purely via a Hilbert–Schmidt trace norm ($\|T_{\mathrm{sub}}\|_{HS} + \|r_v\|_2^2 / (1 - \mu_v) \le 1$) eliminates uniform pointwise lower-bound barriers and pairs directly with the integral Doob ground-state identity $\langle f, (K - \operatorname{diag}\kappa)f\rangle = -\frac{1}{2}\iint W h(x)h(y)(f/h(x) - f/h(y))^2\,d\mu\,d\mu \le 0$ (`compensation/strain.lean` §4).
4. **8-Point Negative-Control Gate Check:** Passes Gate 1 & Gate 3 (if integrated curvature $\int V_0\,d\mu \le 0$ — as in a massless/IR-CFT sector — exact conservation $\int V_{\mathrm{eff}}\,d\mu = \int V_0\,d\mu \le 0$ forbids any skew-symmetric transport gauge from creating a fake positive gap!), Gate 4 (zero FKG/Griffiths monotonicity; pure Fubini symmetry + Cauchy–Schwarz + Young's inequality).
