# Spin-2 Haldane Gap Frontier: Dressed Quantum Coupling-Flow Strain, Post-Squaring Log-Convex Purity Bootstrap & Odd-Slab `dGTG`

**Target:** ProofAtlas Rank 056 (open $S \ge 2$ frontier) — the 1D isotropic antiferromagnetic spin-2 Heisenberg chain
$$
H_{\mathrm{Heis}}^{(2)} = \sum_i \mathbf{S}_i \cdot \mathbf{S}_{i+1},
\qquad
H_{\mathrm{AKLT}}^{(2)} = \sum_i \bigl(P^{(3)}_{i,i+1} + P^{(4)}_{i,i+1}\bigr),
$$
with numerical gap $\Delta_2 \approx 0.088$ and correlation length $\xi_2 \approx 50$ (the 1+1D large-$\xi$ counterpart of the 4D Yang–Mills crossover window).

## Honest Scope & Literature Novelty Audit (Dec 20, 2026)

- **Open status confirmed:** OpenAI (Sept 24, 2026) and Hal Tasaki (Oct 2026) proved the **spin-1** Haldane gap on even periodic rings via a dual space-time purity bootstrap, and Tarun Grover (`arXiv:2611.07400`, Nov 2026) extended the purity bootstrap to higher dimensions, symmetry twists, fermions, and PEPS/MPS. **Spin-2 ($S = 2$) and general integer spin $S \ge 2$ remain OPEN.**
- **What is unconditionally proved and machine-checked here (29 Lean 4 theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, 4-kernel `--paranoid` replay via Lean paranoid, `con-leche`, `con-ron`, and Lean default kernels):**
  1. **Post-Squaring Log-Convexity Space-Time Purity Bootstrap (`convex_purity_bootstrap.lean`):** Three unified zero-extra-axiom tightenings of the purity bootstrap — (i) exact Hölder log-convexity of transfer-matrix partition traces (proving ground-state concavity on even rings and cancelling the diagonal $(A-P)X(t,t)$ loss in `Slice.grow`), (ii) **"Power-First, Grow-Second" post-squaring reversal** (pulling the spatial growth factor *outside* $\phi_s(x) = \log(1 + (e^x - 1)^s)$), and (iii) **exact nonlinear purity-defect inversion** ($2x - \log(1 + (e^x - 1)^2) \le \Psi \Rightarrow x \approx \Psi/2$) — together with a 1+1D **Casimir window reduction** collapsing spatial traces at $2 L_0$ to the single ground-state Casimir number $E_0(2 L_0) - 2 E_0(L_0)$.
     - **Immediate 4D Yang–Mills transfer (`Gromov.Quantum.Thermal.Tori`):** With **zero extra hypotheses** and the **exact same $(3t)^3 \times t$ box** as [`quantum/lean/gromov/quantum/thermal.lean`](../../quantum/lean/gromov/quantum/thermal.lean) and [`quantum/lean/gromov/quantum/thermal_sharp.lean`](../../quantum/lean/gromov/quantum/thermal_sharp.lean), `tori_post_squaring_criterion_32` raises the certified purity-defect threshold from $\Psi \le 1/1000$ (`thermal.lean`) and $\Psi \le 9/2500$ (`thermal_sharp.lean`) to $\Psi \le 1/35$ (**$28.57\times$** over `thermal.lean`, **$7.94\times$** over `thermal_sharp.lean` in Lean; $30.5\times$ exact, and up to **$201.6\times$ / $56.0\times$** at $(r=8, s=3)$). On the original input $\Psi \le 1/1000$, `tori_sharpened_gap_at_old_threshold` tightens the certified transfer ratio from $r^t \le 98/125 = 0.784$ (`thermal.lean`) and $r^t \le 32/125 = 0.256$ (`thermal_sharp.lean`) to $r^t \le 34/1000 = 0.034$, raising the certified energy gap from $0.24335/\tau$ (`thermal.lean`) and $1.3626/\tau$ (`thermal_sharp.lean`) to $3.3814/\tau$ (**$13.9\times$** over `thermal.lean`, **$2.48\times$** over `thermal_sharp.lean`).
     - **1+1D non-self-dual spin chains:** Raises the dual bootstrap threshold by **$9.0\times$–$16.2\times$** over pre-squaring `Slice.grow` (`dual_post_squaring_bootstrap_32` certifies $x_0 \le 1/9$ at $(r=3, s=2)$ vs $0.01405$). On the 100%-stoquastic, 100%-bond-reflection-positive Spin-2 large-$D$ bridge $H^{(2)}(J_z=1, D)$ (Pollmann–Berg–Turner–Oshikawa 2012; Kjäll et al. 2013), this certifies a uniform-in-$L$ gap for all even $L \ge 4$ from $L_0 = 4$ alone down to $D \ge 20$, where pre-squaring `Slice.grow` fails by $7\times$.
  2. **Quantum Operator-Valued Dressed Coupling-Flow Strain, Quantum IWF & Discrete Doob Strain (`quantum_strain.lean`):** Lifts [`ym/lean/ym_mass_gap/compensation/strain.lean`](../../ym/lean/ym_mass_gap/compensation/strain.lean) and [`ym/lean/ym_mass_gap/scale_anomaly/nonlocal_strain_revisit.lean`](../../ym/lean/ym_mass_gap/scale_anomaly/nonlocal_strain_revisit.lean) to complex Hilbert spaces via dressed strain $R_A = H' + i[A, H] - E_0' I$: exact dressed strain identity, exact quantum continuity equivalence $R_A \psi_0 = 0 \Leftrightarrow (H - E_0)(\psi_0' + i A \psi_0) = 0$, exact operator gauge freedom $A \mapsto A + W$, non-differentiable level-crossing envelope bounds, one-sided stretching propagation, exact finite-$T$ Quantum Integrated Flow (Quantum IWF) eigenbasis telescoping $V - i[A_T, H] = \mathcal{F}_T(V)$ (unifying Hastings/BMNS 2012 quasi-adiabatic continuation with 4D YM Integrated Wilson Flow), and the exact discrete Doob-stoquastic Dirichlet & strain identity on Marshall-rotated spin-$S$ chains.
  3. **Spin-2 Bond-Projector Algebra & Conditional-Interior Multi-Scale Odd-Slab `dGTG` (`odd_slab_spin_dgtg.lean`):** Exact Spin-2 AKLT projector decomposition $\mathbf{S}_1 \cdot \mathbf{S}_2 + 3I = (3 P^{(3)} + 7 P^{(4)}) - (3 P^{(0)} + 2 P^{(1)})$, positivity/monotonicity/exponential UV killing of the conditionally interior-integrated weight $w(h, E) = E^2 e^{-2 h E}/(1 - e^{-2 h E})$, PSD Gram shrinkage under wider interior integration, multi-scale drop bound, and recurrent orbit decay via `Gromov.Quantum.GTG.recurrent`.
- **What remains open:** The full isotropic Spin-2 Heisenberg Haldane gap at $(J_z = 1, D = 0)$ (closing the crossover corridor $D \in [0, 20)$ or $\lambda \in (0, 1]$ where $\xi_2 \approx 50$) is **NOT** proved here. Our gapless $S = 3/2$ negative control explicitly proves why naive small-$L$ exact diagonalization ($L \le 10 \ll \xi_2$) cannot certify Spin-2 alone.

## Lean 4 Formalization Index (29 Theorems)

Entry module: [lean/haldane_spin2.lean](lean/haldane_spin2.lean) · Axiom audit: [lean/haldane_spin2/audit.lean](lean/haldane_spin2/audit.lean)

### 1. [lean/haldane_spin2/quantum_strain.lean](lean/haldane_spin2/quantum_strain.lean) (`HaldaneSpin2.QuantumStrain`)
| Theorem | Role |
| --- | --- |
| `commutator_eigen_expectation_zero` | $\langle \psi, i[A, H] \psi \rangle = 0$ on every eigenstate of Hermitian $H$ |
| `quantum_dressed_strain_identity` | Exact complex-Hilbert dressed strain $\Delta' = \operatorname{Re}\langle \psi_1, R_A \psi_1 \rangle$ |
| `quantum_continuity_iff_vacuum_annihilation` | Exact equivalence $(H - E_0)(\psi_0' + i A \psi_0) = 0 \iff R_A \psi_0 = 0$ |
| `quantum_strain_gauge_freedom` | Operator gauge freedom $A \mapsto A + W$ ($W \psi_0 = \alpha \psi_0$) preserves $R_A \psi_0$ and $\langle \psi_1, R_A \psi_1 \rangle$ |
| `quantum_envelope_strain_bounds` | Non-differentiable level-crossing one-sided envelope bounds $\Delta'_R \le S \le \Delta'_L$ |
| `quantum_one_sided_strain_gap_bound` | One-sided stretching propagation $\Delta(\lambda_1) e^{-(\Gamma(\lambda_2)-\Gamma(\lambda_1))} \le \Delta(\lambda_2)$ |
| `quantum_iwf_eigenbasis_telescoping` | Exact finite-$T$ Quantum IWF telescoping $1 - \omega \int_0^T W(t)\sin(\omega t)\,dt = \int_0^T \rho(t)\cos(\omega t)\,dt$ |
| `discrete_doob_dirichlet_eq` | Exact frustration-free Markov Dirichlet form on stoquastic spin chains |
| `discrete_doob_strain_identity` | Exact discrete Doob ground-state logarithmic strain identity for $\Delta'(\lambda)$ |

### 2. [lean/haldane_spin2/convex_purity_bootstrap.lean](lean/haldane_spin2/convex_purity_bootstrap.lean) (`HaldaneSpin2.ConvexPurityBootstrap`)
| Theorem | Role |
| --- | --- |
| `transfer_trace_log_convex` | Hölder log-convexity of transfer-matrix partition traces from `HasSum` alone |
| `transfer_trace_power_bound` | Exact power-step contraction $\log(Z(s t) e^{-s t c}) \le \log(1 + (e^{\log(Z(t) e^{-t c})} - 1)^s)$ |
| `purity_defect_invert` | Exact nonlinear purity-defect inversion on $[0, \log 2]$ |
| `SpinChain2D.ground_energy_concave` | Concavity of $L \mapsto E_0(L)$ on even periodic chains |
| `SpinChain2D.spatial_top_convex` | Convexity of spatial transfer top exponent $b \mapsto c_x(b)$ |
| `SpinChain2D.ground_energy_doubling_ge` | Casimir monotonicity $E_0(2m) \ge 2 E_0(m)$ |
| `SpinChain2D.dual_space_grow` | Sharpened dual spatial growth $(m_2-m_1) X_\tau(m_3, b) \le (m_3-m_1) X_\tau(m_2, b) + (m_3-m_2) X_x(m_1, b)$ |
| `SpinChain2D.dual_time_grow` | Sharpened dual temporal growth $(b_2-b_1) X_x(m, b_3) \le (b_3-b_1) X_x(m, b_2) + (b_3-b_2) X_\tau(m, b_1)$ |
| `SpinChain2D.casimir_spatial_window_bound` | Exact collapse of $2 L_0$ spatial traces to Casimir shift $E_0(2 m_0) - 2 E_0(m_0)$ |
| `SpinChain2D.dual_post_squaring_bootstrap_32` | Complete 1+1D post-squaring bootstrap certifying uniform-in-$L$ spectral gap from $x_0 \le 1/9$ |
| `tori_top_convex` | Convexity of `H.c` along spatial axes on `Gromov.Quantum.Thermal.Tori` (zero extra axioms) |
| `tori_convex_slice_grow_first` | Sharpened $(P - t)/(A - t)$ slice growth cancelling $(A - P) X(t, t)$ |
| `tori_post_square_window_32` | 3D post-squaring window extension $H.\mathrm{thermal}(n,n,n,2t) \le 64 \phi_2(H.\mathrm{thermal}(3t,3t,3t,t))$ |
| `tori_post_squaring_criterion_32` | **28.57×** stronger 4D YM purity criterion ($\Psi \le 1/35$ vs `thermal.lean`'s $1/1000$) |
| `tori_sharpened_gap_at_old_threshold` | **13.9×** stronger 4D YM mass gap on `thermal.lean`'s original input ($\Psi \le 1/1000 \Rightarrow r^t \le 34/1000$) |

### 3. [lean/haldane_spin2/odd_slab_spin_dgtg.lean](lean/haldane_spin2/odd_slab_spin_dgtg.lean) (`HaldaneSpin2.OddSlabDGTG`)
| Theorem | Role |
| --- | --- |
| `spin2_aklt_projector_decomposition` | Exact $S=2$ bond-projector identities & positive-shift dominance |
| `conditional_odd_slab_weight_properties` | Positivity, slab-width monotonicity, and exponential UV killing of $w(h, E)$ |
| `spin_odd_slab_gram_shrink` | Multi-scale PSD Gram matrix shrinkage under wider interior integration |
| `spin_odd_slab_dgtg_drop_bound` | Exact multi-scale odd-slab `dGTG` drop bound $(c^\top r)^2 \le (D(t_A-h)-D(t_A))(c^\top G^{(h)} c)$ |
| `spin_odd_slab_orbit_gap_bound` | Recurrent multi-scale `dGTG` exponential orbit decay via `Gromov.Quantum.GTG.recurrent` |

## Key Numerical Benchmarks & Mandatory Negative Controls

### 4D Yang–Mills `Gromov.Quantum.Thermal.Tori` Threshold & Gap Gains (Zero Extra Hypotheses)
| Geometry $(r, s)$ | Spatial factor $M$ | Exact $x_{\mathrm{crit}}$ | Exact $\Psi_{\mathrm{crit}}$ | Gain vs `thermal.lean` ($10^{-3}$) | Lean-verified |
| --- | ---: | ---: | ---: | ---: | --- |
| `thermal.lean` baseline (`Slice.grow`) | — | — | $0.001000$ | $1.0\times$ | `Tori.criterion` ($\Psi \le 1/1000$) |
| **$(r=3, s=2)$ [same $(3t)^3 \times t$ box]** | $64$ | $0.015388$ | **$0.030535$** | **$30.5\times$** | **`1/35` ($28.57\times$)** |
| $(r=4, s=2)$ | $27$ | $0.035756$ | $0.070188$ | $70.2\times$ | numerical |
| $(r=6, s=2)$ | $15.625$ | $0.060350$ | $0.116838$ | $116.8\times$ | numerical |
| $(r=8, s=3)$ | $14.349$ | $0.107168$ | $0.201621$ | **$201.6\times$** | numerical |

At `thermal.lean`'s exact input $\Psi \le 1/1000$, the certified gap jumps from $\log(125/98)/\tau = 0.24335/\tau$ to $\log(1000/34)/\tau = 3.3814/\tau$ (**$13.9\times$** in Lean; $3.4413/\tau$ exact).

### Spin-2 Dressed Strain, Quantum IWF, Large-$D$ Bridge, Odd-Slab `dGTG`, & Gapless Controls
- **Spin-2 AKLT subspace overlap ($L=6$ Heisenberg ground state):** $\langle P^{(0)} + P^{(1)} + P^{(2)} \rangle = \mathbf{98.02\%}$ ($\langle P^{(3)} \rangle = 0.0194$, $\langle P^{(4)} \rangle = 0.00040$).
- **Dressed local commutator strain ($L=6$ Spin-2 aligned path):** Just 8 strictly local 3-site $SU(2)$-invariant skew-Hermitian generators cut vacuum leakage $\|R |\psi_0\rangle\|/\sqrt{L}$ by **$76.48\%$** at $\lambda = 1$ (`0.54573 -> 0.12837`, **$94.5\%$ variance removed**). Finite-$T$ Quantum IWF at $\lambda = 1$ kills **$99.45\%$** of leakage variance by $T = 0.5$ and **$99.988\%$** by $T = 1.0$.
- **Exact discrete Doob Dirichlet & strain check ($L=4$ Marshall-rotated $H^{(2)}(1, D=2)$):** `|Dirichlet - Gap| = 1.69e-14`, `|DoobStrain - HF| = 1.96e-10`, $\min(\Omega) = 8.82 \times 10^{-4} > 0$.
- **1+1D Post-Squaring Bootstrap on the 100%-RP Spin-2 Large-$D$ Bridge ($L_0 = 4$ alone):** Certifies a uniform-in-$L$ spectral gap for all even $L \ge 4$ at $D = 20$ (`ratio = 0.9049`), $D = 25$ (`0.6478`), $D = 30$ (`0.3949`), where pre-squaring `Slice.grow` fails by $7\times$ (`ratio = 6.338` at $D = 20$).
- **Conditional-Interior Odd-Slab `dGTG` ($L=6, t_A = 2.0$):** Drop capture jumps to $97.23\%$ ($h = 0.05$), $99.66\%$ ($h = 0.25$), $99.99\%$ ($h = 0.50$), and $100.00\%$ ($h = 1.00$, $\eta_{\mathrm{cond}} = 3.0333 = e^{2h\Delta} - 1$).
- **Mandatory gapless controls ($S = 1/2$, $S = 3/2$):** At $L = 8$, gapless $S = 3/2$ Heisenberg has $\Delta_8 = 0.55861 > 0.54557 = \Delta_8(S=2)$, proving small-$L$ ED alone at $L \ll \xi_2 \approx 50$ cannot distinguish $S = 2$ from $S = 3/2$. Both gapless chains strictly fail the purity bootstrap (CFT floor $\Pi = \delta E_0/\Delta \to 1/6$).

## Reproduction

```sh
# Full Lean 4 build + -DwarningAsError=true + axiom check + --paranoid kernel replay:
LEAN_NUM_THREADS=2 sh results/haldane-spin-2-chain/verify.sh

# Reproducible numerical verification:
uv run --with numpy --with scipy python -B results/haldane-spin-2-chain/verify_numerics.py
```
