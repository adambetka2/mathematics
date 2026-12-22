# Checking the quantum-rigidity results

[Quantum rigidity](../quantum_rigidity.md) · [Crossover assumptions](crossover.md)

## Lean

From the repository root, build a single argument with `lake build +MassGap.QuantumRigidity.IndividualBudgets`. Replace `individual_budgets` by `gauge_tensor_geometry` for the cyclic tensor identities, `gtg_convexity_bridge` for the doubling criterion, or `nonperturbative_rg_step` for crossover.

The [library imports](../../../ym/lean/MassGap/QuantumRigidity.lean), [statement audit](../../../ym/lean/MassGap/QuantumRigidity/StatementAudit.lean) and [axiom audit](../../../ym/lean/MassGap/QuantumRigidity/Audit.lean) specify the coverage of the aggregate check. A file in the same folder can have a separate build or audit. To inspect assumptions, read the theorem type alongside the definitions of its inputs. Kernel replay checks the implication with those inputs.

```sh
./verify.sh quantum-rigidity
sh checks/openai_continuum.sh
```

The [second check](../../../checks/openai_continuum.sh) concerns the [external interface adapter](../../../ym/lean/Wightman/OpenAIContinuumAdapter.lean). See its [scope](stripped_openai_continuum.md).

## Calculations and recorded outputs

Run a script from the repository root, for example `uv run python -B ym/experiments/quantum_rigidity.py`. The files below record symbolic calculations, numerical residuals and finite-volume simulations. Statistical errors, finite-size effects and model choices matter when interpreting them. Even agreement at machine precision tests only the selected inputs.

| Script | Output | Measurement |
|---|---|---|
| [quantum_rigidity.py](../../../ym/experiments/quantum_rigidity.py) | [quantum-rigidity.txt](../../../ym/data/quantum-rigidity.txt) | Symbolic & numerical check of the five rigidity mechanisms |
| [signed_continuation.py](../../../ym/experiments/signed_continuation.py) | [signed-continuation.txt](../../../ym/data/signed-continuation.txt) | $SU(4)$ Pauli-tensor algebra, Bochner limit, $SU(2)/SU(3)/SU(4)$ signed response, chord telescoping |
| [bare_rigidity.py](../../../ym/experiments/bare_rigidity.py) | [bare-rigidity.txt](../../../ym/data/bare-rigidity.txt) | Real 4D bare Wilson lattice MC comparing $SU(2), SU(3), SU(4)$ vs. $U(1)$ |
| [flow_strain.py](../../../ym/experiments/flow_strain.py) | [flow-strain.txt](../../../ym/data/flow-strain.txt) | Exact coupling-flow strain, Gromov flow optimization, thermodynamic characteristic ratio |
| [weak_coupling.py](../../../ym/experiments/weak_coupling.py) | [weak-coupling.txt](../../../ym/data/weak-coupling.txt) | Exact $SU(N)$ Hessian split, Wilson-flow strain (`compensation.md` §6), ladder $P_2'(\beta)$, thermal anisotropy |
| [bianchi_frustration.py](../../../ym/experiments/bianchi_frustration.py) | [bianchi-frustration.txt](../../../ym/data/bianchi-frustration.txt) | Exact symbolic + Haar MC closed 3-face $SU(N)$ Bianchi frustration ($U(1), SU(2), SU(3), SU(4), \dots, SU(\infty)$) |
| [vacuum_convexity.py](../../../ym/experiments/vacuum_convexity.py) | [vacuum-convexity.txt](../../../ym/data/vacuum-convexity.txt) | One-plaquette & 286-mode 3D Kogut–Susskind Bochner split, orientation fiber `r_fib(f1)`, $U(1)$ vs. $SU(2)$ vs. 2-well controls |
| [gauge_tensor.py](../../../ym/experiments/gauge_tensor.py) | [gauge-tensor.txt](../../../ym/data/gauge-tensor.txt) | Exact Strassen cyclic Bianchi norms, $K$-interlocking Bianchi law $\frac{1}{2m+1}$, Hamiltonian spin-network falsification check |
| [gtg_blocking.py](../../../ym/experiments/gtg_blocking.py) | [gtg-blocking.txt](../../../ym/data/gtg-blocking.txt) | Real 3D ($6^3$) & 4D ($4^4$) Wilson lattice blocked-cube Bianchi identity, non-Abelian commutator $C(R)$, and $\mathcal{R}_{\mathrm{GTG}}(R)$ across $U(1), SU(2), SU(3), SU(4)$ |
| [gtg_convexity.py](../../../ym/experiments/gtg_convexity.py) | [gtg-convexity.txt](../../../ym/data/gtg-convexity.txt) | Reported `1.75e-16` Riccati–Bochner Antisymmetric-Commutator Tax check & matched-smoothness 4D `6^4 → 3^4` MCRG doubling |
| [flow_rigidity.py](../../../ym/experiments/flow_rigidity.py) | [flow-rigidity.txt](../../../ym/data/flow-rigidity.txt) | Reported `1.61e-13` Weighted Korn–Bochner check, UV-flow closing `L²` shortfall, and 4D $U(1)$ vs. $SU(2)$ Wilson-flow strain & screening |
| [gtg_rigidity.py](../../../ym/experiments/gtg_rigidity.py) | [gtg-rigidity.txt](../../../ym/data/gtg-rigidity.txt) | Reported `<5e-11` quartic Bianchi wall, `<3e-12` Wilson-measure unit budget, and 4D $6^4$ continuous Wilson-flowed GTG ($U(1)$ vs. $SU(2)$) |
| [multiscale_luscher.py](../../../ym/experiments/multiscale_luscher.py) | [multiscale-luscher.txt](../../../ym/data/multiscale-luscher.txt) | 4D $4^4$ $U(1)$ vs. $SU(2)$ `plaq + rect + chair + sq2x2 + gtg` screening $R_{\mathrm{scr}}^2$, 3D chair strain sign-flip, and `2.46e-6` 4D $SU(2)$ GTG Laplacian check |
| [complex_luscher.py](../../../ym/experiments/complex_luscher.py) | [complex-luscher.txt](../../../ym/data/complex-luscher.txt) | Reported `<6e-16` Cauchy homology on $U(1) \hookrightarrow \mathbb{C}^*$, $SU(2) \hookrightarrow SL(2, \mathbb{C})$, order-2 $O(y^5)$ flow ($3385\times$ radius boost at $L=256$), and interacting $T^2 \hookrightarrow (\mathbb{C}^*)^2$ |
| [nonabelian_ir.py](../../../ym/experiments/nonabelian_ir.py) | [nonabelian-ir.txt](../../../ym/data/nonabelian-ir.txt) | Reported `<4e-15` Bianchi telescoping, Weyl toron gap, electric–magnetic duality & 4D $6^4$ $SU(2)$ vs. $U(1)$ Polyakov/opposite-slice MC |
| [paramagnetic_blocking.py](../../../ym/experiments/paramagnetic_blocking.py) | [paramagnetic-blocking.txt](../../../ym/data/paramagnetic-blocking.txt) | $S^3$ variance/TV/geodesic $W_1$, literal 4D lattice $H_{\mathrm{BG}}(B)$ diagonalization ($L=4..10$), and 4D $SU(2)$ Giusti–Meyer shifted-boundary MC |
| [block_dobrushin.py](../../../ym/experiments/block_dobrushin.py) | [block-dobrushin.txt](../../../ym/data/block-dobrushin.txt) | Exact all-$r$ $S^3$ $L^1$/TV sensitivity, 4D character-expansion $L^2$ polymer weights, and 4D $4^4 \to 2^4$ $SU(2)$ vs. $U(1)$ Swendsen-APE MCRG flow across $\beta \in [0.25, 2.80]$ |
| [crossover_w1.py](../../../ym/experiments/crossover_w1.py) | [crossover-w1.txt](../../../ym/data/crossover-w1.txt) | Directional Wasserstein estimates, plaquette coercivity and finite-block mixing tests |
| [gtg_crossover.py](../../../ym/experiments/gtg_crossover.py) | [gtg-crossover.txt](../../../ym/data/gtg-crossover.txt) | Rational Riccati barriers, character contraction tests and block coupling |
| [gtg_hard_cases.py](../../../ym/experiments/gtg_hard_cases.py) | [gtg-hard-cases.txt](../../../ym/data/gtg-hard-cases.txt) | Degree-4 Riccati $v_4$, temporal-axial Perron–Frobenius contraction, 4D $2^4$ O'Neill–GTG Ricci vs. Wilson Hessian falsification, and $2^4$-block small-field remainders |
| [shifted_boundary.py](../../../ym/experiments/shifted_boundary.py) | [shifted-boundary.txt](../../../ym/data/shifted-boundary.txt) | 1-plaquette curved Polchinski flow ($SU(2)$ vs. $U(1)$), 4D Wilson-flow gradient contraction, and $4^3\times 2$ Giusti–Meyer shifted vs. periodic plaquette energy |
| [polchinski_4d.py](../../../ym/experiments/polchinski_4d.py) | [polchinski-4d.txt](../../../ym/data/polchinski-4d.txt) | $S^3$ heat-kernel cut-locus Hessian check, exact 1-plaquette curved Polchinski Poincaré constant $C_P$ up to $\beta=2.2$, and embedded link-level stochastic localization operator norm growth on $2^3\times 2$ vs. $3^3\times 2$ |
| [polchinski_plaquettes.py](../../../ym/experiments/polchinski_plaquettes.py) | [polchinski-plaquettes.txt](../../../ym/data/polchinski-plaquettes.txt) | Exact 1-plaquette antipode Hessian ($-4$, 4D $-24\beta$), exact 2-plaquette shared-link $S^3$-quadrature Polchinski Hessian vs. additive bound, and 4D closed 2-surface character weights $u_{1/2}(\beta)$ across $\beta\in[0.22,3.0]$ |
| [asymptotic_freedom.py](../../../ym/experiments/asymptotic_freedom.py) | [asymptotic-freedom.txt](../../../ym/data/asymptotic-freedom.txt) | Literal 4D $SU(2)$ vs. $U(1)$ constant-flux paramagnetic instability and 1-loop `covLap4D` log-det anti-screening verification |
| [open_conjectures.py](../../../ym/experiments/open_conjectures.py) | [open-conjectures.txt](../../../ym/data/open-conjectures.txt) | Open-conjecture acid tests: Lieb–Sokal $O(3)/O(4)$ Lee–Yang (`0/12` RHP zeros), Gross pinned-bridge gap ($U(1)$ collapses `0.81→0.0058`, $SU(2)$ stays $\ge 4/3$), Barry Simon 5C $O(3)/O(4)$ monotonicity |
| [block_decimation.py](../../../ym/experiments/block_decimation.py) | [block-decimation.txt](../../../ym/data/block-decimation.txt) | 2D/3D/4D $2^d$ block metastability ($SU(2)$ vs. $U(1)$) and 4D Migdal–Kadanoff exponent-$r$ flow check |
| [quaternionic_gap.py](../../../ym/experiments/quaternionic_gap.py) | [quaternionic-gap.txt](../../../ym/data/quaternionic-gap.txt) | 200-trial 4D 8-link site-star $K_{2,2,2,2}$ check (`1/200` non-Abelian spurious), exact $N$-link pinned $SU(2)$ bridge Hessian spectrum (`<7e-6` error) |
| [block_rg.py](../../../ym/experiments/block_rg.py) | [block-rg.txt](../../../ym/data/block-rg.txt) | Falsification of 4D block-RG extension: `[0,2]^4` 8-link star (`2/50` spurious at $\epsilon=0.6$) & 152-link interior (`3/15` at $\epsilon=0.5$), $\mathbb{Z}_2$ $K_4$ degenerate wells (`5/40`), 4D star harmonic sensitivity `2.0000 > 1` |
| [migdal_kadanoff.py](../../../ym/experiments/migdal_kadanoff.py) | [migdal-kadanoff.txt](../../../ym/data/migdal-kadanoff.txt) | Exact 4D $SU(2)$ Migdal ($\Delta\beta \to +3/8$) & Kadanoff ($\Delta\beta \to +3/2$) large-$\beta$ wrong-sign (screening) shift table |

The last two labs include conjectural constants and failed tests. For example, the first candidate rational lower barrier in the [simplification run](../../../ym/data/gtg-crossover.txt) has a residual numerator $15r^2-30r$, negative on $(0,2)$. See the [crossover note](crossover.md) for the corresponding Lean hypotheses.
