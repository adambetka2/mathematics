# mathematics

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

**Start here:** read [docs/index.md](docs/index.md) (full module & proof map), [docs/controls.md](docs/controls.md) (compact dead ends & negative controls), and [ym/main/readme.md](ym/main/readme.md) (Yang–Mills main proof hub).

| Area | Conjecture / problem | Status | What is proved in Lean 4 | Entry |
| --- | --- | --- | --- | --- |
| **Gromov** | 76 · Cartan rigidity | 🟢 Proved | Generic Euclidean immersions for $q<s$ are locally (and globally on connected domains) unique up to rigid motion. | [76-rigidity](76-rigidity/readme.md) |
| **Gromov** | 77 · Infinitesimal inversion & lifting | 🟢 Proved | Generic finite-order differential right inverse for $q>s$; impossible for $q\le s$; short parametric lifting on compact families. | [77-micro](77-micro/readme.md) |
| **Gromov** | De Leo · Smooth local openness | 🟢 Proved | For $q>s$, generic immersions realize every sufficiently small smooth metric perturbation. | [openness](openness/readme.md) |
| **Gromov** | 77 · Multiplicity & Hilbert cube | 🟢 Proved ($q>s$) | Bending derivative density $m_k/k^n\to q-s$ and Hilbert-cube $[0,1]^{\mathbb N}$ families of noncongruent realizations in any patch. | [77-multiplicity](77-multiplicity/readme.md) · [multiplicity](conjectures/lean/wave3/multiplicity/proof.lean) |
| **Gromov** | 42 · Curved targets (analytic / cocompact / algebraic) | 🟢 Proved | Generic infinitesimal inversion, openness & lifting for all $n\ge 1, q>s$ on locally analytic cocompact or `FiniteAlgebra` targets (any signature). | [42-curved](42-curved/readme.md) · [analytic_targets](conjectures/lean/wave3/analytic_targets/arbitrary.lean) |
| **Gromov** | 42 · Arbitrary smooth nondegenerate targets | 🟡 Partial | Proved for all $q>s$ through $n\le 10$, plus $n\le 2r+8$ ($12\to 80$), $16\to 139$; at $11\to 67$ moving obstruction excluded (reduced to `Dilation.Lift`). | [42-nonlinear](42-nonlinear/readme.md) |
| **Gromov** | 55 · Elliptic surface immersions | 🔴 Disproved | Disproved on the Bolza hyperbolic disk quotient in $\mathbb R^4$ (no invariant positive-definite unit normal). | [elliptic_surfaces](conjectures/lean/wave3/elliptic_surfaces/bolza.lean) |
| **Gromov** | 81A · Automatic analyticity | 🔴 Disproved | Explicit smooth non-analytic isometric immersions of $S^n\to\mathbb R^q$ for all $n\ge 2, q\ge n+2$. | [analyticity](conjectures/lean/wave3/analyticity/proof.lean) |
| **Gromov** | 45, 59, 60, 46 · Entire powers, weighted powers, Nash twist & Stein | 🟢 Proved | Polynomial realizations over $\mathbb C$ (and odd reals + even obstruction) for all $p\ge 2$, entire polynomial Nash twist, and Stein retract theorem. | [conjectures](conjectures/readme.md) |
| **Gromov** | 13, 28, 15, 24, 25, 54 · Differential Waring, exact cubes & topology | 🟢 Proved | Pointwise bounds $pS_p+n\le m(n,p)\le\min(p(S_p+S_{p-1}),(p+1)(S_p+1))$, global manifold bounds $(p+2)(S_p+n)$ & $5(S_3+n)$, stable null-homotopy & formal realizations. | [higher-pde](higher-pde/readme.md) · [conjectures](conjectures/readme.md) |
| **Gromov** | 33, 38, 39, 58, 73–75 · Diffeomorphisms, split signature, quadrics & $\Psi_2$ | 🟢 Proved | Local ambient diffeomorphisms (G33), split order-zero bounds (G38), horosphere quadric (G39), G58/G74/G75 lower bounds, all-points & periodic openness for $\Psi_2$ (G73–74). | [higher-pde](higher-pde/readme.md) · [conjectures](conjectures/readme.md) |
| **Gromov** | 78 · Equal metrics | 🟡 Partial | Smooth $C^0$-dense equal-metric $m$-tuples on compact $K\subset\mathbb R^n$, $T^n$ ($q>s$), and embedded manifolds; sharp isotropic obstructions disproved for $2q\le s+n$ and $q=n$. | [78-metrics](78-metrics/readme.md) |
| **De Leo** | Conjecture 1 · $k$-free maps on $T^2$ | 🟢 Proved | Smooth $k$-free maps $T^2\to\mathbb R^{\binom{k+2}{2}-1}$ constructed for **every $k\ge 2$** (closing $k\ge 7$, 4-kernel replayed). | [higher_freeness](conjectures/lean/wave3/higher_freeness/conjecture.lean) |
| **De Leo** | Formal homotopy classes on $T^n$ | 🟢 Proved | **Every** smooth periodic formal frame $T^n\to GL_{n(n+3)/2}(\mathbb R)$ ($n\ge 2$) is homotopic to a genuine smooth free map. | [homotopy_classes](conjectures/lean/wave3/homotopy_classes/proof.lean) |
| **De Leo** | G22 · Free tori, cross-free classification & partial freeness | 🟢 Proved | Critical free maps on all $T^n$, complete cross-free classification $P_{m,n}\ne\varnothing \iff m,n\ge 2$ (incl. $(2,3),(3,3)$), and partial freeness composition. | [free_tori](conjectures/lean/wave3/free_tori/classification.lean) · [mixed_hessian](conjectures/lean/wave3/mixed_hessian/proof.lean) |
| **Embeddings** | Local Riemannian & 4D Lorentzian $\mathbb R^{10,1}$ embeddings | 🟢 Proved | Smooth Riemannian germs in $\mathbb R^{s+n}$ ($\mathbb R^4$ for surfaces); every 4D $(3,1)$ spacetime germ locally in $\mathbb R^{10,1}$ via 7 null bends; conformal threshold $q\ge s$; global $\mathbb R^{11,11}$. | [local](local/readme.md) · [lorentz](lorentz/readme.md) |
| **PDEs** | Monge–Ampère / von Kármán flexibility | 🟢 Proved | All-points smooth local openness above $k>n(n-1)/2$ realizing $\delta R = -C_2(e)$. | [higher-pde](higher-pde/readme.md) |
| **Coloring** | Kaul–Mudrock Question 7 (DP coloring) | 🟡 Disproof | Explicit 20-vertex 4-cube + face-centers counterexample: Lean proves non-polynomiality of Whitney expansion; rank-$\le 3$ table checked symbolically outside Lean. | [coloring](coloring/readme.md) |
| **Constraints** | Einstein constraints, sharp cost law & Borsuk–Ulam | 🟢 Proved | Augmented $F_x^+$ recovery past KID rank loss; sharp shrinking-ball cost $\Theta(r^{-3}(|t|+r)^{-1})$ with exact 3-background dominance; Borsuk–Ulam finite-observation obstruction; BCS formal vacuum jet density. | [constraints](constraints/readme.md) · [killing_data](conjectures/lean/wave3/killing_data/proof.lean) |
| **Constraints** | Yang–Mills Gauss law & Oh–Tataru extension | 🟢 Proved / 🟡 Partial | Gauge-covariant order-$\le 3$ inverse via $D_A^2 F_A$; flat 3-charge obstruction ($\Theta(1/|\varepsilon|)$); 4D critical $L^2$ covariant Hardy & annular electric extension. | [constraints](constraints/readme.md) · [gauss_extension](conjectures/lean/wave3/gauss_extension/annulus.lean) |
| **Quantum** | Quantum rigidity, finite pulse control & dGTG | 🟢 Proved | Sharp $k$-sequence pulse observability, minimax qubit uncertainty, OS transfer repair `↔` gap, dynamical GTG nested depth-independent overlap (`gtg/scales`) & gauge-covariant transfer kernels. | [quantum](quantum/readme.md) · [docs/quantum/gtg.md](docs/quantum/gtg.md) |
| **Yang–Mills** | Continuum Wightman & local Clay reductions | 🟡 Open (wired) | Pinned `OpenAI-YM-20261104` run closure (`all_pinned`) reduces sharp `Edge T γ` to ONE stress-pair drop (`shift_stress`), shifted seam (`shift_edge`), odd-slab dGTG (`shift_gtg`), transverse block (`shift_block`), moving register, or harmonic pin capture; standalone `FinalV2.Problem` & local `Final.Problem` wired. | [ym/main](ym/main/readme.md) |
| **Yang–Mills** | 4D $SU(2)$ lattice gap, transfer operator & all-group Clay track | 🟢 Proved (fixed / strong) | All-$\beta\ge 0$ compact positive simple-vacuum Lüscher transfer operator + Mercer trace; uniform 4D $SU(2)$ gap pushed to $\beta<\sqrt{3}/9$ ($\sqrt{3}/7$ temporal gauge, $0.2122$ Barta–Darboux); exact $Z$-preserving $2^k$ Balaban blocking + zero-degree complex KP; all-simple-group `Torus.one_box` & Shearer/LLL disc. | [ym/main/routes.lean](ym/main/routes.lean) · [docs/index.md](docs/index.md) |
| **Yang–Mills** | Scale-anomaly shield, nonlocal IWF strain & odd-slab dGTG | 🟢 Proved (bridges) | Bulk-cancelled real-axis $\Delta\mathcal C_k=P_k''$ 5-way `↔` gap equivalence; Weighted Korn–Bochner–Rigidity & scale-$R=\alpha L$ UV-tracking closing $L^2$ shortfall; exact Stage-2 Casimir split, non-perturbative Integrated Wilson-Flow (`99.55%` bulk screening), $z=2$ `50.5%` horizontal headroom; conditional interior-integration Gram monotonicity & Fourier block odd-slab dGTG. | [docs/ym/scale-anomaly-shield.md](docs/ym/scale-anomaly-shield.md) · [docs/ym/abandoned-threads-revisit.md](docs/ym/abandoned-threads-revisit.md) |
| **Yang–Mills** | Confinement, Chatterjee Problems & IR vacuum refutations | 🟢 / 🔴 Mixed | Formalized Chatterjee center-symmetry $\Rightarrow$ confinement & all-$\beta$ Tomboulis–Yaffe inequality; **disproved** Chatterjee Problem 5.1 radial limit (`anisotropy.lean`), 4.1/5.2 $U(5)$ scope, Cornwall (2007), Greensite horizontal $C^2$ Hessian, and Hong et al. sum-rule proxies; proved Banks–Zaks / $\mathcal N=2$ SW 2-point IR-CFT traps. | [docs/ym/reports.md](docs/ym/reports.md) · [docs/controls.md](docs/controls.md) |

---

## License & citation

Licensed under the **MIT License** ([license](license)). Third-party Apache-2.0 specification modules under [ym/main/v2](ym/main/v2) retain their original `LICENSE` and `NOTICE`.

**Citation requirement:** If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including Gauge Tensor Geometry / dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized Gromov / De Leo / Yang–Mills proofs), cite this repository as:

```bibtex
@misc{betka2026mathematics,
  author       = {Adam Betka},
  title        = {mathematics: Formalized Conjectures in Differential Geometry, Nonlinear PDEs, and Yang--Mills Mass Gap},
  year         = {2026},
  howpublished = {\url{https://github.com/adambetka2/gromov-conjectures}},
  note         = {Lean 4 formalizations and research notes}
}
```
