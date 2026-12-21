# Results & literature formalizations (`results/`)

62+ folders in searchable `<author>-<topic>` layout covering ProofAtlas mathematical physics / spectral / probability conjectures, Gromov, De Leo, Kaul–Mudrock, Duhamel–Cazenave, Chatterjee, Oh–Tataru, and General Relativity. The **Literature status** column separates genuinely open problems from formalizations of already-published papers and quantifier/scope checks.

Build the 50-target bundle: `lake build Results`. Independent 4-kernel replays:
- Haldane #056 (Spin-2 Large-$D$ $D \ge 7.8$, 4-Corner, Schur RG, 4D YM `(2t)³×t`): `sh results/haldane-full-conjecture/verify.sh` · `sh results/haldane-spin-2-chain/verify.sh`
- Peres #455 (Vertex-transitive expander cutoff, 62 theorems): `sh results/vertex-transitive-expander-cutoff/verify.sh`
- Plurality #396 ($q = 3$ zero-quadrature $\rho \le 0.45$ + gauge $\rho \le 0.738$): `sh results/plurality-is-stablest/verify.sh`
- Lieb–Thirring #263 (sharp radial $d \ge 6$, 3D $\ell \ge 1$, anisotropy rigidity): `sh results/lieb-thirring-radial-sharp/verify.sh`
- De Leo Conjecture 1 ($k \ge 7$): `sh results/de-leo-k-free-tori/verify.sh`
- De Leo formal homotopy classes ($n \ge 3$): `sh results/de-leo-formal-homotopy-classes/verify.sh`
- Gromov 55 on Bolza quotient: `sh results/gromov-55-elliptic-surfaces-bolza/verify.sh`
- Kaul–Mudrock Question 7 (DP coloring): `./verify.sh dp-coloring`

## ProofAtlas Open Problems Campaign (Mathematical Physics, Spectral Theory & Probability)

| Folder | Topic | Literature status (Dec 2026) | Lean status (4-kernel verified) | Entry |
| --- | --- | --- | --- | --- |
| [haldane-full-conjecture](haldane-full-conjecture/) | ProofAtlas #056 · Full Haldane Conjecture ($\forall S \in \mathbb{Z}_{\ge 1}$) | **Open** (OpenAI Sept 2026 proved $S = 1$ only) | **Partial** (55 roots, `28,375` decls: Spin-2 Large-$D$ $D \ge 7.8$ at $L_0=12$, 80.4% exact $D=0$ $L=8$ gap via Schur RG, 4D YM `100×` & `8×`-smaller `(2t)³×t` upgrades, Spin-1/2 TB RP no-go) | [README.md](haldane-full-conjecture/README.md) |
| [haldane-spin-2-chain](haldane-spin-2-chain/) | ProofAtlas #056 · Spin-2 post-squaring purity bootstrap & quantum strain | **Open** (Spin-2 $D = 0$ open) | **Partial** (29 roots, `41,426` decls: post-squaring `1/35` 4D YM & `1/9` 1+1D, quantum dressed strain, Spin-2 $D \ge 20$) | [README.md](haldane-spin-2-chain/README.md) |
| [vertex-transitive-expander-cutoff](vertex-transitive-expander-cutoff/) | ProofAtlas #455 · Peres Vertex-Transitive Expander Cutoff | **Open** (beyond $\kappa \ge 0$, Salez / Pedrotti–Salez `2607.05345`) | **Partial** (62 roots, 8,556 LOC, `44,109` decls: all weakly symmetric & weighted-product expanders, universal time-Fisher $\le 1/t$, universal $H'' \le 0$, supermodular L–R surface, Local-KL Bihari, Jensen-gap cancellation, shift-Lipschitz & local-Poincaré no-go barriers) | [README.md](vertex-transitive-expander-cutoff/README.md) |
| [plurality-is-stablest](plurality-is-stablest/) | ProofAtlas #396 · Plurality Is Stablest / Gaussian Simplex ($q \ge 3$) | **Open** (Heilman Aug 2026 `2608.00333`: $q = 3, \rho \le 0.40$) | **Partial / Record** (29 roots, 11,326 LOC, `52,209` decls: **100% zero-quadrature pure-Lean $q = 3, \rho \in (0, 0.45]$**, Lean algebra + quadrature $\rho \le 0.738$, Bellman & Riesz–Baernstein $\pi^2/12 < 1 < \pi^2/9$ no-go theorems) | [README.md](plurality-is-stablest/README.md) |
| [lieb-thirring-radial-sharp](lieb-thirring-radial-sharp/) | ProofAtlas #263 · Sharp 3D Lieb–Thirring Conjecture ($L_{1,3} = \frac{1}{15\pi^2}$) | **Open** (Read–Schulz Sept 2026 `2609.10478`: $L_{1,d} \le \frac{2}{\sqrt{3}} L_{1,d}^{\mathrm{cl}}$) | **Partial** (25 roots, `47,902` decls: exact `1.000000 · L_cl` for radial $d \ge 6$, $SO(d_1)$-invariant $d_1 \ge 6$, 3D non-$s$-wave $\ell \ge 1$, anisotropic 3D states outside $(0.1494, 0.5625)$ beating $\frac{2}{\sqrt{3}}$ for all $\alpha \neq 1/3$, $d$-D Brenier quadratic collapse & $\mathrm{SL}_d$ obstruction) | [README.md](lieb-thirring-radial-sharp/README.md) |

## Core Gromov, PDE, embedding & graph-theory libraries

| Folder | Topic | Literature status | Lean status | Entry |
| --- | --- | --- | --- | --- |
| [gromov-76-cartan-rigidity](gromov-76-cartan-rigidity/) | Infinitesimal & local Cartan rigidity ($q < s_n$) | **Published** (Hanyu Liu, `hexagon:2612.00183v1`, Dec 2026) | Proved | [README.md](gromov-76-cartan-rigidity/README.md) |
| [gromov-77-microflexibility](gromov-77-microflexibility/) | Infinitesimal inversion & microflexibility ($q > s_n$) | **Published** (R. De Leo, `arXiv:1711.01709`, *Asian J. Math.* 2019) | Proved | [README.md](gromov-77-microflexibility/README.md) |
| [de-leo-smooth-openness](de-leo-smooth-openness/) | Smooth local openness of Euclidean metric operator ($q > s_n$) | **Published** (R. De Leo, `arXiv:1711.01709`, *Asian J. Math.* 2019) | Proved | [README.md](de-leo-smooth-openness/README.md) |
| [gromov-77-multiplicity](gromov-77-multiplicity/) | Bending derivative density & multiplicity cubes ($q > s_n$) | **Open in literature** | Proved | [README.md](gromov-77-multiplicity/README.md) |
| [gromov-78-equal-metrics](gromov-78-equal-metrics/) | Equal induced metrics ($C^0$-dense tuples & obstructions) | **Open in literature** | Partial | [README.md](gromov-78-equal-metrics/README.md) |
| [gromov-42-curved-targets](gromov-42-curved-targets/) | Curved-target infinitesimal inversion (analytic / algebraic / smooth) | **Open in literature** (De Leo 2019 treats Euclidean targets only) | Proved (analytic/algebraic + $n \le 9$) | [README.md](gromov-42-curved-targets/README.md) |
| [gromov-42-smooth-targets](gromov-42-smooth-targets/) | Nonlinear curved-target openness & lifting ($10 \to 56$, $12 \to 80$, $16 \to 139$) | **Open in literature** ($11 \to 67$ remains open) | Partial | [README.md](gromov-42-smooth-targets/README.md) |
| [gromov-higher-order-pde](gromov-higher-order-pde/) | Gromov 73–74 ($\Psi_2$), Differential Waring (G13–15, G53) & smooth Monge–Ampère / von Kármán | **Open questions** (Gromov 2017; smooth all-points von Kármán extension) | Proved | [README.md](gromov-higher-order-pde/README.md) |
| [gromov-local-embeddings](gromov-local-embeddings/) | Regular flat germs, $T^3 \to \mathbb{R}^7$ perturbation obstruction, sharp conformal threshold & Gromov 75 | **Mixed** (4D $\mathbb{R}^{10,1}$ published by Long `2611.10598`; $T^3 \to \mathbb{R}^7$ & G75 open) | Proved / partial | [README.md](gromov-local-embeddings/README.md) |
| [gromov-lorentzian-lifting](gromov-lorentzian-lifting/) | Global split-signature $\mathbb{R}^{q,q}$ embeddings & Lorentzian lifting / Cartan rigidity | **Mixed** (algebraic $\mathbb{R}^{q,q}$ Gromov p. 38; indefinite extensions) | Proved | [README.md](gromov-lorentzian-lifting/README.md) |
| [kaul-mudrock-dp-coloring](kaul-mudrock-dp-coloring/) | Kaul–Mudrock Question 7 · DP color eventual polynomiality (`arXiv:1904.07697`) | **Open in literature** (bipartite proved in `2608.02335`) | Computer-assisted disproof | [README.md](kaul-mudrock-dp-coloring/README.md) |
| [duhamel-cazenave-spectral-graphs](duhamel-cazenave-spectral-graphs/) | 13 Duhamel–Cazenave spectral graph inequalities (`arXiv:2611.03879`) | **Open corpus items** (13 inequalities via one shared cycle theorem + 18 controls) | Paper + Lean trace core | [README.md](duhamel-cazenave-spectral-graphs/README.md) |

## De Leo free maps & tori

| # | Target | Literature status | Lean status | Lean entry |
| --- | --- | --- | --- | --- |
| 26 | De Leo, Conjecture 1 ($k$-free maps on $T^2$) | **Open for $k \ge 7$** (`arXiv:2605.24610` p. 24; $k \le 6$ in paper) | **Proved for every $k \ge 2$** | [higher_freeness/conjecture.lean](de-leo-k-free-tori/lean/higher_freeness/conjecture.lean) |
| 27 | De Leo, formal homotopy classes of free maps on $T^n$ | **Open for $n \ge 3$** (`arXiv:2605.24610` pp. 38–39) | **Proved for every $n \ge 2$** | [homotopy_classes/proof.lean](de-leo-formal-homotopy-classes/lean/homotopy_classes/proof.lean) |
| 25 | G22, De Leo critical free maps on all tori | **Published** (`arXiv:2609.23172`, Thm. 1); Remark 6 $(2,3)$ **open** | **Proved** + all cross dimensions classified | [free_tori/proof.lean](de-leo-gromov-22-free-tori/lean/free_tori/proof.lean) · [classification.lean](de-leo-gromov-22-free-tori/lean/free_tori/classification.lean) |
| 33 | De Leo, cross-free maps with two odd factors | **Open extension** (`arXiv:2609.23172` Remark 6) | **Proved** (including $(2,3),(3,3)$) | [mixed_hessian/proof.lean](de-leo-cross-free-odd-tori/lean/mixed_hessian/proof.lean) |
| 31 | De Leo, partial immersions to partially free maps | **Published paper formalization** (`arXiv:1010.5362`, 2010) | **Proved** | [partial_freeness/proof.lean](de-leo-partial-freeness/lean/partial_freeness/proof.lean) |
| 32 | De Leo, free embeddings of closed surfaces in $\mathbb{R}^5$ | **Published paper formalization** (`arXiv:2605.24610`, 2026) | **Partial** (connected sums proved; surface classification external) | [free_surfaces/proof.lean](de-leo-free-surfaces-r5/lean/free_surfaces/proof.lean) |

## Gromov differential powers, Waring & Nash twists

| # | Target | Literature status | Lean status | Lean entry |
| --- | --- | --- | --- | --- |
| 1 | G45, entire differential powers | **Open question** (Gromov 2017 p. 43) | **Proved** (complex polynomials, all $p \ge 2$) | [differential_powers/proof.lean](gromov-45-entire-differential-powers/lean/differential_powers/proof.lean) |
| 2 | G60, entire Nash twist | **Open question** (Gromov 2017 p. 51) | **Proved** (polynomial twist, all $p \ge 2$) | [nash_twist/proof.lean](gromov-60-entire-nash-twist/lean/nash_twist/proof.lean) |
| 3 | G59, polynomial & entire weighted powers | **Open question** (Gromov 2017 p. 50) | **Proved** (complex & odd real classification + even obstruction) | [weighted_powers/proof.lean](gromov-59-weighted-differential-powers/lean/weighted_powers/proof.lean) |
| 4 | G46, Stein sources | **Open question** (Gromov 2017 p. 43) | **Proved** (retract presentation; Docquier–Grauert external) | [stein_sources/proof.lean](gromov-46-stein-differential-powers/lean/stein_sources/proof.lean) |
| 7 | G13, differential Waring on manifolds | **Open question** (Gromov 2017 p. 9) | **Bounds proved** ($(p+2)(S_p+n)$ compact, $2p(S_p+n)$ general; min open) | [differential_waring/proof.lean](gromov-13-differential-waring/lean/differential_waring/proof.lean) |
| 8 | G28, exact cubes | **Open question** (Gromov 2017 p. 35) | **Bounds proved** ($5(S_3+n)$ compact, $6(S_3+n)$ general; min open) | [exact_cubes/proof.lean](gromov-28-exact-cubes/lean/exact_cubes/proof.lean) |
| 9 | G15, topology of odd-power representations | **Open question** (Gromov 2017 p. 11) | **Proved** (stable null-homotopy) | [representation_topology/proof.lean](gromov-15-power-representation-topology/lean/representation_topology/proof.lean) |
| 10 | G24, formal realizations | **Open question** (Gromov 2017 p. 34) | **Proved** (continuous manifold solutions at $S_p+n$) | [formal_realizations/proof.lean](gromov-24-formal-realizations/lean/formal_realizations/proof.lean) |
| 11 | G25, topology of formal section spaces | **Open question** (Gromov 2017 p. 34) | **Proved** (stable null-homotopy) | [section_topology/proof.lean](gromov-25-formal-section-topology/lean/section_topology/proof.lean) |
| 21 | G44, minimum number of powers | **Open question** (Gromov 2017 p. 43) | **Partial** (null planes & quadratics excluded; $5 \le l \le 6$ at $p=3$ open) | [minimum_width/general_quadratic.lean](gromov-44-minimum-power-width/lean/minimum_width/general_quadratic.lean) |
| 23 | G53, higher-degree local realization | **Already in repo** (`higher-pde`) | Already on `main` | [local_realization/README.md](gromov-53-local-power-realization/README.md) |
| 24 | G54, globalization of odd-degree realization | **Open question** (Gromov 2017 p. 48) | **Partial** (compact realization proved; scaling open) | [globalization/proof.lean](gromov-54-odd-degree-globalization/lean/globalization/proof.lean) |

## Gromov isometric immersions, curved targets & PDEs

| # | Target | Literature status | Lean status | Lean entry |
| --- | --- | --- | --- | --- |
| 30 | G55, elliptic surface immersions | **Open question** (Gromov 2017 p. 48) | **Disproved** on the Bolza hyperbolic disk quotient | [elliptic_surfaces/bolza.lean](gromov-55-elliptic-surfaces-bolza/lean/elliptic_surfaces/bolza.lean) |
| 14 | G81A, automatic analyticity | **Negative-range boundary example** (Gromov 2017 p. 70 asks for sufficient conditions) | Explicit non-analytic $S^n \to \mathbb{R}^q$ ($q \ge n+2$) | [analyticity/proof.lean](gromov-81a-automatic-analyticity/lean/analyticity/proof.lean) |
| 6 | G77 (2nd), global multiplicity | **Open question** (Gromov 2017 p. 69) | **Proved** (Hilbert cube $[0,1]^{\mathbb{N}}$ for $q > s_n$; critical case open) | [multiplicity/proof.lean](gromov-77-hilbert-cube-multiplicity/lean/multiplicity/proof.lean) |
| 15 | G33, ambient diffeomorphisms | **Open question** (Gromov 2017 p. 36) | **Proved** (local realization for compact embedded $M^n$) | [ambient_diffeomorphisms/proof.lean](gromov-33-ambient-diffeomorphisms/lean/ambient_diffeomorphisms/proof.lean) |
| 16 | G73, periodic higher metric maps $\Psi_2$ | **Open question** (Gromov 2017 p. 67) | **Proved** (all-points openness on $T^n$) | [periodic_metrics/proof.lean](gromov-73-periodic-higher-metrics/lean/periodic_metrics/proof.lean) |
| 20 | G42, cocompact locally analytic targets | **Open question** (Gromov 2017 p. 42) | **Proved** (arbitrary atlas, all $q > s_n$) | [analytic_targets/arbitrary.lean](gromov-42-cocompact-analytic-targets/lean/analytic_targets/arbitrary.lean) |
| 12 | G38, universal split-signature formulas | **Open question** (Gromov 2017 p. 38) | **Partial** (order-zero bounds $q_- \ge s, q_+ \ge s+n$; algebraic endpoint open) | [split_signature/proof.lean](gromov-38-split-signature-formulas/lean/split_signature/proof.lean) |
| 13 | G39, other algebraic targets (quadrics) | **Open question** (Gromov 2017 p. 39) | **Partial** (horosphere example proved; general targets open) | [quadrics/proof.lean](gromov-39-quadric-targets/lean/quadrics/proof.lean) |
| 17 | G74, minimum target dimension | **Open question** (Gromov 2017 p. 67) | **Partial** (jet lower bound $q \ge s + S_4$; equality open) | [jet_dimension/smooth.lean](gromov-74-higher-metric-dimension/lean/jet_dimension/smooth.lean) |
| 18 | G58, mixed Nash decomposition | **Open question** (Gromov 2017 p. 50) | **Partial** (jet + Spencer inversion obstructions; existence at equality open) | [mixed_decomposition/proof.lean](gromov-58-mixed-nash-decomposition/lean/mixed_decomposition/proof.lean) |
| 19 | G75, weighted pullbacks | **Open question** (Gromov 2017 p. 68) | **Partial** (lower bound $\sum(q_i+1) \ge s$; positive conformally flat open) | [weighted_pullbacks/smooth.lean](gromov-75-weighted-pullbacks/lean/weighted_pullbacks/smooth.lean) |
| 5 | G78, equal metrics on surfaces | **Open question** (Gromov 2017 p. 69) | **Partial** (compact sources embedded in $\mathbb{R}^d$) | [equal_metrics/proof.lean](gromov-78-equal-metrics-surfaces/lean/equal_metrics/proof.lean) |
| 22 | G42, arbitrary smooth targets ($11 \to 67$) | **Open question** (Gromov 2017 p. 42) | Pending (Frobenius rigidity reduction WIP) | [smooth_targets/README.md](gromov-42-eleven-to-sixty-seven/README.md) |
| 28 | G2, real-analytic parallelizable manifolds | **Open question** (Gromov 2017 p. 4) | **Partial** (analytic warped tori) | [analytic_immersions/proof.lean](gromov-2-analytic-parallelizable/lean/analytic_immersions/proof.lean) |
| 29 | G21, smooth fibration | **Open question** (Gromov 2017 p. 16) | **Partial** (circle transport) | [fibration/proof.lean](gromov-21-smooth-fibration/lean/fibration/proof.lean) |
| 36 | Smooth all-points von Kármán flexibility (cf. Lewicka `arXiv:2210.04363`) | **Already in repo** (`higher-pde`; Lewicka studies weak $C^{1,\alpha}$ solutions) | Already on `main` | [strain_correction/audit.lean](lewicka-von-karman-strain-flexibility/lean/strain_correction/audit.lean) |
| 40 | Long, smooth local 4D embedding | **Published paper formalization** (`arXiv:2611.10598`, Nov 2026) | **Partial** (Gram & quartic certificates) | [local_embedding/proof.lean](long-4d-local-isometric-embedding/lean/local_embedding/proof.lean) |
| 41 | Yang–Wang, global smooth embedding in $s+28$ | **Published paper formalization** (`hexagon:2611.00153v1`, Nov 2026) | **Partial** (uniform correction estimates) | [global_embedding/family.lean](yang-wang-global-isometric-embedding/lean/global_embedding/family.lean) |

## Yang–Mills, gauge theory & general relativity

| # | Target | Literature status | Lean status | Lean entry |
| --- | --- | --- | --- | --- |
| 39 | Chatterjee (`arXiv:2006.16229`), center symmetry $\Rightarrow$ confinement | **Published paper formalization** (Chatterjee 2020) | **Proved** (fundamental 4D $SU(2)$, all $\beta$) | [center_symmetry/proof.lean](chatterjee-center-symmetry-confinement/lean/center_symmetry/proof.lean) |
| 34 | Chatterjee 4.1, unrestricted area-law quantifier | **Quantifier scope check** ($SU(2) \hookrightarrow U(5)$ reducible padding; does not touch fundamental rep) | Verified scope check | [area_quantifier/proof.lean](chatterjee-4-1-area-quantifier/lean/area_quantifier/proof.lean) |
| 35 | Chatterjee 5.2, unrestricted continuum ansatz | **Quantifier scope check** (same $SU(2) \hookrightarrow U(5)$ padding) | Verified scope check | [continuum_quantifier/proof.lean](chatterjee-5-2-continuum-quantifier/lean/continuum_quantifier/proof.lean) |
| 38 | Oh–Tataru, YM excision & extension | **Published paper formalization** (`arXiv:1709.08604`, 2017) | **Partial** (4D critical $L^2$ covariant Hardy & annular extension) | [gauss_extension/annulus.lean](oh-tataru-yang-mills-excision/lean/gauss_extension/annulus.lean) |
| 42 | Hong et al., scalar glueball Casimir scaling | **Open conjecture** (`arXiv:1705.00286`) | **Partial** (exact spectral-limit equivalence) | [casimir_scaling/proof.lean](hong-glueball-casimir-scaling/lean/casimir_scaling/proof.lean) |
| 45 | Wilson confinement for fundamental $SU(2)$ | **Open problem** (`arXiv:1803.01950`) | **Partial** (all-$\beta$ time decay + conditional area law) | [confinement/proof.lean](wilson-su2-fundamental-confinement/lean/confinement/proof.lean) |
| 37 | Beig–Chruściel–Schoen, nongeneric KIDs | **Published paper formalization** (`gr-qc/0403042`, 2005) | **Partial** (open dense formal vacuum 1-jet exclusion) | [killing_data/proof.lean](beig-chrusciel-schoen-killing-data/lean/killing_data/proof.lean) |
| 43 | Touati, reverse Burnett for null dusts | **Published paper formalization** (`arXiv:2402.17530`, 2024) | **Partial** (2-term beam expansion & flat repair) | [null_dust/flat.lean](touati-reverse-burnett-null-dust/lean/null_dust/flat.lean) |
| 44 | Huneau–Luk, reverse Burnett beyond $U(1)$ | **Open problem** (beyond `arXiv:2506.21779`) | **Partial** (combinatorial interaction avoidance) | [reverse_burnett/interactions.lean](huneau-luk-reverse-burnett/lean/reverse_burnett/interactions.lean) |

See [docs/results/priority.md](../docs/results/priority.md) and [docs/plan/targets.md](../docs/plan/targets.md) for full scope notes.
