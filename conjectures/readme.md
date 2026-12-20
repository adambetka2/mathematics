# Open-problem results (`conjectures/`)

Core Gromov Lean libraries (`42-curved`, `42-nonlinear`, `76-rigidity`, `77-micro`, `77-multiplicity`, `78-metrics`) alongside 45 literature targets systematically audited and formalized in Lean 4 (**44 of 45 reviewed:** 25 proved, 4 disproved, 13 partial, 2 previously public, 1 pending).

Build the 45-target bundle: `lake build Conjectures`. Independent kernel replays:
- De Leo Conjecture 1: `sh conjectures/higher_freeness/verify.sh`
- De Leo formal homotopy classes: `sh conjectures/homotopy_classes/verify.sh`
- Gromov 55 on Bolza quotient: `sh conjectures/elliptic_surfaces/verify.sh`

## Core Gromov libraries

| Folder | Topic | Status | Entry |
| --- | --- | --- | --- |
| [76-rigidity](76-rigidity) | Infinitesimal rigidity & flexibility threshold ($s_n = n(n+1)/2$) | Proved | [readme.md](76-rigidity/readme.md) |
| [77-micro](77-micro) | Smooth openness & microflexibility ($q > s_n$) | Proved | [readme.md](77-micro/readme.md) |
| [77-multiplicity](77-multiplicity) | Multiplicity & $\ell^\infty$ family of isometric immersions | Proved | [readme.md](77-multiplicity/readme.md) |
| [78-metrics](78-metrics) | Equal induced metrics & conformal boundary | Proved | [readme.md](78-metrics/readme.md) |
| [42-curved](42-curved) | Curved-target isometric immersions (analytic atlas & convergence) | Proved (analytic/smooth core) | [readme.md](42-curved/readme.md) |
| [42-nonlinear](42-nonlinear) | Nonlinear curved-target PDEs (11-to-67 & next-42) | Proved (reduction + local) | [readme.md](42-nonlinear/readme.md) |

## De Leo free maps & tori

| # | Target | Status | Lean entry |
| --- | --- | --- | --- |
| 26 | De Leo, Conjecture 1 ($k$-free maps on $T^2$) | **Proved for every $k \ge 2$** | [higher_freeness/conjecture.lean](higher_freeness/conjecture.lean) |
| 27 | De Leo, formal homotopy classes of free maps on $T^n$ | **Proved for every $n \ge 2$** | [homotopy_classes/proof.lean](homotopy_classes/proof.lean) |
| 25 | G22, De Leo critical free maps on all tori | **Proved** + all cross dimensions classified | [free_tori/proof.lean](free_tori/proof.lean) · [classification.lean](free_tori/classification.lean) |
| 33 | De Leo, cross-free maps with two odd factors | **Proved** (including $(2,3),(3,3)$) | [mixed_hessian/proof.lean](mixed_hessian/proof.lean) |
| 31 | De Leo, partial immersions to partially free maps | **Proved** | [partial_freeness/proof.lean](partial_freeness/proof.lean) |
| 32 | De Leo, free embeddings of closed surfaces in $\mathbb{R}^5$ | **Partial** (connected sums proved; surface classification external) | [free_surfaces/proof.lean](free_surfaces/proof.lean) |

## Gromov differential powers, Waring & Nash twists

| # | Target | Status | Lean entry |
| --- | --- | --- | --- |
| 1 | G45, entire differential powers | **Proved** (complex polynomials, all $p \ge 2$) | [differential_powers/proof.lean](differential_powers/proof.lean) |
| 2 | G60, entire Nash twist | **Proved** (polynomial twist, all $p \ge 2$) | [nash_twist/proof.lean](nash_twist/proof.lean) |
| 3 | G59, polynomial & entire weighted powers | **Proved** (complex & odd real classification + even obstruction) | [weighted_powers/proof.lean](weighted_powers/proof.lean) |
| 4 | G46, Stein sources | **Proved** (retract presentation; Docquier–Grauert external) | [stein_sources/proof.lean](stein_sources/proof.lean) |
| 7 | G13, differential Waring on manifolds | **Proved** ($(p+2)(S_p+n)$ compact, $2p(S_p+n)$ general) | [differential_waring/proof.lean](differential_waring/proof.lean) |
| 8 | G28, exact cubes | **Proved** ($5(S_3+n)$ compact, $6(S_3+n)$ general) | [exact_cubes/proof.lean](exact_cubes/proof.lean) |
| 9 | G15, topology of odd-power representations | **Proved** (stable null-homotopy) | [representation_topology/proof.lean](representation_topology/proof.lean) |
| 10 | G24, formal realizations | **Proved** (continuous manifold solutions at $S_p+n$) | [formal_realizations/proof.lean](formal_realizations/proof.lean) |
| 11 | G25, topology of formal section spaces | **Proved** (stable null-homotopy) | [section_topology/proof.lean](section_topology/proof.lean) |
| 21 | G44, minimum number of powers | **Partial** (null planes & quadratics excluded) | [minimum_width/general_quadratic.lean](minimum_width/general_quadratic.lean) |
| 23 | G53, higher-degree local realization | Already public | [local_realization/readme.md](local_realization/readme.md) |
| 24 | G54, globalization of odd-degree realization | **Proved** (compact realization; scaling open) | [globalization/proof.lean](globalization/proof.lean) |

## Gromov isometric immersions, curved targets & PDEs

| # | Target | Status | Lean entry |
| --- | --- | --- | --- |
| 30 | G55, elliptic surface immersions | **Disproved** on the Bolza hyperbolic disk quotient | [elliptic_surfaces/bolza.lean](elliptic_surfaces/bolza.lean) |
| 14 | G81A, automatic analyticity | **Disproved** on round spheres $S^n \to \mathbb{R}^q$ ($q \ge n+2$) | [analyticity/proof.lean](analyticity/proof.lean) |
| 6 | G77, global multiplicity | **Proved** (Hilbert cube $[0,1]^{\mathbb{N}}$ for $q > s_n$) | [multiplicity/proof.lean](multiplicity/proof.lean) |
| 15 | G33, ambient diffeomorphisms | **Proved** (local realization for compact embedded $M^n$) | [ambient_diffeomorphisms/proof.lean](ambient_diffeomorphisms/proof.lean) |
| 16 | G73, periodic higher metric maps $\Psi_2$ | **Proved** (all-points openness on $T^n$) | [periodic_metrics/proof.lean](periodic_metrics/proof.lean) |
| 20 | G42, cocompact locally analytic targets | **Proved** (arbitrary atlas, all $q > s_n$) | [analytic_targets/arbitrary.lean](analytic_targets/arbitrary.lean) |
| 12 | G38, universal split-signature formulas | **Proved** (order-zero bounds $q_- \ge s, q_+ \ge s+n$) | [split_signature/proof.lean](split_signature/proof.lean) |
| 13 | G39, other algebraic targets (quadrics) | **Proved** (horosphere example) | [quadrics/proof.lean](quadrics/proof.lean) |
| 17 | G74, minimum target dimension | **Proved** (jet lower bound $q \ge s + S_4$) | [jet_dimension/smooth.lean](jet_dimension/smooth.lean) |
| 18 | G58, mixed Nash decomposition | **Proved** (jet + Spencer inversion obstructions) | [mixed_decomposition/proof.lean](mixed_decomposition/proof.lean) |
| 19 | G75, weighted pullbacks | **Proved** (lower bound $\sum(q_i+1) \ge s$) | [weighted_pullbacks/smooth.lean](weighted_pullbacks/smooth.lean) |
| 5 | G78, equal metrics on surfaces | **Partial** (compact sources embedded in $\mathbb{R}^d$) | [equal_metrics/proof.lean](equal_metrics/proof.lean) |
| 22 | G42, arbitrary smooth targets ($11 \to 67$) | Pending (Frobenius rigidity reduction WIP) | [smooth_targets/readme.md](smooth_targets/readme.md) |
| 28 | G2, real-analytic parallelizable manifolds | **Partial** (analytic warped tori) | [analytic_immersions/proof.lean](analytic_immersions/proof.lean) |
| 29 | G21, smooth fibration | **Partial** (circle transport) | [fibration/proof.lean](fibration/proof.lean) |
| 36 | Lewicka, Monge–Ampère / von Kármán flexibility | Already on `main` | [strain_correction/audit.lean](strain_correction/audit.lean) |
| 40 | Long, smooth local 4D embedding | **Partial** (Gram & quartic certificates) | [local_embedding/proof.lean](local_embedding/proof.lean) |
| 41 | Yang–Wang, global smooth embedding in $s+28$ | **Partial** (uniform correction estimates) | [global_embedding/family.lean](global_embedding/family.lean) |

## Yang–Mills, gauge theory & general relativity

| # | Target | Status | Lean entry |
| --- | --- | --- | --- |
| 39 | Chatterjee (`arXiv:2006.16229`), center symmetry $\Rightarrow$ confinement | **Proved** (fundamental 4D $SU(2)$, all $\beta$) | [center_symmetry/proof.lean](center_symmetry/proof.lean) |
| 34 | Chatterjee 4.1, unrestricted area-law quantifier | **Disproved** ($SU(2) \hookrightarrow U(5)$ scope counterexample) | [area_quantifier/proof.lean](area_quantifier/proof.lean) |
| 35 | Chatterjee 5.2, unrestricted continuum ansatz | **Disproved** ($SU(2) \hookrightarrow U(5)$ scope counterexample) | [continuum_quantifier/proof.lean](continuum_quantifier/proof.lean) |
| 38 | Oh–Tataru, YM excision & extension | **Partial** (4D critical $L^2$ covariant Hardy & annular extension) | [gauss_extension/annulus.lean](gauss_extension/annulus.lean) |
| 42 | Hong et al., scalar glueball Casimir scaling | **Partial** (exact spectral-limit equivalence) | [casimir_scaling/proof.lean](casimir_scaling/proof.lean) |
| 45 | Wilson confinement for fundamental $SU(2)$ | **Partial** (all-$\beta$ time decay + conditional area law) | [confinement/proof.lean](confinement/proof.lean) |
| 37 | Beig–Chruściel–Schoen, nongeneric KIDs | **Partial** (open dense formal vacuum 1-jet exclusion) | [killing_data/proof.lean](killing_data/proof.lean) |
| 43 | Touati, reverse Burnett for null dusts | **Partial** (2-term beam expansion & flat repair) | [null_dust/flat.lean](null_dust/flat.lean) |
| 44 | Huneau–Luk, reverse Burnett beyond $U(1)$ | **Partial** (combinatorial interaction avoidance) | [reverse_burnett/interactions.lean](reverse_burnett/interactions.lean) |

See [docs/conjectures/priority.md](../docs/conjectures/priority.md) and [docs/plan/targets.md](../docs/plan/targets.md) for full scope notes.
