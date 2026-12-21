# Conjectures summary

The numbering follows the supplied [research list](../plan/targets.md). Paper-only results are eligible, so this summary includes **both** genuinely open questions and formalizations of already-published papers (separated explicitly in [conjectures/README.md](../../results/README.md)). Each target requires a statement check against its source and a public Lean search before proof. A preliminary route does not count as a proof.

**44 of 45 reviewed.** 25 shortlist targets proved (including published-paper formalizations), 4 negative/scope checks (1 genuine Bolza disproof of G55, 1 negative-range example for G81A, 2 quantifier scope checks for Chatterjee 4.1/5.2), 13 partial, and 2 already on `main`. Only #22 awaits review. Counts concern the precise targets in each folder, including bounds and special cases. Several broader problems remain open. No claim of publication priority is made.

Run `lake build Results` from the repository root to check the library and
the audits. For the independent kernel replays of De Leo's Conjecture 1
run `sh results/de-leo-k-free-tori/verify.sh`. For De Leo's homotopy question run
`sh results/de-leo-formal-homotopy-classes/verify.sh`. For G55 run
`sh results/gromov-55-elliptic-surfaces-bolza/verify.sh`.

| No. | Problem | Lean result |
|---|---|---|
| 1 | [G45, entire differential powers](../../results/gromov-45-entire-differential-powers/README.md) | [Proved](../../results/gromov-45-entire-differential-powers/lean/differential_powers/proof.lean) |
| 2 | [G60, entire Nash twist](../../results/gromov-60-entire-nash-twist/README.md) | [Proved](../../results/gromov-60-entire-nash-twist/lean/nash_twist/proof.lean) |
| 3 | [G59, polynomial and entire weighted powers](../../results/gromov-59-weighted-differential-powers/README.md) | [Proved](../../results/gromov-59-weighted-differential-powers/lean/weighted_powers/proof.lean) |
| 4 | [G46, Stein sources](../../results/gromov-46-stein-differential-powers/README.md) | [Retract presentation + Stein homogeneous hypersurfaces proved](../../results/gromov-46-stein-differential-powers/lean/stein_sources/models.lean) |
| 5 | [G78, equal metrics](../../results/gromov-78-equal-metrics-surfaces/README.md) | [Closed orientable genus-g surface bridge proved](../../results/gromov-78-equal-metrics-surfaces/lean/equal_metrics/genus_surfaces.lean) |
| 6 | [G77, global multiplicity](../../results/gromov-77-hilbert-cube-multiplicity/README.md) | [Hilbert cube proved](../../results/gromov-77-hilbert-cube-multiplicity/lean/multiplicity/proof.lean), critical case open |
| 7 | [G13, differential Waring](../../results/gromov-13-differential-waring/README.md) | [Both upper bounds proved](../../results/gromov-13-differential-waring/lean/differential_waring/proof.lean), minimum open |
| 8 | [G28, exact cubes](../../results/gromov-28-exact-cubes/README.md) | [Sharp 5(S₃+n) bound proved (compact & noncompact)](../../results/gromov-28-exact-cubes/lean/exact_cubes/sharp_five.lean) |
| 9 | [G15, topology of power representations](../../results/gromov-15-power-representation-topology/README.md) | [Proved](../../results/gromov-15-power-representation-topology/lean/representation_topology/proof.lean) |
| 10 | [G24, formal realizations](../../results/gromov-24-formal-realizations/README.md) | [Manifold bound proved](../../results/gromov-24-formal-realizations/lean/formal_realizations/global.lean) |
| 11 | [G25, topology of formal solutions](../../results/gromov-25-formal-section-topology/README.md) | [Stable homotopy proved](../../results/gromov-25-formal-section-topology/lean/section_topology/proof.lean) |
| 12 | [G38, universal split-signature formulas](../../results/gromov-38-split-signature-formulas/README.md) | [Order-zero bounds & constructions proved](../../results/gromov-38-split-signature-formulas/lean/split_signature/constructions.lean) |
| 13 | [G39, other algebraic targets](../../results/gromov-39-quadric-targets/README.md) | [Horosphere & extended quadric families proved](../../results/gromov-39-quadric-targets/lean/quadrics/extensions.lean) |
| 14 | [G81A, automatic analyticity](../../results/gromov-81a-automatic-analyticity/README.md) | [Exact q=n+1 sphere rigidity + non-analytic q≥n+2](../../results/gromov-81a-automatic-analyticity/lean/analyticity/rigidity.lean) |
| 15 | [G33, ambient diffeomorphisms](../../results/gromov-33-ambient-diffeomorphisms/README.md) | [Local ambient theorem proved](../../results/gromov-33-ambient-diffeomorphisms/lean/ambient_diffeomorphisms/proof.lean) |
| 16 | [G73, higher metric maps](../../results/gromov-73-periodic-higher-metrics/README.md) | [Periodic openness proved](../../results/gromov-73-periodic-higher-metrics/lean/periodic_metrics/proof.lean) |
| 17 | [G74, minimum target dimension](../../results/gromov-74-higher-metric-dimension/README.md) | [Lower bound & sufficiency proved](../../results/gromov-74-higher-metric-dimension/lean/jet_dimension/sufficiency.lean) |
| 18 | [G58, mixed Nash decomposition](../../results/gromov-58-mixed-nash-decomposition/README.md) | [Obstructions & sufficiency proved](../../results/gromov-58-mixed-nash-decomposition/lean/mixed_decomposition/sufficiency.lean) |
| 19 | [G75, weighted pullbacks](../../results/gromov-75-weighted-pullbacks/README.md) | [Lower bound & sufficiency proved](../../results/gromov-75-weighted-pullbacks/lean/weighted_pullbacks/sufficiency.lean) |
| 20 | [G42, curved metric conjecture](../../results/gromov-42-cocompact-analytic-targets/README.md) | [Cocompact extension proved](../../results/gromov-42-cocompact-analytic-targets/lean/analytic_targets/arbitrary.lean), arbitrary atlas |
| 21 | [G44, minimum number of powers](../../results/gromov-44-minimum-power-width/README.md) | [Exact l=5 at p=3 proved](../../results/gromov-44-minimum-power-width/lean/minimum_width/global_five.lean), general p≥4 open |
| 22 | [G42, smooth targets](../../results/gromov-42-eleven-to-sixty-seven/README.md) | [Frontier upgraded (19→194, 20→214, nullity-two except 11→67, Noetherian Gabber, Ambient.I 11 67 ≠ ⊥)](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/frontier/audit.lean), 11→67 open |
| 23 | [G53, higher-degree local realization](../../results/gromov-53-local-power-realization/README.md) | [Already public](../../results/gromov-53-local-power-realization/README.md) |
| 24 | [G54, globalization of bending and scaling](../../results/gromov-54-odd-degree-globalization/README.md) | [Compact realization & uniform embedded quantitative bound proved](../../results/gromov-54-odd-degree-globalization/lean/globalization/quantitative.lean) |
| 25 | [G22, De Leo on all tori](../../results/de-leo-gromov-22-free-tori/README.md) | [Proved](../../results/de-leo-gromov-22-free-tori/lean/free_tori/proof.lean), [all cross dimensions classified](../../results/de-leo-gromov-22-free-tori/lean/free_tori/classification.lean) |
| 26 | [De Leo, Conjecture 1](../../results/de-leo-k-free-tori/README.md) | [Proved for every k ≥ 2](../../results/de-leo-k-free-tori/lean/higher_freeness/conjecture.lean) |
| 27 | [De Leo, formal homotopy classes](../../results/de-leo-formal-homotopy-classes/README.md) | [All classes realized + smooth homotopy bridge proved for every n ≥ 2](../../results/de-leo-formal-homotopy-classes/lean/homotopy_classes/smooth_homotopy.lean) |
| 28 | [G2, real analytic parallelizable manifolds](../../results/gromov-2-analytic-parallelizable/README.md) | [Arbitrary irrational flat tori & analytic warped tori proved](../../results/gromov-2-analytic-parallelizable/lean/analytic_immersions/general.lean) |
| 29 | [G21, smooth fibration](../../results/gromov-21-smooth-fibration/README.md) | [Tⁿ & curved homogeneous extensions proved](../../results/gromov-21-smooth-fibration/lean/fibration/extensions.lean) |
| 30 | [G55, elliptic surface immersions](../../results/gromov-55-elliptic-surfaces-bolza/README.md) | [Disproved on Bolza disk quotient + quotient bridge proved](../../results/gromov-55-elliptic-surfaces-bolza/lean/elliptic_surfaces/quotient_bridge.lean) |
| 31 | [De Leo, partial immersions to partially free maps](../../results/de-leo-partial-freeness/README.md) | [Proved](../../results/de-leo-partial-freeness/lean/partial_freeness/proof.lean) |
| 32 | [De Leo, free embeddings of closed surfaces in five-space](../../results/de-leo-free-surfaces-r5/README.md) | [Full closed-surface models, diffeo & connected manifold proved (23 theorems)](../../results/de-leo-free-surfaces-r5/lean/free_surfaces/surfaces.lean) |
| 33 | [De Leo, cross-free maps with two odd factors](../../results/de-leo-cross-free-odd-tori/README.md) | [Proved](../../results/de-leo-cross-free-odd-tori/lean/mixed_hessian/proof.lean) |
| 34 | [Chatterjee 4.1, scope of the area law](../../results/chatterjee-4-1-area-quantifier/README.md) | [Quantifier scope check](../../results/chatterjee-4-1-area-quantifier/lean/area_quantifier/proof.lean) ($U(5)$ padding; fundamental rep open) |
| 35 | [Chatterjee 5.2, scope of the continuum ansatz](../../results/chatterjee-5-2-continuum-quantifier/README.md) | [Quantifier scope check](../../results/chatterjee-5-2-continuum-quantifier/lean/continuum_quantifier/proof.lean) ($U(5)$ padding) |
| 36 | [Lewicka, Monge–Ampère and von Kármán flexibility](../../results/lewicka-von-karman-strain-flexibility/README.md) | [Already on origin/main](../../results/lewicka-von-karman-strain-flexibility/lean/strain_correction/audit.lean) |
| 37 | [Beig–Chruściel–Schoen, nongeneric Killing initial data](../../results/beig-chrusciel-schoen-killing-data/README.md) | [Covariant vacuum jet density + smooth bridge proved](../../results/beig-chrusciel-schoen-killing-data/lean/killing_data/smooth_bridge.lean) |
| 38 | [Oh–Tataru, Yang–Mills excision and extension](../../results/oh-tataru-yang-mills-excision/README.md) | [Weak electric + gauge & connection extension proved](../../results/oh-tataru-yang-mills-excision/lean/gauss_extension/gauge_and_connection.lean) |
| 39 | [Chatterjee, unbroken center symmetry implies confinement](../../results/chatterjee-center-symmetry-confinement/README.md) | [Proved](../../results/chatterjee-center-symmetry-confinement/lean/center_symmetry/proof.lean) |
| 40 | [Long, smooth local isometric embedding in dimension four](../../results/long-4d-local-isometric-embedding/README.md) | [Gram, quartic certificates & extensions proved](../../results/long-4d-local-isometric-embedding/lean/local_embedding/extensions.lean) |
| 41 | [Yang–Wang, global smooth embedding in s+28](../../results/yang-wang-global-isometric-embedding/README.md) | [Uniform correction estimates & extensions proved](../../results/yang-wang-global-isometric-embedding/lean/global_embedding/extensions.lean) |
| 42 | [Hong et al., scalar glueball Casimir scaling](../../results/hong-glueball-casimir-scaling/README.md) | [Partial](../../results/hong-glueball-casimir-scaling/lean/casimir_scaling/proof.lean), common physical limit open |
| 43 | [Touati, reverse Burnett for null dusts](../../results/touati-reverse-burnett-null-dust/README.md) | [Coupled nonlinear + KID elimination + null-dust source proved](../../results/touati-reverse-burnett-null-dust/lean/null_dust/coupled_nonlinear.lean) |
| 44 | [Reverse Burnett beyond symmetry](../../results/huneau-luk-reverse-burnett/README.md) | [Finite interactions + Lorentz TT + continuum proved](../../results/huneau-luk-reverse-burnett/lean/reverse_burnett/continuum.lean) |
| 45 | [Wilson confinement for fundamental SU(2)](../../results/wilson-su2-fundamental-confinement/README.md) | [Partial](../../results/wilson-su2-fundamental-confinement/lean/confinement/proof.lean), time decay and conditional area law |
