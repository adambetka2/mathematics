# Wave 3

The numbering follows the supplied [research list](../plan/targets.md). Paper-only results are eligible. Each target requires a statement check against its source and a public Lean search before proof. A preliminary route does not count as a proof.

**44 of 45 reviewed.** 25 shortlist results proved, 4 disproved, 13 partial
and 2 previously public. Only #22 awaits review. Counts concern
the precise targets in each folder, including bounds and special cases.
Several broader problems remain open. The count includes formalizations
of paper results and makes no claim of publication priority.

Run `lake build Wave3` from the repository root to check the library and
the audits. For the independent kernel replays of De Leo's Conjecture 1
run `sh wave3/higher_freeness/verify.sh`. For De Leo’s homotopy question run
`sh wave3/homotopy_classes/verify.sh`. For G55 run
`sh wave3/elliptic_surfaces/verify.sh`.

| No. | Problem | Lean result |
|---|---|---|
| 1 | [G45, entire differential powers](../../conjectures/lean/wave3/differential_powers/readme.md) | [Proved](../../conjectures/lean/wave3/differential_powers/proof.lean) |
| 2 | [G60, entire Nash twist](../../conjectures/lean/wave3/nash_twist/readme.md) | [Proved](../../conjectures/lean/wave3/nash_twist/proof.lean) |
| 3 | [G59, polynomial and entire weighted powers](../../conjectures/lean/wave3/weighted_powers/readme.md) | [Proved](../../conjectures/lean/wave3/weighted_powers/proof.lean) |
| 4 | [G46, Stein sources](../../conjectures/lean/wave3/stein_sources/readme.md) | [Retract presentation proved](../../conjectures/lean/wave3/stein_sources/proof.lean), Stein embedding and retraction external |
| 5 | [G78, equal metrics](../../conjectures/lean/wave3/equal_metrics/readme.md) | [Partial](../../conjectures/lean/wave3/equal_metrics/proof.lean), surface embedding input open |
| 6 | [G77, global multiplicity](../../conjectures/lean/wave3/multiplicity/readme.md) | [Hilbert cube proved](../../conjectures/lean/wave3/multiplicity/proof.lean), critical case open |
| 7 | [G13, differential Waring](../../conjectures/lean/wave3/differential_waring/readme.md) | [Both upper bounds proved](../../conjectures/lean/wave3/differential_waring/proof.lean), minimum open |
| 8 | [G28, exact cubes](../../conjectures/lean/wave3/exact_cubes/readme.md) | [Both upper bounds proved](../../conjectures/lean/wave3/exact_cubes/proof.lean), minimum open |
| 9 | [G15, topology of power representations](../../conjectures/lean/wave3/representation_topology/readme.md) | [Proved](../../conjectures/lean/wave3/representation_topology/proof.lean) |
| 10 | [G24, formal realizations](../../conjectures/lean/wave3/formal_realizations/readme.md) | [Manifold bound proved](../../conjectures/lean/wave3/formal_realizations/global.lean) |
| 11 | [G25, topology of formal solutions](../../conjectures/lean/wave3/section_topology/readme.md) | [Stable homotopy proved](../../conjectures/lean/wave3/section_topology/proof.lean) |
| 12 | [G38, universal split-signature formulas](../../conjectures/lean/wave3/split_signature/readme.md) | [Order-zero bounds proved](../../conjectures/lean/wave3/split_signature/proof.lean), algebraic endpoint open |
| 13 | [G39, other algebraic targets](../../conjectures/lean/wave3/quadrics/readme.md) | [Example proved](../../conjectures/lean/wave3/quadrics/proof.lean), general question open |
| 14 | [G81A, automatic analyticity](../../conjectures/lean/wave3/analyticity/readme.md) | [Disproved on spheres](../../conjectures/lean/wave3/analyticity/proof.lean), classification open |
| 15 | [G33, ambient diffeomorphisms](../../conjectures/lean/wave3/ambient_diffeomorphisms/readme.md) | [Local ambient theorem proved](../../conjectures/lean/wave3/ambient_diffeomorphisms/proof.lean) |
| 16 | [G73, higher metric maps](../../conjectures/lean/wave3/periodic_metrics/readme.md) | [Periodic openness proved](../../conjectures/lean/wave3/periodic_metrics/proof.lean) |
| 17 | [G74, minimum target dimension](../../conjectures/lean/wave3/jet_dimension/readme.md) | [Lower bound proved](../../conjectures/lean/wave3/jet_dimension/smooth.lean), minimum open |
| 18 | [G58, mixed Nash decomposition](../../conjectures/lean/wave3/mixed_decomposition/readme.md) | [Both obstructions proved](../../conjectures/lean/wave3/mixed_decomposition/proof.lean) |
| 19 | [G75, weighted pullbacks](../../conjectures/lean/wave3/weighted_pullbacks/readme.md) | [Lower bound proved](../../conjectures/lean/wave3/weighted_pullbacks/smooth.lean) |
| 20 | [G42, curved metric conjecture](../../conjectures/lean/wave3/analytic_targets/readme.md) | [Cocompact extension proved](../../conjectures/lean/wave3/analytic_targets/arbitrary.lean), arbitrary atlas |
| 21 | [G44, minimum number of powers](../../conjectures/lean/wave3/minimum_width/readme.md) | [Null planes and quadratics excluded](../../conjectures/lean/wave3/minimum_width/general.md), general case open |
| 22 | [G42, smooth targets](../../conjectures/lean/wave3/smooth_targets/readme.md) | Pending |
| 23 | [G53, higher-degree local realization](../../conjectures/lean/wave3/local_realization/readme.md) | [Already public](../../conjectures/lean/wave3/local_realization/readme.md) |
| 24 | [G54, globalization of bending and scaling](../../conjectures/lean/wave3/globalization/readme.md) | [Compact realization proved](../../conjectures/lean/wave3/globalization/proof.lean), scaling method open |
| 25 | [G22, De Leo on all tori](../../conjectures/lean/wave3/free_tori/readme.md) | [Proved](../../conjectures/lean/wave3/free_tori/proof.lean), [all cross dimensions classified](../../conjectures/lean/wave3/free_tori/classification.lean) |
| 26 | [De Leo, Conjecture 1](../../conjectures/lean/wave3/higher_freeness/readme.md) | [Proved for every k ≥ 2](../../conjectures/lean/wave3/higher_freeness/conjecture.lean) |
| 27 | [De Leo, formal homotopy classes](../../conjectures/lean/wave3/homotopy_classes/readme.md) | [All classes realized for every n ≥ 2](../../conjectures/lean/wave3/homotopy_classes/proof.lean) |
| 28 | [G2, real analytic parallelizable manifolds](../../conjectures/lean/wave3/analytic_immersions/readme.md) | [Partial](../../conjectures/lean/wave3/analytic_immersions/proof.lean), analytic warped tori |
| 29 | [G21, smooth fibration](../../conjectures/lean/wave3/fibration/readme.md) | [Partial](../../conjectures/lean/wave3/fibration/proof.lean), circle transport |
| 30 | [G55, elliptic surface immersions](../../conjectures/lean/wave3/elliptic_surfaces/readme.md) | [Disproved on the Bolza disk quotient](../../conjectures/lean/wave3/elliptic_surfaces/bolza.lean) |
| 31 | [De Leo, partial immersions to partially free maps](../../conjectures/lean/wave3/partial_freeness/readme.md) | [Proved](../../conjectures/lean/wave3/partial_freeness/proof.lean) |
| 32 | [De Leo, free embeddings of closed surfaces in five-space](../../conjectures/lean/wave3/free_surfaces/readme.md) | [Connected sums and embeddings proved](../../conjectures/lean/wave3/free_surfaces/proof.lean), surface classification external |
| 33 | [De Leo, cross-free maps with two odd factors](../../conjectures/lean/wave3/mixed_hessian/readme.md) | [Proved](../../conjectures/lean/wave3/mixed_hessian/proof.lean) |
| 34 | [Chatterjee 4.1, scope of the area law](../../conjectures/lean/wave3/area_quantifier/readme.md) | [Disproved](../../conjectures/lean/wave3/area_quantifier/proof.lean) |
| 35 | [Chatterjee 5.2, scope of the continuum ansatz](../../conjectures/lean/wave3/continuum_quantifier/readme.md) | [Disproved](../../conjectures/lean/wave3/continuum_quantifier/proof.lean) |
| 36 | [Lewicka, Monge–Ampère and von Kármán flexibility](../../conjectures/lean/wave3/strain_correction/readme.md) | [Already on origin/main](../../conjectures/lean/wave3/strain_correction/audit.lean) |
| 37 | [Beig–Chruściel–Schoen, nongeneric Killing initial data](../../conjectures/lean/wave3/killing_data/readme.md) | [Covariant vacuum jet density proved](../../conjectures/lean/wave3/killing_data/proof.lean), realization open |
| 38 | [Oh–Tataru, Yang–Mills excision and extension](../../conjectures/lean/wave3/gauss_extension/readme.md) | [Partial](../../conjectures/lean/wave3/gauss_extension/annulus.lean), weak electric extension with collar |
| 39 | [Chatterjee, unbroken center symmetry implies confinement](../../conjectures/lean/wave3/center_symmetry/readme.md) | [Proved](../../conjectures/lean/wave3/center_symmetry/proof.lean) |
| 40 | [Long, smooth local isometric embedding in dimension four](../../conjectures/lean/wave3/local_embedding/readme.md) | [Gram and quartic certificates](../../conjectures/lean/wave3/local_embedding/proof.lean), smooth solver pending |
| 41 | [Yang–Wang, global smooth embedding in s+28](../../conjectures/lean/wave3/global_embedding/readme.md) | [Uniform correction estimates proved](../../conjectures/lean/wave3/global_embedding/family.lean), arbitrary metric open |
| 42 | [Hong et al., scalar glueball Casimir scaling](../../conjectures/lean/wave3/casimir_scaling/readme.md) | [Partial](../../conjectures/lean/wave3/casimir_scaling/proof.lean), common physical limit open |
| 43 | [Touati, reverse Burnett for null dusts](../../conjectures/lean/wave3/null_dust/readme.md) | [Partial](../../conjectures/lean/wave3/null_dust/flat.lean), finite beams and flat repair |
| 44 | [Reverse Burnett beyond symmetry](../../conjectures/lean/wave3/reverse_burnett/readme.md) | [Partial](../../conjectures/lean/wave3/reverse_burnett/interactions.lean), finite interactions |
| 45 | [Wilson confinement for fundamental SU(2)](../../conjectures/lean/wave3/confinement/readme.md) | [Partial](../../conjectures/lean/wave3/confinement/proof.lean), time decay and conditional area law |
