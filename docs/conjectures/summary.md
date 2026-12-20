# Conjectures summary

The numbering follows the supplied [research list](../plan/targets.md). Paper-only results are eligible, so this summary includes **both** genuinely open questions and formalizations of already-published papers (separated explicitly in [conjectures/README.md](../../conjectures/README.md)). Each target requires a statement check against its source and a public Lean search before proof. A preliminary route does not count as a proof.

**44 of 45 reviewed.** 25 shortlist targets proved (including published-paper formalizations), 4 negative/scope checks (1 genuine Bolza disproof of G55, 1 negative-range example for G81A, 2 quantifier scope checks for Chatterjee 4.1/5.2), 13 partial, and 2 already on `main`. Only #22 awaits review. Counts concern the precise targets in each folder, including bounds and special cases. Several broader problems remain open. No claim of publication priority is made.

Run `lake build Conjectures` from the repository root to check the library and
the audits. For the independent kernel replays of De Leo's Conjecture 1
run `sh conjectures/higher_freeness/verify.sh`. For De Leo's homotopy question run
`sh conjectures/homotopy_classes/verify.sh`. For G55 run
`sh conjectures/elliptic_surfaces/verify.sh`.

| No. | Problem | Lean result |
|---|---|---|
| 1 | [G45, entire differential powers](../../conjectures/differential_powers/README.md) | [Proved](../../conjectures/differential_powers/proof.lean) |
| 2 | [G60, entire Nash twist](../../conjectures/nash_twist/README.md) | [Proved](../../conjectures/nash_twist/proof.lean) |
| 3 | [G59, polynomial and entire weighted powers](../../conjectures/weighted_powers/README.md) | [Proved](../../conjectures/weighted_powers/proof.lean) |
| 4 | [G46, Stein sources](../../conjectures/stein_sources/README.md) | [Retract presentation proved](../../conjectures/stein_sources/proof.lean), Stein embedding and retraction external |
| 5 | [G78, equal metrics](../../conjectures/equal_metrics/README.md) | [Partial](../../conjectures/equal_metrics/proof.lean), surface embedding input open |
| 6 | [G77, global multiplicity](../../conjectures/multiplicity/README.md) | [Hilbert cube proved](../../conjectures/multiplicity/proof.lean), critical case open |
| 7 | [G13, differential Waring](../../conjectures/differential_waring/README.md) | [Both upper bounds proved](../../conjectures/differential_waring/proof.lean), minimum open |
| 8 | [G28, exact cubes](../../conjectures/exact_cubes/README.md) | [Both upper bounds proved](../../conjectures/exact_cubes/proof.lean), minimum open |
| 9 | [G15, topology of power representations](../../conjectures/representation_topology/README.md) | [Proved](../../conjectures/representation_topology/proof.lean) |
| 10 | [G24, formal realizations](../../conjectures/formal_realizations/README.md) | [Manifold bound proved](../../conjectures/formal_realizations/global.lean) |
| 11 | [G25, topology of formal solutions](../../conjectures/section_topology/README.md) | [Stable homotopy proved](../../conjectures/section_topology/proof.lean) |
| 12 | [G38, universal split-signature formulas](../../conjectures/split_signature/README.md) | [Order-zero bounds proved](../../conjectures/split_signature/proof.lean), algebraic endpoint open |
| 13 | [G39, other algebraic targets](../../conjectures/quadrics/README.md) | [Example proved](../../conjectures/quadrics/proof.lean), general question open |
| 14 | [G81A, automatic analyticity](../../conjectures/analyticity/README.md) | [Negative-range example on spheres](../../conjectures/analyticity/proof.lean), classification open |
| 15 | [G33, ambient diffeomorphisms](../../conjectures/ambient_diffeomorphisms/README.md) | [Local ambient theorem proved](../../conjectures/ambient_diffeomorphisms/proof.lean) |
| 16 | [G73, higher metric maps](../../conjectures/periodic_metrics/README.md) | [Periodic openness proved](../../conjectures/periodic_metrics/proof.lean) |
| 17 | [G74, minimum target dimension](../../conjectures/jet_dimension/README.md) | [Lower bound proved](../../conjectures/jet_dimension/smooth.lean), minimum open |
| 18 | [G58, mixed Nash decomposition](../../conjectures/mixed_decomposition/README.md) | [Both obstructions proved](../../conjectures/mixed_decomposition/proof.lean) |
| 19 | [G75, weighted pullbacks](../../conjectures/weighted_pullbacks/README.md) | [Lower bound proved](../../conjectures/weighted_pullbacks/smooth.lean) |
| 20 | [G42, curved metric conjecture](../../conjectures/analytic_targets/README.md) | [Cocompact extension proved](../../conjectures/analytic_targets/arbitrary.lean), arbitrary atlas |
| 21 | [G44, minimum number of powers](../../conjectures/minimum_width/README.md) | [Null planes and quadratics excluded](../../conjectures/minimum_width/general.md), general case open |
| 22 | [G42, smooth targets](../../conjectures/smooth_targets/README.md) | Pending |
| 23 | [G53, higher-degree local realization](../../conjectures/local_realization/README.md) | [Already public](../../conjectures/local_realization/README.md) |
| 24 | [G54, globalization of bending and scaling](../../conjectures/globalization/README.md) | [Compact realization proved](../../conjectures/globalization/proof.lean), scaling method open |
| 25 | [G22, De Leo on all tori](../../conjectures/free_tori/README.md) | [Proved](../../conjectures/free_tori/proof.lean), [all cross dimensions classified](../../conjectures/free_tori/classification.lean) |
| 26 | [De Leo, Conjecture 1](../../conjectures/higher_freeness/README.md) | [Proved for every k ≥ 2](../../conjectures/higher_freeness/conjecture.lean) |
| 27 | [De Leo, formal homotopy classes](../../conjectures/homotopy_classes/README.md) | [All classes realized for every n ≥ 2](../../conjectures/homotopy_classes/proof.lean) |
| 28 | [G2, real analytic parallelizable manifolds](../../conjectures/analytic_immersions/README.md) | [Partial](../../conjectures/analytic_immersions/proof.lean), analytic warped tori |
| 29 | [G21, smooth fibration](../../conjectures/fibration/README.md) | [Partial](../../conjectures/fibration/proof.lean), circle transport |
| 30 | [G55, elliptic surface immersions](../../conjectures/elliptic_surfaces/README.md) | [Disproved on the Bolza disk quotient](../../conjectures/elliptic_surfaces/bolza.lean) |
| 31 | [De Leo, partial immersions to partially free maps](../../conjectures/partial_freeness/README.md) | [Proved](../../conjectures/partial_freeness/proof.lean) |
| 32 | [De Leo, free embeddings of closed surfaces in five-space](../../conjectures/free_surfaces/README.md) | [Connected sums and embeddings proved](../../conjectures/free_surfaces/proof.lean), surface classification external |
| 33 | [De Leo, cross-free maps with two odd factors](../../conjectures/mixed_hessian/README.md) | [Proved](../../conjectures/mixed_hessian/proof.lean) |
| 34 | [Chatterjee 4.1, scope of the area law](../../conjectures/area_quantifier/README.md) | [Quantifier scope check](../../conjectures/area_quantifier/proof.lean) ($U(5)$ padding; fundamental rep open) |
| 35 | [Chatterjee 5.2, scope of the continuum ansatz](../../conjectures/continuum_quantifier/README.md) | [Quantifier scope check](../../conjectures/continuum_quantifier/proof.lean) ($U(5)$ padding) |
| 36 | [Lewicka, Monge–Ampère and von Kármán flexibility](../../conjectures/strain_correction/README.md) | [Already on origin/main](../../conjectures/strain_correction/audit.lean) |
| 37 | [Beig–Chruściel–Schoen, nongeneric Killing initial data](../../conjectures/killing_data/README.md) | [Covariant vacuum jet density proved](../../conjectures/killing_data/proof.lean), realization open |
| 38 | [Oh–Tataru, Yang–Mills excision and extension](../../conjectures/gauss_extension/README.md) | [Partial](../../conjectures/gauss_extension/annulus.lean), weak electric extension with collar |
| 39 | [Chatterjee, unbroken center symmetry implies confinement](../../conjectures/center_symmetry/README.md) | [Proved](../../conjectures/center_symmetry/proof.lean) |
| 40 | [Long, smooth local isometric embedding in dimension four](../../conjectures/local_embedding/README.md) | [Gram and quartic certificates](../../conjectures/local_embedding/proof.lean), smooth solver pending |
| 41 | [Yang–Wang, global smooth embedding in s+28](../../conjectures/global_embedding/README.md) | [Uniform correction estimates proved](../../conjectures/global_embedding/family.lean), arbitrary metric open |
| 42 | [Hong et al., scalar glueball Casimir scaling](../../conjectures/casimir_scaling/README.md) | [Partial](../../conjectures/casimir_scaling/proof.lean), common physical limit open |
| 43 | [Touati, reverse Burnett for null dusts](../../conjectures/null_dust/README.md) | [Partial](../../conjectures/null_dust/flat.lean), finite beams and flat repair |
| 44 | [Reverse Burnett beyond symmetry](../../conjectures/reverse_burnett/README.md) | [Partial](../../conjectures/reverse_burnett/interactions.lean), finite interactions |
| 45 | [Wilson confinement for fundamental SU(2)](../../conjectures/confinement/README.md) | [Partial](../../conjectures/confinement/proof.lean), time decay and conditional area law |
