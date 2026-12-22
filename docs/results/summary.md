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
| 1 | [G45, entire differential powers](../../results/gromov-45-entire-differential-powers/PROOF.md) | [Proved](../../results/gromov-45-entire-differential-powers/lean/DifferentialPowers/Proof.lean) |
| 2 | [G60, entire Nash twist](../../results/gromov-60-entire-nash-twist/PROOF.md) | [Proved](../../results/gromov-60-entire-nash-twist/lean/NashTwist/Proof.lean) |
| 3 | [G59, polynomial and entire weighted powers](../../results/gromov-59-weighted-differential-powers/PROOF.md) | [Proved](../../results/gromov-59-weighted-differential-powers/lean/WeightedPowers/Proof.lean) |
| 4 | [G46, Stein sources](../../results/gromov-46-stein-differential-powers/PROOF.md) | [Retract presentation + Stein homogeneous hypersurfaces proved](../../results/gromov-46-stein-differential-powers/lean/SteinSources/Models.lean) |
| 5 | [G78, equal metrics](../../results/gromov-78-equal-metrics-surfaces/PROOF.md) | [Closed orientable genus-g surface bridge proved](../../results/gromov-78-equal-metrics-surfaces/lean/EqualMetrics/GenusSurfaces.lean) |
| 6 | [G77, global multiplicity](../../results/gromov-77-hilbert-cube-multiplicity/PROOF.md) | [Hilbert cube proved](../../results/gromov-77-hilbert-cube-multiplicity/lean/Multiplicity/Proof.lean), critical case open |
| 7 | [G13, differential Waring](../../results/gromov-13-differential-waring/PROOF.md) | [Both upper bounds proved](../../results/gromov-13-differential-waring/lean/DifferentialWaring/Proof.lean), minimum open |
| 8 | [G28, exact cubes](../../results/gromov-28-exact-cubes/PROOF.md) | [Upper bound 5(S₃+n) proved, compact and noncompact](../../results/gromov-28-exact-cubes/lean/ExactCubes/NoncompactBound.lean), minimum open |
| 9 | [G15, topology of power representations](../../results/gromov-15-power-representation-topology/PROOF.md) | [Proved](../../results/gromov-15-power-representation-topology/lean/RepresentationTopology/Proof.lean) |
| 10 | [G24, formal realizations](../../results/gromov-24-formal-realizations/PROOF.md) | [Manifold bound proved](../../results/gromov-24-formal-realizations/lean/FormalRealizations/Global.lean) |
| 11 | [G25, topology of formal solutions](../../results/gromov-25-formal-section-topology/PROOF.md) | [Stable homotopy proved](../../results/gromov-25-formal-section-topology/lean/SectionTopology/Proof.lean) |
| 12 | [G38, universal split-signature formulas](../../results/gromov-38-split-signature-formulas/PROOF.md) | [Order-zero bounds & constructions proved](../../results/gromov-38-split-signature-formulas/lean/SplitSignature/Constructions.lean) |
| 13 | [G39, other algebraic targets](../../results/gromov-39-quadric-targets/PROOF.md) | [Horosphere & extended quadric families proved](../../results/gromov-39-quadric-targets/lean/Quadrics/Extensions.lean) |
| 14 | [G81A, automatic analyticity](../../results/gromov-81a-automatic-analyticity/PROOF.md) | [Exact q=n+1 sphere rigidity + non-analytic q≥n+2](../../results/gromov-81a-automatic-analyticity/lean/Analyticity/Rigidity.lean) |
| 15 | [G33, ambient diffeomorphisms](../../results/gromov-33-ambient-diffeomorphisms/PROOF.md) | [Local ambient theorem proved](../../results/gromov-33-ambient-diffeomorphisms/lean/AmbientDiffeomorphisms/Proof.lean) |
| 16 | [G73, higher metric maps](../../results/gromov-73-periodic-higher-metrics/PROOF.md) | [Periodic openness proved](../../results/gromov-73-periodic-higher-metrics/lean/PeriodicMetrics/Proof.lean) |
| 17 | [G74, minimum target dimension](../../results/gromov-74-higher-metric-dimension/PROOF.md) | [Lower bound & sufficiency proved](../../results/gromov-74-higher-metric-dimension/lean/JetDimension/Sufficiency.lean) |
| 18 | [G58, mixed Nash decomposition](../../results/gromov-58-mixed-nash-decomposition/PROOF.md) | [Obstructions & sufficiency proved](../../results/gromov-58-mixed-nash-decomposition/lean/MixedDecomposition/Sufficiency.lean) |
| 19 | [G75, weighted pullbacks](../../results/gromov-75-weighted-pullbacks/PROOF.md) | [Lower bound & sufficiency proved](../../results/gromov-75-weighted-pullbacks/lean/WeightedPullbacks/Sufficiency.lean) |
| 20 | [G42, curved metric conjecture](../../results/gromov-42-cocompact-analytic-targets/PROOF.md) | [Cocompact extension proved](../../results/gromov-42-cocompact-analytic-targets/lean/AnalyticTargets/Arbitrary.lean), arbitrary atlas |
| 21 | [G44, minimum number of powers](../../results/gromov-44-minimum-power-width/PROOF.md) | [Exact l=5 at p=3 proved](../../results/gromov-44-minimum-power-width/lean/MinimumWidth/GlobalFive.lean), general p≥4 open |
| 22 | [G42, smooth targets](../../results/gromov-42-eleven-to-sixty-seven/PROOF.md) | [Frontier upgraded (19→194, 20→214, nullity-two except 11→67, Noetherian Gabber, Ambient.I 11 67 ≠ ⊥)](../../results/gromov-42-smooth-targets/lean/Gromov/CurvedNonlinear/Remaining/Audit.lean), 11→67 open |
| 23 | [G53, higher-degree local realization](../../results/gromov-53-local-power-realization/PROOF.md) | [Already public](../../results/gromov-53-local-power-realization/PROOF.md) |
| 24 | [G54, globalization of bending and scaling](../../results/gromov-54-odd-degree-globalization/PROOF.md) | [Compact realization & uniform embedded quantitative bound proved](../../results/gromov-54-odd-degree-globalization/lean/Globalization/Quantitative.lean) |
| 25 | [G22, De Leo on all tori](../../results/de-leo-gromov-22-free-tori/PROOF.md) | [Proved](../../results/de-leo-gromov-22-free-tori/lean/FreeTori/Proof.lean), [all cross dimensions classified](../../results/de-leo-gromov-22-free-tori/lean/FreeTori/Classification.lean) |
| 26 | [De Leo, Conjecture 1](../../results/de-leo-k-free-tori/PROOF.md) | [Proved for every k ≥ 2](../../results/de-leo-k-free-tori/lean/HigherFreeness/Conjecture.lean) |
| 27 | [De Leo, formal homotopy classes](../../results/de-leo-formal-homotopy-classes/PROOF.md) | [All classes realized + smooth homotopy bridge proved for every n ≥ 2](../../results/de-leo-formal-homotopy-classes/lean/HomotopyClasses/SmoothHomotopy.lean) |
| 28 | [G2, real analytic parallelizable manifolds](../../results/gromov-2-analytic-parallelizable/PROOF.md) | [Arbitrary irrational flat tori & analytic warped tori proved](../../results/gromov-2-analytic-parallelizable/lean/AnalyticImmersions/General.lean) |
| 29 | [G21, smooth fibration](../../results/gromov-21-smooth-fibration/PROOF.md) | [Tⁿ & curved homogeneous extensions proved](../../results/gromov-21-smooth-fibration/lean/Fibration/Extensions.lean) |
| 30 | [G55, elliptic surface immersions](../../results/gromov-55-elliptic-surfaces-bolza/PROOF.md) | [Disproved on Bolza disk quotient + quotient bridge proved](../../results/gromov-55-elliptic-surfaces-bolza/lean/EllipticSurfaces/QuotientBridge.lean) |
| 31 | [De Leo, partial immersions to partially free maps](../../results/de-leo-partial-freeness/PROOF.md) | [Proved](../../results/de-leo-partial-freeness/lean/PartialFreeness/Proof.lean) |
| 32 | [De Leo, free embeddings of closed surfaces in five-space](../../results/de-leo-free-surfaces-r5/PROOF.md) | [Full closed-surface models, diffeo & connected manifold proved (23 theorems)](../../results/de-leo-free-surfaces-r5/lean/FreeSurfaces/Surfaces.lean) |
| 33 | [De Leo, cross-free maps with two odd factors](../../results/de-leo-cross-free-odd-tori/PROOF.md) | [Proved](../../results/de-leo-cross-free-odd-tori/lean/MixedHessian/Proof.lean) |
| 34 | [Chatterjee 4.1, scope of the area law](../../results/chatterjee-4-1-area-quantifier/PROOF.md) | [Quantifier scope check](../../results/chatterjee-4-1-area-quantifier/lean/AreaQuantifier/Proof.lean) ($U(5)$ padding; fundamental rep open) |
| 35 | [Chatterjee 5.2, scope of the continuum ansatz](../../results/chatterjee-5-2-continuum-quantifier/PROOF.md) | [Quantifier scope check](../../results/chatterjee-5-2-continuum-quantifier/lean/ContinuumQuantifier/Proof.lean) ($U(5)$ padding) |
| 36 | [Lewicka, Monge–Ampère and von Kármán flexibility](../../results/lewicka-von-karman-strain-flexibility/PROOF.md) | [Already on origin/main](../../results/lewicka-von-karman-strain-flexibility/lean/StrainCorrection/Audit.lean) |
| 37 | [Beig–Chruściel–Schoen, nongeneric Killing initial data](../../results/beig-chrusciel-schoen-killing-data/PROOF.md) | [Covariant vacuum jet density + smooth bridge proved](../../results/beig-chrusciel-schoen-killing-data/lean/KillingData/SmoothBridge.lean) |
| 38 | [Oh–Tataru, Yang–Mills excision and extension](../../results/oh-tataru-yang-mills-excision/PROOF.md) | [Weak electric + gauge & connection extension proved](../../results/oh-tataru-yang-mills-excision/lean/GaussExtension/GaugeConnection.lean) |
| 39 | [Chatterjee, unbroken center symmetry implies confinement](../../results/chatterjee-center-symmetry-confinement/PROOF.md) | [Proved](../../results/chatterjee-center-symmetry-confinement/lean/CenterSymmetry/Proof.lean) |
| 40 | [Long, smooth local isometric embedding in dimension four](../../results/long-4d-local-isometric-embedding/PROOF.md) | [Gram, quartic certificates & extensions proved](../../results/long-4d-local-isometric-embedding/lean/LocalEmbedding/Extensions.lean) |
| 41 | [Yang–Wang, global smooth embedding in s+28](../../results/yang-wang-global-isometric-embedding/PROOF.md) | [Uniform correction estimates & extensions proved](../../results/yang-wang-global-isometric-embedding/lean/GlobalEmbedding/Extensions.lean) |
| 42 | [Hong et al., scalar glueball Casimir scaling](../../results/hong-glueball-casimir-scaling/PROOF.md) | [Partial](../../results/hong-glueball-casimir-scaling/lean/CasimirScaling/Proof.lean), common physical limit open |
| 43 | [Touati, reverse Burnett for null dusts](../../results/touati-reverse-burnett-null-dust/PROOF.md) | [Coupled nonlinear + KID elimination + null-dust source proved](../../results/touati-reverse-burnett-null-dust/lean/NullDust/CoupledNonlinear.lean) |
| 44 | [Reverse Burnett beyond symmetry](../../results/huneau-luk-reverse-burnett/PROOF.md) | [Finite interactions + Lorentz TT + continuum proved](../../results/huneau-luk-reverse-burnett/lean/ReverseBurnett/Continuum.lean) |
| 45 | [Wilson confinement for fundamental SU(2)](../../results/wilson-su2-fundamental-confinement/PROOF.md) | [Partial](../../results/wilson-su2-fundamental-confinement/lean/FundamentalConfinement/Proof.lean), time decay and conditional area law |
