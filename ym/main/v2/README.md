# Yang–Mills existence and mass gap • v2

The open proposition is [`YangMills.FinalV2.Problem`](final_v2.lean#L26963).
A future proof should conclude that proposition without hypotheses. The file
contains no proposed proof of it. It imports only Mathlib and can be moved
with this directory independently of the rest of the repository.

For each compact matrix gauge group with nonabelian simple Lie algebra,
construct a Wilson family with all-order perturbative matching. Find one
continuum refinement of that family whose selected Wightman theory has a
positive finite lower edge above the vacuum. Both the choice of refinement
and the mass can depend on the group. A continuum of energies at the edge
is allowed.

## What to inspect

| Question | Lean declaration |
|---|---|
| Which groups are included? | [GaugeGroup and IsSimple](final_v2.lean#L154) |
| What are the vacuum, fields and spectral projections? | [WightmanTheory](final_v2.lean#L532) and [Reconstructed](final_v2.lean#L801) |
| Which limit has field coverage, stress identities and an OPE? | [ContinuumLimit](final_v2.lean#L1808) |
| What fixes the perturbative input? | [graphCorrelation](final_v2.lean#L20945) and [Reference](final_v2.lean#L22527) |
| What accuracy is required? | [CorrelationExpansion](final_v2.lean#L22809) and [OPEExpansion](final_v2.lean#L22897) |
| What ties the limits and the reference together? | [MatchedRefinement and MatchedRun](final_v2.lean#L26875) |
| What excludes an empty excitation spectrum? | [AtMass and above_edge](final_v2.lean#L26940) |
| Can a different theory supply the gap? | [Solution and audit](final_v2.lean#L26955) use the identical selected hierarchy. |

## Scope

[Clay, §§3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5)
gives an informal physical specification. This is a proposed sufficient
version using a particular construction and perturbative scheme. Clay does
not mandate a Wilson lattice, the MS-bar scheme, or matching every selected
refinement. The matrix group convention uses faithful finite-dimensional
unitary presentations. Simplicity is tested on the real Lie algebra. No
abstract representation theorem or equivalence with every possible reading
of Clay is asserted here.

The [public matching challenge](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Challenge.lean)
supplies the existence specification. The 330 source modules reachable from
[its interface](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean)
are included under Apache-2.0. The challenge stub and the construction proof
are excluded. The spectral requirement and the final quantifiers are new.
The [November assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf)
identifies unresolved physical comparisons, including graph normalization,
composite operator mixing and contact terms. Formal type checking cannot
settle those comparisons.

## Check

Use the nested project so Lean selects the upstream toolchain and Mathlib
revision. From the repository root run

```sh
cd ym/final_v2
lake exe cache get $(awk '/^import Mathlib/ {print $2}' final_v2.lean)
lake env lean final_v2.lean
```

The last commands in the file report the axioms of the statement and two
consequences. They do not assert the proposition.

### Verification on 20 December 2026

Lean 4.32.0 checked the entire file with Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`. The verification used local
copies of the pinned dependency sources in a temporary build directory.
The distributed manifest uses Git sources. The checked file has SHA-256
`c2a30c1f60f989d71a6f13caa756e657bf6150fd405f7795a8c0c25b89ef0cb4`.

Each of `Problem`, `above_edge` and `audit` reported exactly
`propext`, `Classical.choice` and `Quot.sound`. The source has no proof
placeholders. All 330 input modules were checked against their Git blobs.
Aside from combining imports and delimiting scopes, the adaptations quote
the identifier `«over»` and mark `YM.Lattice.box` noncomputable.
