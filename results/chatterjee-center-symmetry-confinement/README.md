# 39. Chatterjee, unbroken center symmetry implies confinement

Source — [Chatterjee, unbroken center symmetry implies confinement](https://arxiv.org/abs/2006.16229)

## Target from the shortlist

**Paper.** Target the implication for fundamental SU(2) Wilson loops. Check how slab boundary conditions compare to [our periodic flux estimate](../../docs/ym/reports/confinement.md).

## Statement check

[Chatterjee, Definition 2.1 and Theorem 2.2](https://arxiv.org/pdf/2006.16229#page=6)
assume invariance under the center transform of **every** Gibbs law in
a slab of some fixed positive thickness N, with arbitrary boundary.
The conclusion is a uniform bound exp(−V(R)T), where V tends to infinity
and 1 ≤ R ≤ T. It does not imply a positive linear lower bound on V.
The latter is needed in [problem 45](../wilson-su2-fundamental-confinement/README.md).
No matching public Lean proof was found under Chatterjee's theorem,
center symmetry, or slab confinement.

The [statement](lean/center_symmetry/statement.lean) uses the project’s actual infinite lattice
and fundamental SU(2) Wilson loop, multiplied by two to undo trace
normalization. A slab law on full configurations freezes all exterior
links, including the two horizontal faces. Its resampling identities
are tested on continuous observables. The boxes increase to exhaust
the slab interior. Their finite active sets use strict spatial inequalities
on both endpoints. These boxes are cofinal among finite interior sets.
A center transformation multiplies the first vertical links by −1.
The bulk conditional expectation is tested with arbitrary continuous
exterior multipliers in every time translate of every such box.

The theorem is formulated for any consistent Feller specification with
these slab locality properties. This makes the exact logical inputs
visible. Applying it to a particular action requires verifying its kernel
properties. The periodic flux estimate alone gives none of the required
arbitrary-boundary slab invariance.

## Checked result

[fundamental](lean/center_symmetry/proof.lean) proves this implication for the [Wilson kernel](lean/center_symmetry/wilson.lean)
at every real coupling. Lean checks the normalized product Haar integral,
positivity of its denominator, consistency by iterated integration, and
existence of slab Gibbs laws for every fixed exterior. Compactness makes
the vanishing of the four mean quaternion coordinates uniform over
boundary data. Iterating conditional expectations over disjoint interiors
then bounds the unnormalized mean loop by 8(4b(R))^⌊T/N⌋ with b(R) → 0.
The [rate argument](lean/center_symmetry/rate.lean) absorbs the fixed factor and incomplete
last slab. [Audit](lean/center_symmetry/audit.lean) checks the quantifiers and dependencies.

The theorem assumes unbroken symmetry. It neither establishes that
hypothesis at any coupling nor asserts existence of bulk Gibbs states.

[DLR.bulk](lean/center_symmetry/dlr.lean) verifies that the standard finite-link resampling
identity for every continuous test implies the bulk hypothesis. It
translates the faces and the product Haar law explicitly. The audit
also checks the implication with this DLR hypothesis.
