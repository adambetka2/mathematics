# 45. Wilson confinement for fundamental SU(2)

Source — [Wilson confinement for fundamental SU(2)](https://arxiv.org/pdf/1803.01950#page=8)

## Target from the shortlist

**Research target. Hard.** Prove the area law at every positive coupling for the defining two-dimensional representation. The periodic vortex estimate is conditional on decay of a ratio. Item 34 gives no shortcut.

## Statement check

[Chatterjee, Problem 4.1](https://arxiv.org/pdf/1803.01950#page=8)
asks for decay exponential in area. The project fixes four dimensions,
fundamental normalized trace, and all periodic subsequential limits.
The searches for SU(2) all-coupling proofs and public Lean files found
no verified proof matching those quantifiers. Three-dimensional or
bounded-coupling results do not cover this target.

For the DLR version we can exploit thickness-one slabs. The single-link
conditional mean is a quaternion. Controlling its norm, instead of its
four coordinates separately, should remove the factor four per iteration
in the general argument of problem 39.

## Partial result

[time_decay](lean/confinement/proof.lean) gives one b(β) < 1 such that the absolute
normalized loop mean is at most b(β)^T for every width R ≥ 1 and
every infinite-volume DLR law. The [transfer calculation](lean/confinement/transfer.lean)
keeps the exterior factor as a quaternion. The norm is multiplicative,
so there is no coordinate-count loss. Positive conditional variance in
the smallest box gives a strict bound, uniform by compactness, which
passes to every larger box by the tower property.

[screening_area](lean/confinement/proof.lean) obtains exp(−cRT) with prefactor one if
the supremum of the conditional mean norm over all boundary data
decays exponentially in R for sufficiently large R. That estimate
remains unproved. The other missing step for the project's precise
target is identifying each periodic limiting functional on loops with
a DLR law. No existence of DLR states is assumed as a theorem here.
