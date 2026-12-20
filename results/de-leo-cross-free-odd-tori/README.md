# 33. De Leo, cross-free maps with two odd factors

Source — [De Leo, cross-free maps with two odd factors](https://arxiv.org/abs/2609.23172)

## Target from the shortlist

**Extension.** Test an everywhere nonsingular mixed Hessian on the product of two three-tori. The product theorem for ordinary free maps does not require this case.

## Statement check

[De Leo, Definition 1 and Remark 6](https://arxiv.org/pdf/2609.23172)
define cross-freeness by invertibility of the mixed Hessian. The paper
constructs the (2,2) and (3,4) cases. The (3,3) case is an extension
proposed in the shortlist. A literature and public Lean search found no
matching solution for these dimensions. The periodic lift uses six real
coordinates and each mixed pair exactly once. ThreeByThree tests the
determinant for every ordering of the nine columns.

## Result

[Theorem](lean/mixed_hessian/proof.lean) and [unpacked audit](lean/mixed_hessian/audit.lean) verify a smooth
doubly toroidal family of nine real functions with an invertible mixed
Hessian at every point. The [construction](lean/mixed_hessian/construct.lean) uses integer
frequencies. A [uniform compactness argument](lean/mixed_hessian/compact.lean) supplies a
sufficiently large common amplitude. The [reduction](lean/mixed_hessian/reduction.lean)
differentiates the map and transports the [leading determinant
certificate](lean/mixed_hessian/search_proof.lean) to every ordering of the mixed columns.
See the [mathematical proof](argument.md) for the numerical data.
