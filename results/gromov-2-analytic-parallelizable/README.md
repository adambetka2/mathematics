# 28. G2, real analytic parallelizable manifolds

Source — [G2, real analytic parallelizable manifolds](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=4)

## Target from the shortlist

**Hard.** Seek real analytic isometric immersions at s+1 for real analytic metrics and frames. Exclude the [public smooth closed parallelizable result](https://github.com/yang-wc25/global-embedding-lean/blob/main/MainTheorem.lean).

## Statement check

Gromov's question on page 4 requires the **real analytic** category,
including the immersion. The smooth theorem alone does not supply it.
I found no public Lean solution in the parallelizable or analytic
immersion searches. The restricted case below is a construction for
a class of metrics, with no claim of novelty.

Take a torus of dimension n = m + 1 in periodic coordinates (t,x).
Use the metric a(t)² dt² + Σ fᵢ(t)² dxᵢ² for arbitrary positive real
analytic periodic a and fᵢ. The statement tests the differential in
every direction on the cover. The target consists of n coordinate
pairs with their Euclidean squared lengths, and 2n ≤ n(n+1)/2 + 1.
Periodicity under all integer translations gives descent.

## Partial result

[warped](lean/analytic_immersions/proof.lean) checks this entire metric family. Choose a common
integer frequency N and use radius fᵢ/N with angle Nxᵢ for circle i.
The extra squared speed in t is Σ(fᵢ′)²/N². Periodicity and compactness
let us choose N so this is strictly less than a² everywhere. Integrate
the positive square root of the difference and wrap that arclength
once around the last circle. [primitive](lean/analytic_immersions/primitive.lean) verifies real
analyticity of this integral by local power series. The positive metric
identity gives injectivity of the differential. The construction allows
multiple covering and does not settle general analytic metrics.
