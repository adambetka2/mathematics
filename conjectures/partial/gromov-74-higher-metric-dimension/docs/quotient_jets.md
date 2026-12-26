# Jets of the quotient forms

[Gromov, pp. 66–67, questions 73–74](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=66) defines the induced form on each graded piece by taking the quotient by lower positive orders and symmetrizing the resulting pairing. For a Euclidean target the quotient norm is the distance to the span of the lower derivatives. For example, a curve in a straight line can have nonzero acceleration with zero normal acceleration. This distinction matters for the fixed-coordinate calculation in [higher_jets.md](higher_jets.md).

## Statement

Let $n,m\ge1$, $q\ge0$, $O\subset\mathbb R^n$ open, $x\in O$, $k\ge0$. At each $y\in O$, project all order $j$ derivatives of $f:O\to\mathbb R^q$ orthogonally off the span of derivatives of orders $1,\ldots,j-1$. Fully symmetrize their Gram form over $2j$ indices. Take the derivatives at $x$ with each coordinate below $k$ of these forms for $1\le j\le m$. Consider the image as $f$ ranges over smooth maps for which the quotient fields are smooth near $x$ and also the smaller image with all the positive order derivatives through $m$ linearly independent at $x$.

For both images the target is nonempty interior when $q\ge Q=\sum_{j=1}^m\binom{n+2j-1}{2j}$ at every $k$, and equivalence for $k>(q+1)nm$. No constant-rank condition in the necessity direction. This tests the dimension required for an open set at one point. Question 74 asks for existence for every prescribed field in given regularities, which is a separate statement.

## Status and approach

The searches recorded for [higher_jets.md](higher_jets.md) and a further search for higher isometric immersions, quotient forms and the jet threshold did not identify this result. The source mentions the higher Gauss identities. Recover mixed products by transferring one derivative between the two arguments with the product rule. On the locus of independent lower derivatives this makes each correction to the raw form a function of earlier outputs. Use the resulting triangular change on large finite jets. For necessity compare two data sets in the interior differing by a positive definite symmetric increment at one level, to force independence even if the original maps have varying rank.
