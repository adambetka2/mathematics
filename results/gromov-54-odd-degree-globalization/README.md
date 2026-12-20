# 24. G54, globalization of bending and scaling

Source — [G54, globalization of bending and scaling](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48)

## Target from the shortlist

**Near, compact odd-degree case.** Globalize by the frame construction D. This answers a realization question by a different method. A full scaling argument remains separate.

## Statement check

[Gromov p. 48, question 54](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48)
asks whether bending and scaling globalize. The supplied target is its
compact odd-degree realization consequence, allowing other methods.
A project and web search found Euclidean formulas but no public Lean
proof of this compact-manifold consequence.

A symmetric tensor is recorded by its diagonal polynomial. In local
coordinates its terms are smooth coefficients times products of p
coordinate differentials. This is the local description in Tensor,
with arbitrary smooth scalar functions also allowed as coordinates.
Only restrictions to the open sets are used. The output must be a
smooth embedding with injective differential, even at zeros of the
tensor. No prescribed dimension or bending procedure is assumed.

## Result

[Theorem](lean/globalization/proof.lean) and [audit](lean/globalization/audit.lean) verify the compact
realization claim for every odd p ≥ 3. The [algebra](lean/globalization/algebra.lean)
uses polarization and the product rule to keep sums of exact powers
closed under multiplication by arbitrary smooth coefficients. The
[gluing proof](lean/globalization/glue.lean) extends local coordinates near the supports
of a finite smooth partition of unity. Finally a Whitney embedding
and its negative contribute zero to the odd tensor and separate
points and tangent vectors.

The result gives some finite dimension, without a uniform bound. It
does not extend the bending and scaling procedure itself.
