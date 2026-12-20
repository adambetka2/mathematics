# 12. G38, universal split-signature formulas

Source — [G38, universal split-signature formulas](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38)

## Target from the shortlist

**Direct obstruction and near construction.** Order-zero rules for positive metrics need $q_-\ge s$, $q_+\ge s+n$. Separately, the project gives a finite-derivative smooth construction at $(s+1,s+1)$. The algebraic endpoint is separate. See [proof note F](../../docs/plan/targets.md).

## Statement check

[Gromov, pp. 38–39](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38)
discusses universal constructions in indefinite signature. We isolate the
shortlist's order-zero obstruction. A search for a public Lean proof of this
bound found no match. This does not address formulas involving derivatives.

In [the statement](lean/split_signature/statement.lean), E is tangent space and G is the metric
coefficient space of dimension s. Evaluation Q(v) on (v,v) separates symmetric
forms by polarization. At each point of an open set U of positive data,
testing all nonzero v and arbitrary metric velocities u is precisely the
first-jet test for H(x,g(x)). Indeed one can take a local affine metric field
with derivative w ↦ ℓ(w)u for any linear functional with ℓ(v)=1. Openness
keeps this field admissible locally. We allow any separating linear evaluation
family and only require two continuous derivatives.

## Result

[Lean proof](lean/split_signature/proof.lean) and [audit](lean/split_signature/audit.lean) establish both bounds for
positive-dimensional E. In fact the vertical differential is injective at
**every** point. Testing ±u gives orthogonality and nullity. If a vertical
direction lies in the kernel, differentiate orthogonality horizontally
and interchange the two derivatives. The vertical derivative of the
horizontal squared length then vanishes, forcing Q(v)u = 0 for every
nonzero v. Separation gives u = 0. Projection of the vertical differential
to the negative factor is therefore injective, and projection of the full
differential to the positive factor is injective by positivity. This gives
q₋ ≥ s and q₊ ≥ n+s. No constant-rank patch or integration is needed.
