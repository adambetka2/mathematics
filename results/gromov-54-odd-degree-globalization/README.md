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

The result gives some finite dimension, without a uniform bound.

## Quantitative Uniform Bounds, Noncompact Realizations & Global Scaling/Bending (`quantitative.lean`)

[Quantitative globalization](lean/globalization/quantitative.lean) closes both limitations
noted above:

1. **Exact $2^p$-term combinatorial polarization & weighted-monomial bounds**:
   `polarization_finset` proves $\sum_{S \subseteq \mathrm{Fin}\, p} (-1)^{p-|S|}(\sum_{k\in S} u_k)^p = p!\prod_k u_k$,
   yielding explicit dimension bounds `2^p` for monomials (`realizes_monomial`), `2·2^p` for
   weighted exact powers (`realizes_weighted`), and `2·4^p` for weighted monomials
   (`realizes_weighted_monomial`).
2. **Uniform Dimension Bounds for Embedded (Including Noncompact!) Manifolds**:
   `gromov54_uniform_embedded` proves that on ANY smooth manifold $M$ (compact or noncompact)
   with an $N$-dimensional smooth embedding $e : M \to \mathbb{R}^N$, every odd-degree
   $p$-form expressed in the ambient frame $d(e_i)$ embeds in the **explicit uniform dimension
   $2N + N^p \cdot (2 \cdot 4^p)$** (independent of the tensor coefficients); `gromov54_compact_uniform_ambient`
   packages this uniformly on every compact smooth manifold via Whitney's embedding.
3. **Global Scaling, Additive Bending, Zero-Pullback Embeddings & Fixed-Dimension Homotopy**:
   - `embeddedBound_scale_ne_zero`: global scaling $g \mapsto c \cdot g$ ($c \ne 0$) with
     **zero** dimension increase;
   - `embeddedBound_bend`: global additive bending $g \mapsto g + h$ preserving global
     embedding and injective differential;
   - `embeddedBound_homotopy`: explicit global linear homotopy $(1-t)g_0 + t g_1$ for all
     $t \in \mathbb{R}$ inside the single fixed dimension $q_0 + q_1$.

All 11 audited theorems in [audit.lean](lean/globalization/audit.lean) depend only on
`[propext, Classical.choice, Quot.sound]`.
