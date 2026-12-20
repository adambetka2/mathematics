# 32. De Leo, free embeddings of closed surfaces in five-space

Source — [De Leo, free embeddings of closed surfaces in five-space](https://arxiv.org/abs/2605.24610)

## Target from the shortlist

**Paper.** Start with preservation of freeness under the connected-sum construction. The topology of surfaces is an additional dependency.

## Scope and statement check

This is a formalization of a published argument in
[De Leo, §3, pp. 24–32](https://arxiv.org/pdf/2605.24610#page=24).
A search for the paper and theorem in public Lean work including
[openai/math](https://github.com/openai/math) found no matching proof.
The paper distinguishes the connected-sum theorem, the existence of
free maps on closed surfaces, and the final embedding corollary.

[statement.lean](lean/free_surfaces/statement.lean) asks for a smooth topological embedding
into five-space whose two first derivatives and three independent second
partial derivatives form a basis at every point. It suffices to check this
in one smooth chart at each point. The coordinate change acts on these
five vectors by a block triangular matrix with diagonal blocks given by
the Jacobian and its symmetric square. [immersion.lean](lean/free_surfaces/immersion.lean)
also verifies injectivity of the chart differential.

**Partial.** [proof.lean](lean/free_surfaces/proof.lean) proves the embedding theorem for
every surface supplied with a presentation by the standard coordinate
models and finite connected sums, including disconnected families.
The remaining input in `of_classification` is `Classification`, a
geometric assertion that every compact Hausdorff smooth surface admits
such a presentation. There is no hypothesis about free maps, perturbations
or embeddings in this input. The smooth surface classification theorem
and its realization by these charts are still needed to conclude
`DeLeo` unconditionally.

## Verified steps

* [collar.lean](lean/free_surfaces/collar.lean) proves Lemma 1. The determinant of the
  angular model is computed in [det.lean](lean/free_surfaces/det.lean). Instead of a Sturm
  count, [positive.lean](lean/free_surfaces/positive.lean) proves polynomial positivity by
  exact Bernstein expansions on rational subintervals. Its polynomial
  `K` is twice the printed one. [profile.lean](lean/free_surfaces/profile.lean) verifies
  the resulting factorization and constants. Smooth corrections of the
  form $δ^3 A(u) χ((u-p)/δ)$ achieve exact agreement on neighborhoods
  of both ends. The second derivatives of the correction have a factor
  of at least $δ$, so compactness preserves the determinant sign.
* [normal.lean](lean/free_surfaces/normal.lean) and [puncture.lean](lean/free_surfaces/puncture.lean) prove
  the normalization in Lemma 2. An invertible affine map matches the
  constant and first two derivative orders of the quadratic model.
  For the remainder $H$ with zero two-jet, we use
  $H(δ B(x/δ))$ where $B$ vanishes near the inner circle and equals
  the identity outside a bounded set. [rescale.lean](lean/free_surfaces/rescale.lean)
  handles the potential singularity $δ^{-1} DH(δ B(z))$ by
  differentiability of $DH$ with zero derivative at zero.
* [connected.lean](lean/free_surfaces/connected.lean) proves Theorem 1 for any smooth
  surface with the [local coordinates of the connected sum](lean/free_surfaces/geometry.lean).
  `SumCharts` requires only local charts on the two original pieces,
  both annuli, and the signed seam at arbitrarily small scales. It does
  not assert the classification or construct a quotient topology.
  The two collar maps agree on a neighborhood after reflecting target
  coordinates three and four. Their signed-cylinder form is free there.
* [torus.lean](lean/free_surfaces/torus.lean) descends the order-two certificate from
  problem 26 along torus charts. [veronese.lean](lean/free_surfaces/veronese.lean) and
  [proof.lean](lean/free_surfaces/proof.lean) handle the standard sphere and real projective
  plane in local homogeneous coordinates. A line is represented by any
  nonzero vector, and the normalized rank-one projection is independent
  of scale and sign. The Lean results use these coordinate hypotheses
  directly, without identifying particular library quotient types.
* [embedding.lean](lean/free_surfaces/embedding.lean) proves the full free-map-to-embedding
  step for compact surfaces. Start with an auxiliary smooth embedding
  into some Euclidean space and separate its scalar coordinates one at
  a time. For a coordinate $t$, perturb $f$ to $f+t v$. The bad vectors
  $v$ for pairs with distinct $t$ lie in a finite union of differentiable
  images of dimension at most four. The complement is dense in five-space.
  Compactness permits choosing $v$ sufficiently small to preserve
  freeness. Equality of two new images then forces equality of the old
  images and equality of the new coordinate. This proof avoids a
  transversality assumption.

## Verification

```sh
lake build +free_surfaces.immersion
lake env lean --root=results/de-leo-free-surfaces-r5/lean -DwarningAsError=true results/de-leo-free-surfaces-r5/lean/free_surfaces/audit.lean
```

The [audit](lean/free_surfaces/audit.lean) checks both the connected-sum and embedding
interfaces and prints axiom dependencies.
