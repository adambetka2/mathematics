# 13. G39, other algebraic targets

Source — [G39, other algebraic targets](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=39)

## Target from the shortlist

**Direct example.** Compose a split-space polynomial solution with the horosphere inclusion into a nonflat quadric. See [proof note F](../../docs/plan/targets.md). Determine which targets work without containing such a flat slice.

## Statement check

Gromov p. 39, item 39, asks for algebraic targets beyond split vector
spaces. The requested example is a unit quadric in a split space. We use
the isometric convention Q(a,b) = sum of a_i b_i, with one additional
hyperbolic pair. The construction keeps the source coordinates, including
when the prescribed polynomial tensor degenerates. We state equality on
every tangent vector, which determines a symmetric bilinear metric.
A public Lean search for algebraic pseudo-Riemannian immersions into
quadrics on 20 December 2026 found no match. A horosphere is a standard
construction and the result is an example, not a classification.

## Result

[Lean proof](lean/quadrics/proof.lean) and [audit](lean/quadrics/audit.lean) verify polynomiality,
the quadric equation, a coordinate left inverse, injective differential
and the pullback identity. The proof uses a flat slice. It does not
formalize curvature or settle the question about targets without such a slice.
