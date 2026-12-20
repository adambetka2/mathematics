# 30. G55, elliptic surface immersions

Source — [G55, elliptic surface immersions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48)

## Target from the shortlist

**Hard.** Require a normal direction with positive definite second fundamental form. Ordinary immersion alone is already formalized.

## Statement check

Gromov p. 48 requires a global normal field with positive definite second
form. The [public immersion theorem](https://github.com/openai/math/blob/main/lean/docs/333.md)
only requires the first fundamental form. Its paper §2 uses a nonzero
second form, which does not imply ellipticity. Searches on Gromov 55,
negative curvature, elliptic isometric immersions and Lean turned up no
matching formal proof.

Test the [Bolza surface](https://doc.cgal.org/4.14/Periodic_4_hyperbolic_triangulation_2/index.html),
a regular hyperbolic octagon with opposite edges identified. Use a positive
orthonormal frame on the disk from its conformal coordinates. An elliptic
immersion would provide a global oriented orthonormal normal frame by
normalizing the positive normal and taking its oriented perpendicular.
Call the two shape matrices A and B. The Euclidean Gauss equation gives
det A + det B = −1. Across a pairing whose derivative rotates frames by θ,
B pulls back by the matrix R(θ)ᵀ B R(θ). These are precisely the entries
in [Matches](lean/elliptic_surfaces/statement.lean). We can drop the compatibility conditions
on A and the Codazzi equations for a nonexistence proof.

Traverse the boundary counterclockwise. Rotate each source edge to the
right of the origin. Its pairing is z ↦ (z − a)/(1 − az), 0 < a < 1.
The derivative has argument −2 arg(1 − az), continuous since the real
part of the denominator is positive. The lower endpoint gives a negative
angle and the upper a positive one. Conjugation by a rotation preserves
these angles. Only this strict endpoint inequality is used.

## Negative answer on the Bolza surface

[Lean theorem](lean/elliptic_surfaces/bolza.lean) · [independent statement audit](lean/elliptic_surfaces/audit.lean)

The checked theorem rules out a smooth isometric immersion of the Poincaré
disk in four-space with a differentiable positive unit normal, both
invariant under four explicit Möbius transformations. The [standard
octagon presentation](https://link.aps.org/pdf/10.1103/PhysRevResearch.3.013211#page=12)
uses vertices of Euclidean radius $2^{-1/4}$, spaced by $π/4$. The axes
are rotated so the first pairing acts along the real axis. The translation
parameter $2\Re(w)/(1+|w|^2)$ sends the corner $w$ to $-\bar w$.
The theorem also works at every radius strictly between 0 and 1, with no
claim that other radii define smooth closed quotients.

The passage to G55 uses the classical fact that the Bolza quotient is a
smooth compact hyperbolic surface. Lift the proposed immersion and its
normalized normal to the disk. Invariance follows from the quotient map.
The quotient construction, compactness and lifting step are external.
All derivatives and periodicity conditions on the disk are explicit in
the audit. The functions are defined on the plane with unrestricted
values outside the open disk.

### Proof

1. [Construct the other normal](lean/elliptic_surfaces/perpendicular.lean) by the oriented
   four-dimensional cross product. It is invariant because changing a
   positive orthonormal tangent frame acts by a rotation.
2. [Differentiate the metric](lean/elliptic_surfaces/immersion.lean) and [commute the two
   derivatives](lean/elliptic_surfaces/gauss.lean) to obtain the Gauss equation. Since A is
   positive definite, det B < 0. Thus the complex function
   $H=B_{11}-B_{22}+2iB_{12}$ never vanishes.
3. [Differentiate the gluing conditions](lean/elliptic_surfaces/octagon.lean). The second
   matrix is recovered by pairing the derivative of the other normal
   with tangent vectors, with a minus sign. [Compute](lean/elliptic_surfaces/mobius.lean)
   the rotation of the disk frame under each translation.
4. [Lift H through the exponential](lean/elliptic_surfaces/proof.lean) on the simply connected
   disk. Write L for the imaginary part of this logarithm. If G pairs
   edges, $H(x)=e^{-2iθ(x)}H(Gx)$, so $L(x)-L(Gx)+2θ(x)$ is constant
   along each path. The endpoint inequality makes the sum of L increments
   on each pair of oppositely traversed edges strictly negative.
   All eight increments telescope to zero. This argument needs no
   formalized surface classification, index theorem or Gauss–Bonnet.

All four audited declarations depend only on propext, Classical.choice
and Quot.sound. This excludes ellipticity. It is compatible with ordinary
isometric immersion in four-space. No priority claim is made.

For the independent kernel verification run
`sh results/gromov-55-elliptic-surfaces-bolza/verify.sh` from the repository root.
Lean paranoid, con-leche, con-ron and the default kernel all accepted
the export rooted at `Wave3.Elliptic.bolza` (36,840 declarations).
