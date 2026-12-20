# 1. G45, entire differential powers

Source — [G45, entire differential powers](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43)

## Target from the shortlist

**Direct, full existence.** Polynomial functions already suffice over the complex numbers, for every integer degree at least two. See [proof note A](../../docs/plan/targets.md).

## Statement check

Gromov p. 43, display [?] and question 45, ask for a finite sum of
differential powers on the entire complex plane of pairs (y,z). The square
printed in question 44 would give mismatched degrees for p > 2. We use
the homogeneous degree p from [?]. The [statement](lean/differential_powers/statement.lean) quantifies
over all points and all complex tangent vectors at once. In particular it
does not allow point-dependent choices of primitives. Differentiability
over the complex numbers everywhere gives holomorphy.

Search on 20 December 2026 found no exact public Lean theorem under
Gromov 45 or differential Waring. The existing real affine packet uses
real odd roots. This argument will use complex roots at all degrees.

## Result

[Lean proof](lean/differential_powers/proof.lean) and [independent statement audit](lean/differential_powers/audit.lean) passed.
The product rule expresses the desired form as
$d(yz)dz^{p-1}-dy\,d(z^2)dz^{p-2}/2$. [Vandermonde polarization](lean/differential_powers/polarization.lean)
expands both terms into powers, absorbing coefficients by complex roots.
The primitives lie in the span of $y,z,yz,z^2$.

Run `lake build differential_powers.proof` and
`lake env lean --root=results/gromov-45-entire-differential-powers/lean -DwarningAsError=true results/gromov-45-entire-differential-powers/lean/differential_powers/audit.lean`.
