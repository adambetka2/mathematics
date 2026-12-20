# 9. G15, topology of power representations

Source — [G15, topology of power representations](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=11)

## Target from the shortlist

**Direct stable result.** Adding $S_p$ empty slots makes inclusion of the real odd-degree fibre null-homotopic. A regular auxiliary representation gives a version on the regular locus. See [proof note E](../../docs/plan/targets.md).

## Statement check

Gromov p. 11, question 15, distinguishes the full fibre and its nonsingular
locus. We study the inclusion obtained by appending zero rows. The
first target adds S_p rows and the second adds 2 S_p. Regular means that
every tensor is the derivative along some affine line of matrices. This
is the surjectivity test for the polynomial representation map.
The source is the subspace of matrices, with a continuous family on the
whole unit interval. The result concerns stabilization only. Searches for
public Lean proofs of homotopy in Waring representation spaces found no
match on 20 December 2026.

## Result

[Stable homotopy](lean/representation_topology/proof.lean) and [audit](lean/representation_topology/audit.lean) passed for positive
source dimension and odd degree. For the regular endpoint take one
entire Veronese basis as the first block and represent the residual in
the second. The first block alone supplies all derivative directions.
