# 26. De Leo, Conjecture 1

Source — [De Leo, Conjecture 1](https://arxiv.org/pdf/2605.24610)

## Target from the shortlist

**Conjecture.** Critical-dimensional k-free maps on the two-torus for every k. First check the next order after six.

## Statement check

De Leo, [pp. 20–24, Conjecture 1](https://arxiv.org/pdf/2605.24610),
asks for smooth maps in dimension (k+2 choose 2)−1 for each k ≥ 2.
[Lean statement](lean/higher_freeness/statement.lean) uses a doubly periodic lift to the
universal cover, with each nonzero multi-index of total degree at most
k included once. The coordinate charts on the torus are restrictions
of the cover and translations preserve all derivatives. The source
gives orders 2 through 6. Literature and public Lean searches for
higher free maps, De Leo and order seven yielded no matching proof
beyond these cases. No claim of priority follows from a search.

## Verification for all orders at least six

The [main high-order theorem](lean/higher_freeness/high.lean) and [unpacked audit](lean/higher_freeness/audit_high.lean)
check every order from six onward. See the [mathematical proof](argument.md).

* [Even orders](lean/higher_freeness/even.lean) and [odd orders from nine](lean/higher_freeness/odd.lean) use
  [periodic curves in all dimensions from three onward](lean/higher_freeness/curves.lean).
  [Vandermonde interpolation](lean/higher_freeness/interpolation.lean) handles pure frequency
  pairs and the [assembly theorem](lean/higher_freeness/assembly.lean) combines the derivative rows.
* [Order seven](lean/higher_freeness/proof.lean) uses 35 components. The [elimination](lean/higher_freeness/elimination.lean)
  and [determinant certificate](lean/higher_freeness/seven.lean) verify a finite integer calculation.
* The [certifier](lean/higher_freeness/certifier.lean) proves that the coefficient inequalities
  imply nonvanishing everywhere on the unit circle. The [independent
  script](independent.py) reproduces the full determinants by interpolation.

## Complete theorem

[deLeo](lean/higher_freeness/conjecture.lean) combines the high-order result with [independent
low-order constructions](lean/higher_freeness/low.lean). The [audit](lean/higher_freeness/audit.lean) restates
the result for every k ≥ 2 with the target dimension and derivative
indices written out. It reports only propext, Classical.choice and
Quot.sound. The finite computations use kernel evaluation. The result
uses neither the paper's examples nor an external numerical oracle.

From the checkout root, run `sh results/de-leo-k-free-tori/verify.sh` to
build, check the audit and run the project's additional export replay.

The full export rooted at `Wave3.HigherFreeness.deLeo` passed the
Lean paranoid kernel, con-leche, con-ron and the Lean default kernel.
Both con-leche and con-ron reported 34,080 verified declarations.
