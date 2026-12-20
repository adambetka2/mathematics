# 6. G77, global multiplicity

Source — [G77, global multiplicity](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

## Target from the shortlist

**Near.** Upgrade [arbitrary finite cubes](../gromov-77-multiplicity/README.md) to a Hilbert cube of inequivalent realizations in any prescribed patch. See [proof note G](../../docs/plan/targets.md). The critical dimension is separate.

## Statement check

Gromov's second question numbered [77, p. 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)
asks about multiplicity, separately from microflexibility. The public
project result gives arbitrary finite cubes. Searching for Gromov,
Hilbert cube, isometric immersions and Lean found no matching public proof
of the countable upgrade. Use the same parametrized notion of congruence
and the same joint spatial-derivative topology as the finite result.
The parameter space has the product topology, with a single compact support
inside the prescribed proper nonempty open patch.

## Construction

* [Patch](lean/multiplicity/patch.lean) extracts a supported one-parameter family from the
  project's lifting theorem. A point moves radially relative to an anchor
  outside the prescribed patch. One fixed chord recovers the parameter,
  even if the original immersion has self-intersections.
* [Series](lean/multiplicity/series.lean) shortens the ith time interval until derivatives
  through order i are bounded by $2^{-i}$. Joint continuity and compact
  support supply the uniform choice. Each derivative order has only
  finitely many exceptional initial terms, all bounded. The series is
  smooth in space with jointly continuous derivatives of every order.
* [Assembly](lean/multiplicity/assembly.lean) transports the sum from a single coordinate
  chart back to the manifold. Disjoint supports imply its first derivative
  at any point agrees with that of a single displacement, possibly zero.
  This includes accumulation points. The resulting metric agrees in every
  chart and congruence forces equality of every parameter.
* [Main theorem](lean/multiplicity/proof.lean) uses countably many disjoint open sets inside
  a compact chart neighborhood. For connected Hausdorff second-countable
  smooth sources and $0<n$, $q>n(n+1)/2$, the resulting property holds on a
  relatively generic set of immersions. [Audit](lean/multiplicity/audit.lean) includes the
  topological embedding into the space of maps with pointwise topology.

The conclusion concerns smooth maps modulo Euclidean motions, with fixed
source parametrization. The deformed maps need not remain in the original
generic class. Neither critical dimension nor analytic deformations are
asserted.
