# 17. G74, minimum target dimension

Source — [G74, minimum target dimension](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67)

## Target from the shortlist

**Direct lower bound for full-dimensional data classes.** Count $k$-jets of the two tensors against $(k+2)$-jets of maps. This forces $q\ge s+S_4$ for universal realization of an open jet class. [Differential inversion](../gromov-higher-order-pde/README.md) needs strict inequality. Equality for existence is undecided.

## Statement check

Gromov p. 67 asks for minimum dimension as a function of regularity.
Here the target is the shortlist's necessary bound for full-dimensional
jet data at order two. We use the project's Ψ₂ convention in
[higher_isometric.lean](../gromov-higher-order-pde/lean/higher_order_pde/defs/higher_isometric.lean),
including all three pairings and their factor 1/3. Raw derivatives use
the project's iterated Leibniz product. Symmetric entries are indexed by
multisets, once each. Instead of total degree the proof uses rectangular
jets with each coordinate order below k, contained in total order n(k−1).
A single such box suffices. Input derivatives have each order below k+2.
A search for G74 higher isometric minimum dimension Lean and a project
scan found the distinct differential inversion result, no matching
formal open-jet image obstruction. No claim is made for sparse data,
low regularity, equality or worldwide novelty.

## Result

[Formal proof](lean/jet_dimension/proof.lean) gives a dense complement of attainable jets
when q is below the bound and k > 2n(q+1). Every formal input factors
through q(k+2)ⁿ real parameters. The map is differentiable and its range
cannot contain any open set in the (s+S₄)kⁿ-dimensional output space.

[Local smooth theorem](lean/jet_dimension/smooth.lean) identifies those formulas with actual
iterated coordinate derivatives on arbitrary open charts. It uses
the project's defect identity to show that the Leibniz product of two
derivative families again consists of derivatives of the value. Thus
even allowing every smooth map, without imposing immersion, does not
evade the obstruction. The [audit](lean/jet_dimension/audit.lean) also checks n=2, q=7,
k=33. This proves the shortlist lower bound. Gromov's full minimum
question remains open here.
