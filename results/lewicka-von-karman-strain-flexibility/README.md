# 36. Lewicka, Monge–Ampère and von Kármán flexibility

Source — [Lewicka, Monge–Ampère and von Kármán flexibility](https://arxiv.org/abs/2210.04363)

## Target from the shortlist

**Extension.** Seek simultaneous smooth correction on an entire compact region for compatible small strains above the project threshold. The [existing result](../gromov-higher-order-pde/README.md) fixes a point. Lewicka studies weak solutions.

## Already on origin/main

The summary in higher-pde/README.md is behind the Lean source.
[The all-points theorem](../gromov-higher-order-pde/lean/higher_order_pde/monge_ampere/all_points.lean)
is present on origin/main (blob `254c4a351bf7a5f703c3bdd42e944dd96f575d95`).
Its [expanded audit](lean/strain_correction/audit.lean) checks a single strong Whitney open dense
family for every compact pair K ⊆ int L. For k > n(n−1)/2 the smooth
correction is supported in L and solves both the strain equation and
the induced curvature equation for small symmetric data supported in K.
This is the requested project extension. [Lewicka's paper](https://doi.org/10.1137/24M1634126)
studies weak flexibility under different hypotheses.

The module built and the audit passed with only propext, Classical.choice
and Quot.sound. No new proof is counted.
