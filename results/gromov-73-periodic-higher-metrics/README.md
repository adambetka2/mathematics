# 16. G73, higher metric maps

Source — [G73, higher metric maps](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67)

## Target from the shortlist

**Near.** Transfer the [all-points result](../../docs/geometry/pde/axis.md) to periodic maps and data. Flat torus translations preserve the Hessian. Prove periodic jet avoidance and glue local corrections with buffers.

## Statement check

[Gromov, questions 73–74, p. 67](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67)
asks about higher metric data and target dimension. The specific target
here is the periodic extension of the [project theorem](../../docs/geometry/pde/axis.md)
at order two. Searches for a public Lean proof of this periodic version,
including the repository, found the nonperiodic theorem only.

The [statement](lean/periodic_metrics/statement.lean) works on the unit flat torus by smooth
integer-periodic lifts. All derivative norms are uniform on the cover,
equivalently on a fundamental cube. The degree-two and symmetric
degree-four increments are arbitrary small smooth periodic data. One
finite order and one machine work for the whole open dense family.
The correction must also be periodic. The target concerns local openness,
leaving arbitrary data and the exact universal minimum separate.

## Result

[Theorem](lean/periodic_metrics/proof.lean) and [expanded audit](lean/periodic_metrics/audit.lean) establish the
periodic local openness statement for every n ≥ 1 and q > S₂ + S₄.

* [Periodization](lean/periodic_metrics/tile.lean) uses integer translates of a correction
  supported in a closed ball of radius 1/3. Locally the sum is one
  translate, including on the zero region. The same shift works for
  both the correction and its prescribed metric change.
* [Density](lean/periodic_metrics/density.lean) enforces the common jet condition on a finite
  cover of the unit cube. Each step cuts off a Euclidean perturbation
  and repeats it periodically. A compactness margin protects all the
  earlier patches.
* [Successive corrections](lean/periodic_metrics/correction.lean) cut the residual data off at
  radius 1/4, using a plateau at radius 1/8. The local solver can use
  the larger radius 1/3. The next residual vanishes on the plateau and
  wherever the previous residual vanished. The induction chooses the
  needed tolerances backwards so the base map stays in the solver's
  neighborhood and the final displacement meets the prescribed bound.
