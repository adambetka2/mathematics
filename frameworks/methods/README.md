# Shared tools and proof methods

We use the same local operator throughout. For $\Phi_h(f)=f^*h$ we write $L_f=d\Phi_h(f)$. An inverse $L_fR_f=1$ lets us correct metric errors. The complementary operator $1-R_fL_f$ creates infinitesimal motions that keep the metric fixed.

| Problem | Method | Where we use it |
| --- | --- | --- |
| Count independent derivatives | [Dimension bounds](lean/Gromov/Dimensions.lean), [Spencer calculation](lean/Gromov/Spencer.lean) | [Rigidity](../../conjectures/partial/gromov-76-cartan-rigidity/PROOF.md) and [the sharp lower bound](../../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Lower.lean) |
| Convert formal identities into a local inverse | [Rank variation](lean/Gromov/Pencil.lean), [selection of minors](lean/Gromov/Selection.lean), [multipliers](lean/Gromov/Multiplier.lean) | [Euclidean construction](../../conjectures/partial/gromov-77-microflexibility/PROOF.md) and [curved adjoint](../../conjectures/partial/gromov-42-curved-targets/PROOF.md) |
| Exclude exceptional derivatives | [Prime separation](lean/Gromov/Prime.lean), [field extensions](lean/Gromov/Extension.lean), [conormal estimates](lean/Gromov/Conormal.lean), [avoidance](lean/Gromov/Avoid.lean) | [Density on a manifold](../../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Density.lean) |
| Pass from infinitesimal motions to actual families | [Bending and repair](lean/Gromov/Bendings.lean), [short lifting](../../conjectures/partial/gromov-77-microflexibility/lean/Gromov/Lifting.lean) | [Families of inequivalent realizations](../../conjectures/partial/gromov-77-multiplicity/lean/Gromov/Freedom/Multiplicity.lean) |
| Relate 76, 77 and 42 | [Fix one patch and move another](lean/Gromov/Unification.lean), [count local bending derivatives](../../conjectures/partial/gromov-77-multiplicity/lean/Gromov/Freedom/Density.lean) | [Comparison through the dimension threshold](../../conjectures/partial/gromov-77-multiplicity/lean/Gromov/Freedom/Threshold.lean) |
| Quantum rigidity and flexibility | [Anchored sectors, controlled measurements and time blocks](../../yang-mills/quantum/README.md) | [Two-qubit experiment](../../yang-mills/quantum/experiments/experiment.py) |

## Working with Lean

Run `sh scripts/verify.sh integration` to test the combined imports, including the two all-points formulations and their proof interchange. The [verification script](../../scripts/run.sh) gives the shared driver. The regional draft builds separately with `lake build +Gromov.Curved.Region.Program`.
