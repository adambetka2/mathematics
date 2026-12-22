# Shared tools and proof methods

We use the same local operator throughout. For $\Phi_h(f)=f^*h$ we write $L_f=d\Phi_h(f)$. An inverse $L_fR_f=1$ lets us correct metric errors. The complementary operator $1-R_fL_f$ creates infinitesimal motions that keep the metric fixed.

[Research program](../docs/plan/program.md) · [Verification](../docs/index.md#fast-lookup-commands) · [Extensions](../docs/plan/extensions.md) · [Open problems and prior work](../docs/plan/frontiers.md) · [Other nonlinear PDEs](../docs/plan/pde.md)

| Problem | Method | Where we use it |
| --- | --- | --- |
| Count independent derivatives | [Dimension bounds](lean/Gromov/Dimensions.lean), [Spencer calculation](lean/Gromov/Spencer.lean), [filtered symbol comparison](../docs/geometry/methods/theory.md) | [Rigidity](../results/gromov-76-cartan-rigidity/PROOF.md) and [the sharp lower bound](../results/gromov-77-microflexibility/lean/Gromov/Lower.lean) |
| Convert formal identities into a local inverse | [Rank variation](lean/Gromov/Pencil.lean), [selection of minors](lean/Gromov/Selection.lean), [multipliers](lean/Gromov/Multiplier.lean) | [Euclidean construction](../docs/geometry/micro/PROOF.md) and [curved adjoint](../docs/geometry/curved/conormal.md) |
| Exclude exceptional derivatives | [Prime separation](lean/Gromov/Prime.lean), [field extensions](lean/Gromov/Extension.lean), [conormal estimates](lean/Gromov/Conormal.lean), [avoidance](lean/Gromov/Avoid.lean) | [Density on a manifold](../results/gromov-77-microflexibility/lean/Gromov/Density.lean) |
| Pass from infinitesimal motions to actual families | [Bending and repair](../docs/geometry/methods/bendings.md), [short lifting](../docs/geometry/micro/lifting.md) | [Families of inequivalent realizations](../results/gromov-77-multiplicity/lean/Gromov/Freedom/Multiplicity.lean) |
| Relate 76, 77 and 42 | [Fix one patch and move another](../docs/geometry/methods/unification.md), [count local bending derivatives](../results/gromov-77-multiplicity/lean/Gromov/Freedom/Density.lean) | [Comparison through the dimension threshold](../results/gromov-77-multiplicity/lean/Gromov/Freedom/Threshold.lean) |
| Quantum rigidity and flexibility | [Anchored sectors, controlled measurements and time blocks](../quantum/README.md) | [Two-qubit experiment](../quantum/experiments/experiment.py) |

## Working with Lean

The [repository index](../docs/index.md#fast-lookup-commands) covers verification commands. Run `./verify.sh integration` to test the combined imports, including the two all-points formulations and their proof interchange. The [verification script](../checks/run.sh) gives the shared driver. The regional draft builds separately with `lake build +Gromov.Curved.Region.Program`.
