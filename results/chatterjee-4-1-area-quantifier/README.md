# 34. Chatterjee 4.1, scope of the area law

Source — [Chatterjee 4.1, scope of the area law](https://arxiv.org/pdf/1803.01950#page=8)

## Target from the shortlist

**Direct formulation check.** Embed SU(2) as diag(U,1,1,1) in U(5). Every loop trace is at least one, contradicting exponential decay in area. This only tests the unrestricted representation quantifier.

## Statement check

Chatterjee (2018), pp. 8–9, defines the observable by the full matrix
trace and quantifies over compact nonabelian matrix groups in U(N).
The text has no irreducibility condition. We test one faithful inclusion
of the unit quaternions into U(5), with the original trace and Wilson
action. Subtracting the identity trace makes the three trivial summands
cancel plaquette by plaquette. Thus the original coupling corresponds to
twice that coupling in the normalized-trace project model.

The [statement](lean/area_quantifier/statement.lean) asks for the bound even just on periodic
weak limits in that example. The intended fundamental-representation
question remains separate at [45](../wilson-su2-fundamental-confinement/README.md).
A public search for Chatterjee 4.1 and trivial summands in Lean found no
matching proof on 20 December 2026. This is a scope check only.

## Result

[Counterexample](lean/area_quantifier/proof.lean) and [audit](lean/area_quantifier/audit.lean) passed. The group is
the project's SU(2) in a faithful continuous unitary representation.
The normalized finite-volume laws agree at the translated coupling for
every observable. The lower bound applies to every probability measure on
configurations, including the periodic limits that the project constructs.
