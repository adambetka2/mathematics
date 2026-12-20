# 35. Chatterjee 5.2, scope of the continuum ansatz

Source — [Chatterjee 5.2, scope of the continuum ansatz](https://arxiv.org/pdf/1803.01950#page=10)

## Target from the shortlist

**Direct formulation check.** The same representation bounds the log expectation between zero and log five while the proposed perimeter subtraction diverges. It is the same counterexample as 34.

## Statement check

Chatterjee p. 10, equation (5.2), requires the same asymptotic formula
for all fixed positive physical side lengths. We allow any rounding of
the rescaled sides to lattice lengths. The contradiction already occurs
for one unit square, regardless of rounding, and for every choice of
periodic limiting measures. The padded representation and equality of
Wilson laws were checked in [34](../chatterjee-4-1-area-quantifier/lean/area_quantifier/proof.lean).
The public Lean search on 20 December 2026 found no exact match for this
formulation check. It uses the same representation as 34.

## Result

[Proof](lean/continuum_quantifier/proof.lean) and [audit](lean/continuum_quantifier/audit.lean) passed. The log expectation
lies between zero and log five while the perimeter contribution diverges.
The residual theorem allows any filter and any choice of lattice lengths.
