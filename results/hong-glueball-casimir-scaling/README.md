# 42. Hong et al., scalar glueball Casimir scaling

Source — [Hong et al., scalar glueball Casimir scaling](https://arxiv.org/abs/1705.00286)

## Target from the shortlist

**Conjecture. Hard.** The dynamical link between the scalar mass and sharp string tension is missing. Our public countermodels concern weaker assumptions.

## Statement check

[Hong et al., Eqs. (2)–(4)](https://arxiv.org/pdf/1705.00286)
predict a group-independent constant at fixed spacetime dimension.
The four-dimensional SU(N) restriction in the project is
`ScalarGlueballCasimirConjecture F`. Here F must come from the physical
theories. Its Lean structure only packages the observables and their
limiting properties. Arbitrarily choosing unrelated poles and loops
would not disprove the conjecture. Searches for a public Lean proof
by author and by scalar glueball Casimir scaling yielded no match.

We test a reduction to the large-distance scalar two-point function
and square Wilson loops. Assume a finite Euclidean correlator at time
one, allowing infinite total spectral measure. The spectral variable
in the project's pole definition is mass, not squared mass.

## Partial result

[criterion](lean/casimir_scaling/proof.lean) proves that the SU(N) prediction is equivalent
to a common large-t limit of

    (log C_N(t))² / (−log |W_N(t,t)|) × C₂(F)/C₂(A).

Here C is the Laplace transform of the scalar mass measure. After
multiplying by exp(mt), the lowest atom survives and dominated convergence
removes the rest. The sharp tension gives the denominator's quadratic
rate. Lean checks the limit at each N. Showing that the limits agree
for interacting Yang–Mills theories remains open.
