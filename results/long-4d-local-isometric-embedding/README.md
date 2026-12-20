# 40. Long, smooth local isometric embedding in dimension four

Source — [Long, smooth local isometric embedding in dimension four](https://arxiv.org/abs/2611.10598)

## Target from the shortlist

**Paper. Hard.** Formalize the algebraic Gram certificate first. The real-principal-type analysis for ten coordinates requires a separate solver.

## Statement and source check

[Long, v2, Appendix A, pp. 7–8](https://arxiv.org/pdf/2611.10598#page=7)
states the algebraic result in Theorem A.1. The smooth embedding theorem
already has a public paper proof. Searches for the arXiv identifier
and for Long’s characteristic quartic with Lean, and inspection of the
[OpenAI mathematics catalogue](https://github.com/openai/math), turned up
no corresponding Lean result. The surface immersion results there concern
different source and target dimensions. This search cannot establish priority.

[statement.lean](lean/local_embedding/statement.lean) splits the certificate into the real Gram
claim and the complex regularity claim. Quadratic coordinates are ordered
xx, xy, xz, xw, yy, yz, yw, zz, zw, ww. A coefficient multiplies its
monomial once. In particular a mixed coefficient is twice the off-diagonal
entry of the associated symmetric matrix. The tensor entries in these dual
coordinates are the values on the monomials. The integer seed is 132 times
Long's signed sum, with weights 792, 396, 396, 12, 396, 12, 12, −11 at
the eight listed representatives. An independent exact rational calculation
checks the tables, including the factorization and rank.

The six rows of `basis` specify the support by freely prescribing the six
mixed entries. The 21 upper-triangular coefficients of a form on this
support give 20 independent curvature coordinates. The list `curv` takes
the upper triangle on alternating pairs 01, 02, 03, 12, 13, 23 and omits
03|12, determined by the first Bianchi identity. Each column in `gauss`
uses the difference of products in Long’s convention, including the swapped
product for an off-diagonal support coefficient. Surjectivity and kernel
are stated in these independent coordinates. The Jacobian uses the four
annihilating quadrics as printed, so its determinant is 16 times the
characteristic polynomial.

## Checked certificate

[Wave3.Long.certificate](lean/local_embedding/proof.lean) proves both claims in the statement.

* [The exact matrix checks](lean/local_embedding/tables.lean) give the factorization
  $S=B^T M B$, an explicit right inverse for $B$, and a right inverse
  for the restricted Gauss matrix after division by 1221. The packed
  vector of $M$ lies in its kernel. [The positivity proof](lean/local_embedding/positive.lean)
  writes the quadratic form of $M-I$ as six nonnegative rational
  multiples of squares. [Rank-nullity](lean/local_embedding/gram.lean) then identifies both
  kernels, including the one-dimensional Gauss kernel.
* [The quartic expansion](lean/local_embedding/quartic.lean) follows directly from the
  Jacobian determinant. [The four directional derivatives](lean/local_embedding/partials.lean)
  are computed over the complex numbers by expanding along coordinate lines.
  For each of $x^9$ and $w^9$, [an integer identity](lean/local_embedding/macaulay.lean)
  expresses a nonzero multiple of that power as a sum of the four
  partials times homogeneous polynomials of degree six. Cyclic symmetry
  covers $y^9,z^9$. Thus a common gradient zero must be the origin.
  The [Horner evaluator](lean/local_embedding/horner.lean) proves the polynomial operations
  correct before the kernel checks the integer identities.
* [reproduce.py](reproduce.py) reconstructs the seed from the eight
  vertices and verifies the Macaulay witnesses with exact SymPy arithmetic.
  It selects 220 pivot columns of the 220 by 336 coefficient matrix.
  It is optional. The formal proof checks its witnesses independently.

Build with `lake build +local_embedding.proof` and check
`lake env lean --root=results/long-4d-local-isometric-embedding/lean -DwarningAsError=true results/long-4d-local-isometric-embedding/lean/local_embedding/audit.lean`.
The [audit](lean/local_embedding/audit.lean) reports only the three standard Lean axioms.

This establishes the four-dimensional algebraic certificate. It leaves out
the analytic construction of the smooth local embedding, as well as the
higher-dimensional family of Gram lifts.
