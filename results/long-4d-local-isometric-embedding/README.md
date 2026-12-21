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

Build with `lake build +local_embedding.proof +local_embedding.extensions` and check
`lake env lean --root=results/long-4d-local-isometric-embedding/lean -DwarningAsError=true results/long-4d-local-isometric-embedding/lean/local_embedding/audit.lean`.
The [audit](lean/local_embedding/audit.lean) reports only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all 7 exported theorems.

## Verified extensions ([extensions.lean](lean/local_embedding/extensions.lean))

* **Arbitrary 4D algebraic Riemann curvature realization (`every_curvature_realized_by_long_sff`)**:
  For every prescribed 20-component algebraic Riemann curvature tensor $R \in \mathbb{R}^{20}$ (with no smallness or sign restriction), produces an explicit positive-definite $6 \times 6$ matrix $S = t M + W$ and a real codimension-6 second fundamental form $H \in \mathbb{R}^{6 \times 10}$ with $H^T H = B^T S B$, exact rank $6$, exact Gauss curvature equation `cast gauss *ᵥ packSym6 S = R`, exact annihilator `ker(H^T H) = im(quadrics^T)`, and regularity.
* **Quantitative real principal type (`real_principal_type_sphere_lower_bound`)**:
  Proves a uniform positive lower bound $c_0 \| \xi \|^3 \le \| d p_4(\xi) \|$ across all real covectors $\xi \in \mathbb{R}^4$, establishing uniform perturbation stability of real principal type on $S^3$.
* **Infinite higher-dimensional Janet–Cartan optimal flat Gram lifts (`higher_dim_gram_certificate`, `liftedJacobian_det`)**:
  For **every** dimension $n = 4 + m \ge 4$, constructs the explicit flat positive-semidefinite Gram lift `liftedGram m` (by pulling back Long's flat seed along the coordinate substitutions $\pi_0$, $\pi_1(a)$, $\pi_2(a, b)$) and the $4 + m$ lifted quadrics `liftedQuadrics m` ($q_0, \dots, q_3$ together with $u_a^2 - x_3 u_a$), proving exact 4-index flat symmetry, positive semidefiniteness, exact kernel equality $\ker(\text{liftedGram } m) = \operatorname{im}(\text{liftedQuadrics } m^T)$, exact Janet–Cartan optimal rank $(4 + m)(3 + m)/2 = s_n - n$, and the exact block-triangular characteristic determinant factorization
  $$\det(\mathrm{liftedJacobian}_m(x)) = \det(\mathrm{jacobian}(x_{\mathrm{old}})) \prod_{a=0}^{m-1} (2 x_{4+a} - x_3).$$

What remains outside the formalization is only the analytic real-principal-type PDE solver constructing the local smooth embedding from the algebraic 2-jet certificate.
